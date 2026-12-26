//! Integrated native quintic F one-transaction Circle STARK verifier (and prover packer).

use alloc::vec::Vec;
use aspis_core::field::quintic::{
    fold_m31, red_u64, DenseDot, Quintic as F, P_U64,
};
use aspis_core::field::M31;
use aspis_core::r0::{domain, merkle};
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::Digest32;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::f5_format::{
    canonical_scan_f5, parse_shape_f5, slot_offset, BASE_COLS, C1_LEAF_BYTES, C1_POINT_BYTES,
    C2_LEAF_BYTES, CERTIFICATE_BYTES, COLS, FOLDED_LEAF_BYTES, GEOMETRY_BYTES, OFF_CERTIFICATE,
    OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_NODES, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1,
    OPENING_BYTES, QUERIES,
};
use crate::f5_verify::{PreparedF5, TranscriptF5};
use crate::f5_weights::{field_f, powers_f, PointWeightsF5};
use crate::multiproof;
use crate::verifier::{Error, Observer};
use crate::weights::QUARTER;

pub mod format {
    pub use crate::f5_format::{MAGIC, PROOF_BYTES, SLOT_NODES};
}

const ROW_CLAIMS: u8 = 49;
const ROW_ROUND: u8 = 50;

pub struct QueryGeometryF5 {
    pub inverses: Vec<[M31; 5]>,
    pub line_z: Vec<M31>,
}

#[inline(never)]
pub fn checked_geometry_f5(queries: &[u32; QUERIES], hints: &[u8]) -> Result<QueryGeometryF5, Error> {
    if hints.len() != GEOMETRY_BYTES {
        return Err(Error::Parse);
    }
    let mut inverses = Vec::with_capacity(QUERIES);
    let mut line_z = Vec::with_capacity(QUERIES);
    for (index, row) in hints.chunks_exact(20).enumerate() {
        let query = queries[index];
        let u = query as usize;
        let fibre = domain::FibreIndex::new(u).map_err(|_| Error::Query)?;
        let domain::Point { x: circle_x, y: circle_y } = crate::fast_domain::fibre_point(fibre);
        let line_x =
            crate::fast_domain::line_node(domain::FibreIndex::new(u / 4 * 4).map_err(|_| Error::Query)?);
        let line_y = crate::fast_domain::line_node(
            domain::FibreIndex::new(u / 4 * 4 + 3).map_err(|_| Error::Query)?,
        );
        let z = line_x.mul(line_x).double().sub(M31::ONE);
        let check = |d: M31, bytes: &[u8]| -> Result<M31, Error> {
            let x = M31(u32::from_le_bytes(bytes.try_into().map_err(|_| Error::Parse)?));
            if x.0 >= aspis_core::field::P || x.mul(d) != M31::ONE {
                return Err(Error::Query);
            }
            Ok(x)
        };
        inverses.push([
            check(circle_x, &row[0..4])?,
            check(circle_y, &row[4..8])?,
            check(line_x, &row[8..12])?,
            check(line_y, &row[12..16])?,
            check(z, &row[16..20])?,
        ]);
        line_z.push(z);
    }
    Ok(QueryGeometryF5 { inverses, line_z })
}

struct ProjectedF5 {
    circle: Vec<[F; 4]>,
    line: Vec<[F; 2]>,
}

#[inline(never)]
fn projected_f5(w: &[F; QUERIES], geo: &QueryGeometryF5) -> Result<ProjectedF5, Error> {
    let mut circle = Vec::with_capacity(QUERIES);
    let mut line = Vec::with_capacity(QUERIES);
    for i in 0..QUERIES {
        let [ix, iy, _, _, lz] = geo.inverses[i];
        let r = w[i].mul_m31(QUARTER);
        let ixiy = ix.mul(iy);
        circle.push([r, r.mul_m31(iy), r.mul_m31(ix), r.mul_m31(ixiy)]);
        line.push([r, r.mul_m31(lz)]);
    }
    Ok(ProjectedF5 { circle, line })
}

/// First-fold column aggregation in F for 26 base M31 columns + 2 F columns (H at 26, D at 27).
/// C1 stores 26 base M31 lanes + 5 limbs of D (stride 124 B/point);
/// C2 stores 5 limbs of H (stride 20 B/point).
#[inline(never)]
pub fn joint_base_f5(
    openings: &[u8],
    g: &[F; COLS],
    circle: &[[F; 4]],
) -> Result<[F; 4], Error> {
    const LANES: usize = BASE_COLS + 10; // 36 M31 lanes: 0..26 base, 26..31 D, 31..36 H
    let mut raw = aspis_core::r0::heap::filled(20 * LANES, 0u64).map_err(|_| Error::Allocation)?;
    let acc: &mut [u64] = raw.as_mut_slice();
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        let mut l = [0u64; 20];
        for k in 0..4 {
            let c = circle[i][k].0;
            l[5 * k] = c[0] as u64;
            l[5 * k + 1] = c[1] as u64;
            l[5 * k + 2] = c[2] as u64;
            l[5 * k + 3] = c[3] as u64;
            l[5 * k + 4] = c[4] as u64;
        }
        for lane in 0..LANES {
            let (at, stride) = if lane < BASE_COLS + 5 {
                (4 * lane, C1_POINT_BYTES)
            } else {
                (C1_LEAF_BYTES + 4 * (lane - (BASE_COLS + 5)), 20)
            };
            let read = |o: usize| u64::from(u32::from_le_bytes([q[o], q[o + 1], q[o + 2], q[o + 3]]));
            let v0 = read(at);
            let v1 = read(stride + at);
            let v2 = read(2 * stride + at);
            let v3 = read(3 * stride + at);
            let u = v0 + v1;
            let w = v2 + v3;
            let x = v0 + P_U64 - v1;
            let y = v3 + P_U64 - v2;
            let m0 = fold_m31(u + w);
            let m1 = fold_m31(x + y);
            let m2 = fold_m31(u + 2 * P_U64 - w);
            let m3 = fold_m31(x + 2 * P_U64 - y);
            let row = &mut acc[20 * lane..20 * lane + 20];
            row[0] += l[0] * m0;
            row[1] += l[1] * m0;
            row[2] += l[2] * m0;
            row[3] += l[3] * m0;
            row[4] += l[4] * m0;
            row[5] += l[5] * m1;
            row[6] += l[6] * m1;
            row[7] += l[7] * m1;
            row[8] += l[8] * m1;
            row[9] += l[9] * m1;
            row[10] += l[10] * m2;
            row[11] += l[11] * m2;
            row[12] += l[12] * m2;
            row[13] += l[13] * m2;
            row[14] += l[14] * m2;
            row[15] += l[15] * m3;
            row[16] += l[16] * m3;
            row[17] += l[17] * m3;
            row[18] += l[18] * m3;
            row[19] += l[19] * m3;
        }
        if i % 3 == 2 {
            for j in 0..acc.len() {
                acc[j] = fold_m31(acc[j]);
            }
        }
    }
    let mut dots: [DenseDot; 4] = core::array::from_fn(|_| DenseDot::new());
    for j in 0..BASE_COLS {
        for k in 0..4 {
            let a = 20 * j + 5 * k;
            let val = F([
                red_u64(acc[a]),
                red_u64(acc[a + 1]),
                red_u64(acc[a + 2]),
                red_u64(acc[a + 3]),
                red_u64(acc[a + 4]),
            ]);
            dots[k].push(g[j], val);
        }
    }
    // Lanes 26..31 in acc are D (column 27); lanes 31..36 in acc are H (column 26).
    for (col_idx, base_lane) in [(27usize, BASE_COLS), (26usize, BASE_COLS + 5)] {
        for k in 0..4 {
            let mut c = [0u64; 9];
            for m in 0..5 {
                let a = 20 * (base_lane + m) + 5 * k;
                for d in 0..5 {
                    c[m + d] += fold_m31(acc[a + d]);
                }
            }
            let val = F([
                red_u64(c[0] + 6 * c[5]),
                red_u64(c[1] + c[5] + 6 * c[6]),
                red_u64(c[2] + c[6] + 6 * c[7]),
                red_u64(c[3] + c[7] + 6 * c[8]),
                red_u64(c[4] + c[8]),
            ]);
            dots[k].push(g[col_idx], val);
        }
    }
    Ok(dots.map(|d| d.finish()))
}

#[inline(always)]
fn cubic_f(alpha: F, h: [F; 4]) -> F {
    h[3].mul_add(alpha, h[2]).mul_add(alpha, h[1]).mul_add(alpha, h[0])
}

#[inline(never)]
pub fn line_sums_and_cubic_f5(
    openings: &[u8],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    alpha: [F; 2],
    merged: [F; 4],
) -> (F, F, F) {
    let lhs1 = cubic_f(alpha[0], merged);
    let mut dots: [DenseDot; 5] = core::array::from_fn(|_| DenseDot::new());
    const FOLDED_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES + FOLDED_OFF..i * OPENING_BYTES + FOLDED_OFF + FOLDED_LEAF_BYTES];
        let v: [F; 4] = core::array::from_fn(|s| field_f(q, s));
        let [_, _, lx, ly, _] = geo.inverses[i];
        let u = v[0].add(v[1]);
        let t = v[2].add(v[3]);
        let a = v[0].sub(v[1]).mul_m31(lx);
        let b = v[3].sub(v[2]).mul_m31(ly);
        let l0 = line[i][0];
        let lz = line[i][1];
        dots[0].push(u.add(t), l0);
        dots[1].push(a.add(b), l0);
        dots[2].push(u.sub(t), lz);
        dots[3].push(a.sub(b), lz);
        dots[4].push(v[(queries[i] as usize) & 3], w[i]);
    }
    let out = dots.map(|d| d.finish());
    (lhs1, out[4], cubic_f(alpha[1], [out[0], out[1], out[2], out[3]]))
}

#[inline(never)]
fn finish_relation_round_f5(round_bytes: &[u8], alpha: F, claim: F) -> Result<F, Error> {
    let c: [F; 7] = core::array::from_fn(|i| field_f(round_bytes, i));
    if c[0].add(c[4]) != claim.mul_m31(QUARTER) {
        return Err(Error::Relation);
    }
    let mut acc = c[6];
    let mut i = 6;
    while i > 0 {
        i -= 1;
        acc = acc.mul_add(alpha, c[i]);
    }
    Ok(acc)
}

#[inline(never)]
fn final_rounds_f5<H: Digest32>(
    t: &mut TranscriptF5<H>,
    certificate: &[u8],
    start: F,
) -> Result<(F, [F; 6]), Error> {
    let mut current = start;
    let mut r = [F::ZERO; 6];
    for b in 0..6 {
        let bytes = &certificate[40 * b..40 * b + 40];
        let c0 = match F::from_le_bytes(&bytes[..20]) { Some(v) => v, None => return Err(Error::Parse) };
        let c2 = match F::from_le_bytes(&bytes[20..40]) { Some(v) => v, None => return Err(Error::Parse) };
        r[b] = t.scalar_f(ROW_ROUND + b as u8, bytes, false);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_add(r[b], c1).mul_add(r[b], c0);
    }
    Ok((current, r))
}

#[inline(never)]
fn equality_tables_f5(r: &[F; 6]) -> Result<(Vec<F>, [[F; 4]; 3]), Error> {
    let mut eq = aspis_core::r0::heap::filled(64, F::ZERO).map_err(|_| Error::Allocation)?;
    let digits: [[F; 4]; 3] = core::array::from_fn(|d| {
        let (a, b) = (r[2 * d], r[2 * d + 1]);
        let ab = a.mul(b);
        [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab]
    });
    eq[..4].copy_from_slice(&digits[0]);
    let mut n = 4;
    for b in 2..6 {
        for j in 0..n {
            let high = eq[j].mul(r[b]);
            eq[j + n] = high;
            eq[j] = eq[j].sub(high);
        }
        n *= 2;
    }
    Ok((eq, digits))
}

#[inline(never)]
fn final_message_at_f5(final_message: &[u8], eq: &[F; 64]) -> F {
    let mut dot = DenseDot::new();
    for j in 0..64 {
        dot.push(field_f(final_message, j), eq[j]);
    }
    dot.finish()
}

#[inline(never)]
fn query_weight_mle_pairs_f5(
    geo: &QueryGeometryF5,
    r: &[F; 6],
    digits: &[[F; 4]; 3],
    powers: &[F; QUERIES],
) -> F {
    let pairs: [[[u64; 5]; 3]; 3] = core::array::from_fn(|q| {
        let a = r[2 * q];
        let b = r[2 * q + 1];
        let ab = digits[q][3];
        [a.0.map(|v| v as u64), b.0.map(|v| v as u64), ab.0.map(|v| v as u64)]
    });
    let mut dot = DenseDot::new();
    for i in 0..QUERIES {
        let z = geo.line_z[i];
        let mut node = z.mul(z).double().sub(M31::ONE);
        let mut product = F::ONE;
        for q in 0..3 {
            let a0 = node.sub(M31::ONE);
            node = node.mul(node).double().sub(M31::ONE);
            let a1 = node.sub(M31::ONE);
            if q < 2 {
                node = node.mul(node).double().sub(M31::ONE);
            }
            let (x0, x1, x01) = (
                u64::from(a0.0),
                u64::from(a1.0),
                u64::from(a0.mul(a1).0),
            );
            let [p0, p1, p01] = &pairs[q];
            let factor = F([
                red_u64(1 + p0[0] * x0 + p1[0] * x1 + p01[0] * x01),
                red_u64(p0[1] * x0 + p1[1] * x1 + p01[1] * x01),
                red_u64(p0[2] * x0 + p1[2] * x1 + p01[2] * x01),
                red_u64(p0[3] * x0 + p1[3] * x1 + p01[3] * x01),
                red_u64(p0[4] * x0 + p1[4] * x1 + p01[4] * x01),
            ]);
            product = if q == 0 { factor } else { product.mul(factor) };
        }
        dot.push(product, powers[i]);
    }
    dot.finish()
}

fn claims_bytes_f5(claim: F, rhs2: F) -> [u8; 40] {
    let mut out = [0u8; 40];
    out[..20].copy_from_slice(&claim.to_le_bytes());
    out[20..40].copy_from_slice(&rhs2.to_le_bytes());
    out
}

#[inline(never)]
fn final_sumcheck_checks_f5<H: Digest32>(
    p: &PreparedF5,
    final_message: &[u8],
    claim: F,
    rhs2: F,
    geo: &QueryGeometryF5,
    certificate: &[u8],
    hash: H,
    powers: &[F; QUERIES],
) -> Result<(), Error> {
    let mut t = TranscriptF5::resume(hash, p.state);
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_f5(claim, rhs2), false);
    let (current, r) = final_rounds_f5(&mut t, certificate, claim.add(rhs2.mul(lambda)))?;
    let (eq_buf, digits) = equality_tables_f5(&r)?;
    let eq: &[F; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;
    let f_at = final_message_at_f5(final_message, eq);
    let weights = PointWeightsF5::new(*p.point_alpha, &p.z)?;
    let w_at = weights.at_table(p.alpha, p.kappa, r, eq, &digits);
    let q_at = query_weight_mle_pairs_f5(geo, &r, &digits, powers);
    let combined = w_at.add(q_at.mul(lambda));
    if f_at.mul(combined) != current {
        return Err(Error::Relation);
    }
    Ok(())
}

#[inline(always)]
fn batch_leaf_f5<H: Digest32>(hash: H, tree: usize, q: &[u8]) -> [u8; 32] {
    match tree {
        0 => private_leaf_hash_with_digest(
            hash,
            merkle::C1_TAG,
            &q[..C1_LEAF_BYTES],
            q[C1_LEAF_BYTES + C2_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES + 32]
                .try_into()
                .unwrap(),
        ),
        1 => private_leaf_hash_with_digest(
            hash,
            merkle::C2_TAG,
            &q[C1_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES],
            q[C1_LEAF_BYTES + C2_LEAF_BYTES + 32..C1_LEAF_BYTES + C2_LEAF_BYTES + 64]
                .try_into()
                .unwrap(),
        ),
        _ => {
            const FOLD_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
            private_leaf_hash_with_digest(
                hash,
                0x72,
                &q[FOLD_OFF..FOLD_OFF + FOLDED_LEAF_BYTES],
                q[FOLD_OFF + FOLDED_LEAF_BYTES..FOLD_OFF + FOLDED_LEAF_BYTES + 32]
                    .try_into()
                    .unwrap(),
            )
        }
    }
}

#[inline(never)]
fn oct_parents_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    val: &mut [[u8; 32]; QUERIES],
    mut n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    let mut at = 0usize;
    let mut level = 0;
    while level < 8 {
        match oct_level(hash, ix, val, n, at, nodes) {
            Some((end, w)) => { at = end; n = w; }
            None => break,
        }
        level += 1;
    }
    if level != 8 { return Err(Error::Parse); }
    if n != 1 || ix[0] != 0 || val[0] != *root {
        return Err(Error::Merkle);
    }
    if nodes[at..]
        .chunks_exact(8)
        .any(|b| u64::from_le_bytes(b.try_into().unwrap()) != 0)
    {
        return Err(Error::Parse);
    }
    Ok(())
}

fn merged_keys_f5(queries: &[u32; QUERIES]) -> [u64; QUERIES] {
    let mut keys = [0u64; QUERIES];
    for i in 0..QUERIES {
        keys[i] = (u64::from(queries[i]) << 8u32) | i as u64;
    }
    for i in 1..QUERIES {
        let mut j = i;
        while j > 0 && keys[j - 1] > keys[j] {
            keys.swap(j - 1, j);
            j -= 1;
        }
    }
    keys
}

#[inline(always)]
fn merged_tree_f5<H: Digest32>(
    proof: &[u8],
    keys: &[u64; QUERIES],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<(), Error> {
    let mut idx = [0u32; multiproof::MAX_MERGED];
    let mut val = [[0u8; 32]; multiproof::MAX_MERGED];
    let mut d = 0usize;
    for &key in keys {
        let index = (key >> 8u32) as u32;
        let qi = (key & 0xff) as usize;
        let q = &proof[OFF_OPENINGS + qi * OPENING_BYTES..OFF_OPENINGS + (qi + 1) * OPENING_BYTES];
        let leaf = batch_leaf_f5(hash, tree, q);
        if d > 0 && idx[d - 1] == index {
            if val[d - 1] != leaf {
                return Err(Error::Merkle);
            }
            continue;
        }
        idx[d] = index;
        val[d] = leaf;
        d += 1;
    }
    let nodes = &proof[slot_offset(tree)..slot_offset(tree + 1)];
    oct_parents_f5(hash, root, &mut idx, &mut val, d, nodes)
}

#[inline(never)]
fn merged_merkle_f5<H: Digest32>(
    proof: &[u8],
    p: &PreparedF5,
    folded_root: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut keys = merged_keys_f5(&p.queries);
    merged_tree_f5(proof, &keys, &p.roots[0], 0, hash)?;
    merged_tree_f5(proof, &keys, &p.roots[1], 1, hash)?;
    for i in 0..QUERIES {
        let k = &mut keys[i];
        *k = ((*k >> 10u32) << 8u32) | (*k & 255);
    }
    merged_tree_f5(proof, &keys, folded_root, 2, hash)
}

#[inline(never)]
pub fn verify_unobserved<H: Digest32>(
    public: Public<'_>,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    parse_shape_f5(proof)?;
    canonical_scan_f5(proof)?;
    let mut g = [F::ZERO; COLS];
    let p = PreparedF5::from_proof(public, proof, hash, &mut g)?;
    let geo = checked_geometry_f5(&p.queries, &proof[OFF_GEOMETRY..])?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_f5(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_f5(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_f5(&proof[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_f5(&proof[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;
    final_sumcheck_checks_f5(
        &p,
        &proof[OFF_FINAL..OFF_OPENINGS],
        claim1,
        rhs2,
        &geo,
        &proof[OFF_CERTIFICATE..OFF_CERTIFICATE + CERTIFICATE_BYTES],
        hash,
        &w,
    )?;
    let folded_root: [u8; 32] = proof[OFF_FOLDED_ROOT..OFF_ROUND1].try_into().unwrap();
    merged_merkle_f5(proof, &p, &folded_root, hash)
}

#[inline(always)]
pub fn verify<H: Digest32>(
    public: Public<'_>,
    proof: &[u8],
    hash: H,
    _obs: Observer,
) -> Result<(), Error> {
    verify_unobserved(public, proof, hash)
}


#[inline(always)]
fn oct_level<H: Digest32>(hash: H, ix: &mut [u32; QUERIES], val: &mut [[u8; 32]; QUERIES],
    n: usize, mut at: usize, nodes: &[u8]) -> Option<(usize, usize)> {
    let mut i = 0;
    let mut w = 0;
    let mut tmp = [0u8; 32];
    while i < n {
        let parent = ix[i] >> 3u32;
        match oct_digest(hash, ix, val, n, i, at, nodes, parent, &mut tmp) {
            Some((next, end)) => { i = next; at = end; }
            None => break,
        }
        val[w] = tmp;
        ix[w] = parent;
        w += 1;
    }
    if i == n { Some((at, w)) } else { None }
}

#[inline(always)]
fn oct_digest<H: Digest32>(hash: H, ix: &[u32; QUERIES], val: &[[u8; 32]; QUERIES],
    n: usize, mut i: usize, mut at: usize, nodes: &[u8], parent: u32, tmp: &mut [u8; 32]) -> Option<(usize, usize)> {
    let prefix8: [u8; 2] = [0x52, 8];
    if i + 1 == n || ix[i + 1] >> 3u32 != parent {
        let sib = nodes.get(at..at + 224)?;
        let slot = (ix[i] as usize) & 7;
        if slot == 0 {
            hash.digest_into(&[&prefix8, &val[i], sib], tmp);
        } else if slot == 7 {
            hash.digest_into(&[&prefix8, sib, &val[i]], tmp);
        } else {
            let cut = slot * 32;
            hash.digest_into(&[&prefix8, &sib[..cut], &val[i], &sib[cut..]], tmp);
        }
        return Some((i + 1, at + 224));
    }
    let mut spans = [(0usize, 0usize); 10];
    let mut k = 1usize;
    let mut next = 0usize;
    let mut fail = false;
    while i < n {
        if ix[i] >> 3u32 != parent { break; }
        let slot = (ix[i] as usize) & 7;
        if slot > next {
            let end = at + 32 * (slot - next);
            if end > nodes.len() { fail = true; break; }
            spans[k] = (at, end - at);
            k += 1;
            at = end;
        }
        spans[k] = (i, 0);
        k += 1;
        next = slot + 1;
        i += 1;
    }
    if fail { return None; }
    if next < 8 {
        let end = at + 32 * (8 - next);
        nodes.get(at..end)?;
        spans[k] = (at, end - at);
        k += 1;
        at = end;
    }
    let slices: [&[u8]; 10] = [&prefix8,
        segment(val, nodes, spans[1]),
        segment(val, nodes, spans[2]),
        segment(val, nodes, spans[3]),
        segment(val, nodes, spans[4]),
        segment(val, nodes, spans[5]),
        segment(val, nodes, spans[6]),
        segment(val, nodes, spans[7]),
        segment(val, nodes, spans[8]),
        segment(val, nodes, spans[9]),
    ];
    hash.digest_into(&slices[..k], tmp);
    Some((i, at))
}

#[cfg(feature = "prover")]
pub fn compute_geometry_hints_f5(queries: &[u32; QUERIES]) -> Result<Vec<u8>, Error> {
    use aspis_core::r0::CodeField;
    let mut out = Vec::with_capacity(GEOMETRY_BYTES);
    for &query in queries {
        let u = query as usize;
        let fibre = domain::FibreIndex::new(u).map_err(|_| Error::Query)?;
        let domain::Point { x: circle_x, y: circle_y } = crate::fast_domain::fibre_point(fibre);
        let line_x =
            crate::fast_domain::line_node(domain::FibreIndex::new(u / 4 * 4).map_err(|_| Error::Query)?);
        let line_y = crate::fast_domain::line_node(
            domain::FibreIndex::new(u / 4 * 4 + 3).map_err(|_| Error::Query)?,
        );
        let z = line_x.mul(line_x).double().sub(M31::ONE);
        for d in [circle_x, circle_y, line_x, line_y, z] {
            let inv = d.try_inv().ok_or(Error::Query)?;
            out.extend_from_slice(&inv.0.to_le_bytes());
        }
    }
    Ok(out)
}

#[cfg(feature = "prover")]
pub fn build_certificate_and_hints_f5<H: Digest32>(
    public: Public<'_>,
    prefix_with_nodes: &[u8],
    hash: H,
) -> Result<Vec<u8>, Error> {
    // Prefix has OFF_CERTIFICATE bytes (header..nodes). Build full 95,659-byte proof.
    if prefix_with_nodes.len() != OFF_CERTIFICATE {
        return Err(Error::Parse);
    }
    let mut g = [F::ZERO; COLS];
    // Temporarily pad with zeros for PreparedF5::from_proof (which only reads up to OFF_OPENINGS).
    let mut buf = Vec::with_capacity(crate::f5_format::PROOF_BYTES);
    buf.extend_from_slice(prefix_with_nodes);
    buf.resize(crate::f5_format::PROOF_BYTES, 0);
    let p = PreparedF5::from_proof(public, &buf, hash, &mut g)?;
    let hints = compute_geometry_hints_f5(&p.queries)?;
    let geo = checked_geometry_f5(&p.queries, &hints)?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &buf[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_f5(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_f5(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_f5(&buf[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_f5(&buf[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;

    let weights = PointWeightsF5::new(*p.point_alpha, &p.z)?;
    let kp = powers_f::<7>(p.kappa);
    let final_msg = &buf[OFF_FINAL..OFF_OPENINGS];
    let mut f: Vec<F> = (0..64).map(|j| field_f(final_msg, j)).collect();
    let relation: Vec<F> = (0..64)
        .map(|j| {
            let mut acc = F::ZERO;
            for k in 0..7 {
                acc = acc.add(kp[k].mul(weights.dual_raw(k, j, &p.alpha)));
            }
            acc
        })
        .collect();
    // Query weight vector w_j = sum_i rho^i * basis_j(line_z_i)
    let mut query = alloc::vec![F::ZERO; 64];
    for i in 0..QUERIES {
        let z = geo.line_z[i];
        let mut node = z.mul(z).double().sub(M31::ONE);
        let mut basis = [M31::ONE; 64];
        let mut n = 1usize;
        for _ in 0..6 {
            for j in 0..n {
                basis[n + j] = basis[j].mul(node);
            }
            node = node.mul(node).double().sub(M31::ONE);
            n *= 2;
        }
        for j in 0..64 {
            query[j] = query[j].add(w[i].mul_m31(basis[j]));
        }
    }

    let mut t = TranscriptF5::resume(hash, p.state);
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_f5(claim1, rhs2), false);
    let mut u: Vec<F> = (0..64)
        .map(|j| relation[j].add(lambda.mul(query[j])))
        .collect();
    let half = M31(1 << 30);
    let mut cert = Vec::with_capacity(CERTIFICATE_BYTES);
    for b in 0..6 {
        let n = f.len() / 2;
        let (mut s0, mut s1, mut s2) = (F::ZERO, F::ZERO, F::ZERO);
        for m in 0..n {
            s0 = s0.add(f[2 * m].mul(u[2 * m]));
            s1 = s1.add(f[2 * m + 1].mul(u[2 * m + 1]));
            let f2 = f[2 * m + 1].double().sub(f[2 * m]);
            let u2 = u[2 * m + 1].double().sub(u[2 * m]);
            s2 = s2.add(f2.mul(u2));
        }
        let c2 = s2.sub(s1).sub(s1).add(s0).mul_m31(half);
        cert.extend_from_slice(&s0.to_le_bytes());
        cert.extend_from_slice(&c2.to_le_bytes());
        let r = t.scalar_f(ROW_ROUND + b as u8, &cert[40 * b..40 * b + 40], false);
        f = (0..n)
            .map(|m| f[2 * m].add(f[2 * m + 1].sub(f[2 * m]).mul(r)))
            .collect();
        u = (0..n)
            .map(|m| u[2 * m].add(u[2 * m + 1].sub(u[2 * m]).mul(r)))
            .collect();
    }
    buf[OFF_CERTIFICATE..OFF_GEOMETRY].copy_from_slice(&cert);
    buf[OFF_GEOMETRY..].copy_from_slice(&hints);
    Ok(buf)
}

#[inline(always)]
fn segment<'a>(val: &'a [[u8; 32]; QUERIES], nodes: &'a [u8], span: (usize, usize)) -> &'a [u8] {
    let (start, len) = span;
    if len == 0 { return &val[start]; }
    &nodes[start..start + len]
}
