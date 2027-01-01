//! Integrated Binary (F5H-A2T) + Hybrid G-aff + simultaneous-OOD one-tx verifier and prover packer.

use alloc::vec::Vec;
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{
    fold_m31, red_u64, DenseDot, Quintic as F, P_U64,
};
use aspis_core::field::M31;
use aspis_core::r0::{domain, merkle};
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::Digest32;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;
use crate::f5w24_format::{
    canonical_scan_f5, parse_shape_f5, slot_offset, BASE_COLS, C1_LEAF_BYTES, C1_POINT_BYTES,
    C2_LEAF_BYTES, C2_POINT_BYTES, CERTIFICATE_BYTES, COLS, FOLDED_LEAF_BYTES, GEOMETRY_BYTES,
    OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_NODES, OFF_OPENINGS, OFF_ROUND0,
    OFF_ROUND1, OPENING_BYTES, QUERIES, TREE_LEVELS,
};
use crate::f5w24_verify::{CanonicalPublicSlices, PreparedF5W24, TranscriptF5};
use crate::f5w24_weights::{field_f, field_g, powers_f, PointWeightsF5W24};
use crate::multiproof;
use crate::verifier::{Error, Observer};
use crate::weights::QUARTER;

pub mod format {
    pub use crate::f5w24_format::{MAGIC, PROOF_BYTES, SLOT_NODES};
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
    circle: alloc::boxed::Box<[[F; QUERIES]; 4]>,
    line: Vec<[F; 2]>,
}

#[inline(never)]
fn projected_f5(w: &[F; QUERIES], geo: &QueryGeometryF5) -> Result<ProjectedF5, Error> {
    let mut circle = alloc::boxed::Box::new([[F::ZERO; QUERIES]; 4]);
    let mut line = Vec::with_capacity(QUERIES);
    for i in 0..QUERIES {
        let [ix, iy, _, _, lz] = geo.inverses[i];
        let r = w[i].mul_m31(QUARTER);
        let ixiy = ix.mul(iy);
        circle[0][i] = r;
        circle[1][i] = r.mul_m31(iy);
        circle[2][i] = r.mul_m31(ix);
        circle[3][i] = r.mul_m31(ixiy);
        line.push([r, r.mul_m31(lz)]);
    }
    Ok(ProjectedF5 { circle, line })
}

/// Register-resident per-lane query-fold accumulation across all 17 queries.
/// Each butterfly scalar `m_k[i] = fold_m31(...) <= P + 3 < 2^31 + 3` fits in `u32`,
/// and summing 3 products plus a previously folded carry stays below `0.76 * 2^64`.
#[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(never)]
fn lane_vals_f<const STRIDE: usize>(
    openings: &[u8],
    at: usize,
    circle: &[[F; QUERIES]; 4],
) -> [F; 4] {
    let mut m0 = [0u32; QUERIES];
    let mut m1 = [0u32; QUERIES];
    let mut m2 = [0u32; QUERIES];
    let mut m3 = [0u32; QUERIES];
    let count = openings.len() / OPENING_BYTES;
    let end = if count < QUERIES { count } else { QUERIES };
    for i in 0..end {
        let chunk = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        let q = &chunk[at..at + 3 * STRIDE + 4];
        let v0 = u32::from_le_bytes([q[0], q[1], q[2], q[3]]) as u64;
        let v1 = u32::from_le_bytes([q[STRIDE], q[STRIDE + 1], q[STRIDE + 2], q[STRIDE + 3]]) as u64;
        let v2 = u32::from_le_bytes([q[2 * STRIDE], q[2 * STRIDE + 1], q[2 * STRIDE + 2], q[2 * STRIDE + 3]]) as u64;
        let v3 = u32::from_le_bytes([q[3 * STRIDE], q[3 * STRIDE + 1], q[3 * STRIDE + 2], q[3 * STRIDE + 3]]) as u64;
        let u = v0 + v1;
        let w = v2 + v3;
        let x = v0 + P_U64 - v1;
        let y = v3 + P_U64 - v2;
        m0[i] = fold_m31(u + w) as u32;
        m1[i] = fold_m31(x + y) as u32;
        m2[i] = fold_m31(u + 2 * P_U64 - w) as u32;
        m3[i] = fold_m31(x + 2 * P_U64 - y) as u32;
    }
    let ms = [m0, m1, m2, m3];
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let ck = &circle[k];
        let mk = &ms[k];
        let (mut s0, mut s1, mut s2, mut s3, mut s4) = (0u64, 0u64, 0u64, 0u64, 0u64);
        const _: () = assert!(QUERIES == 21);
        for group in 0..7 {
            let cc = &ck[group * 3..group * 3 + 3];
            let mm = &mk[group * 3..group * 3 + 3];
            let c = cc[0].0;
            let m = mm[0] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;

            let c = cc[1].0;
            let m = mm[1] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;

            let c = cc[2].0;
            let m = mm[2] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;

            s0 = fold_m31(s0);
            s1 = fold_m31(s1);
            s2 = fold_m31(s2);
            s3 = fold_m31(s3);
            s4 = fold_m31(s4);
        }
        out[k] = F([
            red_u64(s0),
            red_u64(s1),
            red_u64(s2),
            red_u64(s3),
            red_u64(s4),
        ]);
        k += 1;
    }
    out
}

#[inline(never)]
fn ext_col_vals_f<const STRIDE: usize>(
    openings: &[u8],
    base_at: usize,
    circle: &[[F; QUERIES]; 4],
) -> [F; 4] {
    let mut c = [[0u64; 9]; 4];
    let mut m = 0usize;
    while m < 5 {
        let v = lane_vals_f::<STRIDE>(openings, base_at + 4 * m, circle);
        let mut k = 0usize;
        while k < 4 {
            let limbs = v[k].0;
            c[k][m] += limbs[0] as u64;
            c[k][m + 1] += limbs[1] as u64;
            c[k][m + 2] += limbs[2] as u64;
            c[k][m + 3] += limbs[3] as u64;
            c[k][m + 4] += limbs[4] as u64;
            k += 1;
        }
        m += 1;
    }
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let ck = &c[k];
        out[k] = F([
            aspis_core::field::quintic::red1(ck[0] + 6 * ck[5]),
            aspis_core::field::quintic::red1(ck[1] + ck[5] + 6 * ck[6]),
            aspis_core::field::quintic::red1(ck[2] + ck[6] + 6 * ck[7]),
            aspis_core::field::quintic::red1(ck[3] + ck[7] + 6 * ck[8]),
            aspis_core::field::quintic::red1(ck[4] + ck[8]),
        ]);
        k += 1;
    }
    out
}

#[inline(never)]
pub fn joint_base_g(
    openings: &[u8],
    g: &[G; COLS],
    circle: &[[F; QUERIES]; 4],
) -> Result<[G; 4], Error> {
    if openings.len() != crate::f5w24_format::OPENINGS_BYTES {
        return Err(Error::Parse);
    }
    let circle_arr = circle;
    let col0 = lane_vals_f::<C1_POINT_BYTES>(openings, 0, circle_arr);
    let mut dots_lo: [DenseDot; 4] = [DenseDot::new(), DenseDot::new(), DenseDot::new(), DenseDot::new()];
    let mut dots_hi: [DenseDot; 4] = [DenseDot::new(), DenseDot::new(), DenseDot::new(), DenseDot::new()];

    let mut j = 1usize;
    while j < BASE_COLS {
        let v = lane_vals_f::<C1_POINT_BYTES>(openings, 4 * j, circle_arr);
        let gj = g[j];
        let mut k = 0usize;
        while k < 4 {
            dots_lo[k].push(gj.lo, v[k]);
            dots_hi[k].push(gj.hi, v[k]);
            k += 1;
        }
        j += 1;
    }

    // Column 29: D (lanes 27..32 of C1)
    let v_d = ext_col_vals_f::<C1_POINT_BYTES>(openings, 4 * BASE_COLS, circle_arr);
    // Column 27: H1 (lanes 0..5 of C2)
    let v_h1 = ext_col_vals_f::<C2_POINT_BYTES>(openings, C1_LEAF_BYTES, circle_arr);
    // Column 28: H2 (lanes 5..10 of C2)
    let v_h2 = ext_col_vals_f::<C2_POINT_BYTES>(openings, C1_LEAF_BYTES + 20, circle_arr);

    let mut k = 0usize;
    while k < 4 {
        dots_lo[k].push(g[29].lo, v_d[k]);
        dots_hi[k].push(g[29].hi, v_d[k]);
        dots_lo[k].push(g[27].lo, v_h1[k]);
        dots_hi[k].push(g[27].hi, v_h1[k]);
        dots_lo[k].push(g[28].lo, v_h2[k]);
        dots_hi[k].push(g[28].hi, v_h2[k]);
        k += 1;
    }

    let mut result = [G::ZERO; 4];
    for k in 0..4 {
        result[k] = G::new(dots_lo[k].finish().add(col0[k]), dots_hi[k].finish());
    }
    Ok(result)
}

#[inline(always)]
fn cubic_g(alpha: G, h: [G; 4]) -> G {
    h[3].mul_add(alpha, h[2]).mul_add(alpha, h[1]).mul_add(alpha, h[0])
}

#[inline(never)]
fn line_sums_half_g(
    openings: &[u8],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    half_idx: usize,
) -> [F; 5] {
    const FOLDED_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
    let mut terms = [[F::ZERO; QUERIES]; 5];
    let mut i = 0usize;
    while i < QUERIES {
        let q = &openings[i * OPENING_BYTES + FOLDED_OFF..i * OPENING_BYTES + FOLDED_OFF + FOLDED_LEAF_BYTES];
        let v0 = field_f(q, half_idx);
        let v1 = field_f(q, 2 + half_idx);
        let v2 = field_f(q, 4 + half_idx);
        let v3 = field_f(q, 6 + half_idx);
        let [_, _, lx, ly, _] = geo.inverses[i];
        let lxu = lx.0 as u64;
        let lyu = ly.0 as u64;
        let (mut o0, mut o1, mut o2, mut o3) = ([0u32; 5], [0u32; 5], [0u32; 5], [0u32; 5]);
        let mut l = 0usize;
        while l < 5 {
            let a0 = v0.0[l] as u64;
            let a1 = v1.0[l] as u64;
            let a2 = v2.0[l] as u64;
            let a3 = v3.0[l] as u64;
            let u = a0 + a1;
            let t = a2 + a3;
            let a = fold_m31((a0 + P_U64 - a1) * lxu);
            let b = fold_m31((a3 + P_U64 - a2) * lyu);
            o0[l] = aspis_core::field::quintic::red1(u + t);
            o1[l] = aspis_core::field::quintic::red1(a + b);
            o2[l] = aspis_core::field::quintic::red1(u + 2 * P_U64 - t);
            o3[l] = aspis_core::field::quintic::red1(a + 4 * P_U64 - b);
            l += 1;
        }
        terms[0][i] = F(o0);
        terms[1][i] = F(o1);
        terms[2][i] = F(o2);
        terms[3][i] = F(o3);
        terms[4][i] = match (queries[i] as usize) & 3 {
            0 => v0,
            1 => v1,
            2 => v2,
            _ => v3,
        };
        i += 1;
    }
    let mut out = [F::ZERO; 5];
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[0][i], line[i][0]); }
    out[0] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[1][i], line[i][0]); }
    out[1] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[2][i], line[i][1]); }
    out[2] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[3][i], line[i][1]); }
    out[3] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[4][i], w[i]); }
    out[4] = d.finish();
    out
}

#[inline(never)]
pub fn line_sums_and_cubic_g(
    openings: &[u8],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    alpha: [G; 2],
    merged: [G; 4],
) -> (G, G, G) {
    let lhs1 = cubic_g(alpha[0], merged);
    let lo = line_sums_half_g(openings, queries, geo, w, line, 0);
    let hi = line_sums_half_g(openings, queries, geo, w, line, 1);
    let out = [
        G::new(lo[0], hi[0]),
        G::new(lo[1], hi[1]),
        G::new(lo[2], hi[2]),
        G::new(lo[3], hi[3]),
    ];
    (lhs1, G::new(lo[4], hi[4]), cubic_g(alpha[1], out))
}

#[inline(never)]
fn finish_relation_round_g(round_bytes: &[u8], alpha: G, claim: G) -> Result<G, Error> {
    let c0 = field_g(round_bytes, 0);
    let c1 = field_g(round_bytes, 1);
    let c2 = field_g(round_bytes, 2);
    let c3 = field_g(round_bytes, 3);
    // Reconstruct omitted c4 from c0 + c4 = claim * QUARTER.
    let c4 = claim.mul_m31(QUARTER).sub(c0);
    let c5 = field_g(round_bytes, 4);
    let c6 = field_g(round_bytes, 5);
    let acc = c6
        .mul_add(alpha, c5)
        .mul_add(alpha, c4)
        .mul_add(alpha, c3)
        .mul_add(alpha, c2)
        .mul_add(alpha, c1)
        .mul_add(alpha, c0);
    Ok(acc)
}

#[inline(never)]
fn final_rounds_g<H: Digest32>(
    t: &mut TranscriptF5<H>,
    certificate: &[u8],
    start: G,
) -> Result<(G, [F; 6]), Error> {
    let mut current = start;
    let mut r = [F::ZERO; 6];
    for b in 0..6 {
        let bytes = &certificate[80 * b..80 * b + 80];
        let c0 = match G::from_le_bytes(&bytes[..40]) { Some(v) => v, None => return Err(Error::Parse) };
        let c2 = match G::from_le_bytes(&bytes[40..80]) { Some(v) => v, None => return Err(Error::Parse) };
        r[b] = t.scalar_f(ROW_ROUND + b as u8, bytes, false);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_f_add(r[b], c1).mul_f_add(r[b], c0);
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
        let pr = aspis_core::field::quintic::Prepared::new(r[b]);
        for j in 0..n {
            let high = pr.mul(eq[j]);
            eq[j + n] = high;
            eq[j] = eq[j].sub(high);
        }
        n *= 2;
    }
    Ok((eq, digits))
}

#[inline(never)]
fn final_message_at_g(final_message: &[u8], eq: &[F; 64]) -> G {
    let mut dot_lo = DenseDot::new();
    let mut j = 0usize;
    while j < 64 {
        dot_lo.push(field_f(final_message, 2 * j), eq[j]);
        j += 1;
    }
    let lo = dot_lo.finish();
    let mut dot_hi = DenseDot::new();
    let mut j = 0usize;
    while j < 64 {
        dot_hi.push(field_f(final_message, 2 * j + 1), eq[j]);
        j += 1;
    }
    G::new(lo, dot_hi.finish())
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

fn claims_bytes_g(claim: G, rhs2: G) -> [u8; 80] {
    let mut out = [0u8; 80];
    out[..40].copy_from_slice(&claim.to_le_bytes());
    out[40..80].copy_from_slice(&rhs2.to_le_bytes());
    out
}

#[inline(never)]
fn final_sumcheck_checks_f5<H: Digest32>(
    p: &PreparedF5W24,
    final_message: &[u8],
    claim: G,
    rhs2: G,
    geo: &QueryGeometryF5,
    certificate: &[u8],
    hash: H,
    powers: &[F; QUERIES],
) -> Result<(), Error> {
    let mut t = TranscriptF5::resume(hash, p.state);
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_g(claim, rhs2), false);
    let (current, r) = final_rounds_g(&mut t, certificate, claim.add(rhs2.mul_f(lambda)))?;
    let (eq_buf, digits) = equality_tables_f5(&r)?;
    let eq: &[F; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;
    let f_at = final_message_at_g(final_message, eq);
    let weights = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;
    let w_at = weights.at_table_g(p.alpha, p.kappa, r, eq, &digits);
    let q_at = query_weight_mle_pairs_f5(geo, &r, &digits, powers);
    let combined = w_at.add_f(q_at.mul(lambda));
    if f_at.mul(combined) != current {
        return Err(Error::Relation);
    }
    Ok(())
}

#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct PrefixedNode([u8; 40]);

impl PrefixedNode {
    #[inline(always)]
    const fn new_parent_prefixed() -> Self {
        let mut b = [0u8; 40];
        b[6] = 0x52;
        b[7] = 2;
        Self(b)
    }

    #[inline(always)]
    fn digest_mut(&mut self) -> &mut [u8; 32] {
        (&mut self.0[8..40]).try_into().unwrap()
    }
}

#[inline(always)]
fn batch_leaf_into_f5<H: Digest32>(hash: H, tree: usize, q: &[u8], out: &mut [u8; 32]) {
    match tree {
        0 => {
            let tag: [u8; 2] = [0x10, merkle::C1_TAG];
            hash.digest_into(
                &[
                    &tag,
                    &q[..C1_LEAF_BYTES],
                    &q[C1_LEAF_BYTES + C2_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES + 32],
                ],
                out,
            );
        }
        1 => {
            let tag: [u8; 2] = [0x10, merkle::C2_TAG];
            hash.digest_into(
                &[
                    &tag,
                    &q[C1_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES],
                    &q[C1_LEAF_BYTES + C2_LEAF_BYTES + 32..C1_LEAF_BYTES + C2_LEAF_BYTES + 64],
                ],
                out,
            );
        }
        _ => {
            // Folded leaf value (160 B) and salt (32 B) are contiguous on the wire -> 2 slices.
            const FOLD_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
            let tag: [u8; 2] = [0x10, 0x72];
            hash.digest_into(&[&tag, &q[FOLD_OFF..FOLD_OFF + FOLDED_LEAF_BYTES + 32]], out);
        }
    }
}

#[inline(never)]
fn verify_parents_prefixed_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    buf_a: &mut [PrefixedNode; QUERIES],
    mut n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << (TREE_LEVELS as u32)) {
        return Err(Error::Parse);
    }
    strict_order(ix, n)?;
    let mut buf_b = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut sib_buf = PrefixedNode::new_parent_prefixed();
    let mut at = 0usize;
    let nodes_len = nodes.len();

    let mut level = 0usize;
    while level < TREE_LEVELS {
        let step = if level & 1 == 0 { parent_level(hash, ix, n, at, &mut sib_buf, nodes_len, buf_a, &mut buf_b, nodes) } else { parent_level(hash, ix, n, at, &mut sib_buf, nodes_len, &buf_b, buf_a, nodes) };
        match step {
            Some((w, end)) => { n = w; at = end; },
            None => break,
        }
        level += 1;
    }
    if level != TREE_LEVELS { return Err(Error::Parse); }
    if (TREE_LEVELS & 1) == 1 {
        buf_a[0].0[8..40].copy_from_slice(&buf_b[0].0[8..40]);
    }
    if n != 1 || ix[0] != 0 || &buf_a[0].0[8..40] != root {
        return Err(Error::Merkle);
    }
    padding_check(nodes, at)
}

#[inline(always)]
fn padding_check(nodes: &[u8], at: usize) -> Result<(), Error> {
    let mut rem = &nodes[at..];
    while rem.len() >= 8 {
        if u64::from_le_bytes([rem[0], rem[1], rem[2], rem[3], rem[4], rem[5], rem[6], rem[7]]) != 0 {
            return Err(Error::Parse);
        }
        rem = &rem[8..];
    }
    Ok(())
}

#[inline(never)]
pub fn verify_parents_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    val: &mut [[u8; 32]; QUERIES],
    n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES {
        return Err(Error::Parse);
    }
    let mut buf_a = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut i = 0usize;
    while i < n {
        buf_a[i].0[8..40].copy_from_slice(&val[i]);
        i += 1;
    }
    verify_parents_prefixed_f5(hash, root, ix, &mut buf_a, n, nodes)?;
    val[0].copy_from_slice(&buf_a[0].0[8..40]);
    Ok(())
}

fn merged_keys_f5(queries: &[u32; QUERIES]) -> [u64; QUERIES] {
    let mut keys = [0u64; QUERIES];
    for i in 0..QUERIES {
        keys[i] = (u64::from(queries[i]) << 8u32) | i as u64;
    }
    for pass in 0..3 {
        let gap = [9usize, 4, 1][pass];
        let mut i = gap;
        while i < QUERIES {
            insert_key(&mut keys, i, gap);
            i += 1;
        }
    }
    keys
}

#[inline(never)]
fn merged_tree_f5<H: Digest32>(
    proof: &[u8],
    keys: &[u64; QUERIES],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<(), Error> {
    let mut idx = [0u32; QUERIES];
    let mut buf_a = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut dup = [0u8; 32];
    let mut d = 0usize;
    for &key in keys {
        let index = (key >> 8u32) as u32;
        let qi = (key & 0xff) as usize;
        let q = &proof[OFF_OPENINGS + qi * OPENING_BYTES..OFF_OPENINGS + (qi + 1) * OPENING_BYTES];
        if d > 0 && idx[d - 1] == index {
            batch_leaf_into_f5(hash, tree, q, &mut dup);
            if &buf_a[d - 1].0[8..40] != &dup {
                return Err(Error::Merkle);
            }
            continue;
        }
        batch_leaf_into_f5(hash, tree, q, buf_a[d].digest_mut());
        idx[d] = index;
        d += 1;
    }
    let nodes = &proof[slot_offset(tree)..slot_offset(tree + 1)];
    verify_parents_prefixed_f5(hash, root, &mut idx, &mut buf_a, d, nodes)
}

#[inline(never)]
fn verify_parents_pair_prefixed_f5<H: Digest32>(
    hash: H,
    root0: &[u8; 32],
    root1: &[u8; 32],
    ix: &mut [u32; QUERIES],
    buf_a0: &mut [PrefixedNode; QUERIES],
    buf_a1: &mut [PrefixedNode; QUERIES],
    mut n: usize,
    nodes0: &[u8],
    nodes1: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << (TREE_LEVELS as u32)) || nodes0.len() != nodes1.len() {
        return Err(Error::Parse);
    }
    strict_order(ix, n)?;
    let mut buf_b0 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut buf_b1 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut sib_buf = PrefixedNode::new_parent_prefixed();
    let mut at = 0usize;
    let nodes_len = nodes0.len();

    let mut level = 0usize;
    while level < TREE_LEVELS {
        let step = if level & 1 == 0 { parent_pair_level(hash, ix, n, at, &mut sib_buf, nodes_len, buf_a0, &mut buf_b0, nodes0, buf_a1, &mut buf_b1, nodes1) } else { parent_pair_level(hash, ix, n, at, &mut sib_buf, nodes_len, &buf_b0, buf_a0, nodes0, &buf_b1, buf_a1, nodes1) };
        match step {
            Some((w, end)) => { n = w; at = end; },
            None => break,
        }
        level += 1;
    }
    if level != TREE_LEVELS { return Err(Error::Parse); }
    let (got0, got1) = if (TREE_LEVELS & 1) == 0 {
        (&buf_a0[0].0[8..40], &buf_a1[0].0[8..40])
    } else {
        (&buf_b0[0].0[8..40], &buf_b1[0].0[8..40])
    };
    if n != 1 || ix[0] != 0 || got0 != root0 || got1 != root1 {
        return Err(Error::Merkle);
    }
    padding_pair_check(nodes0, nodes1, at)
}

#[inline(always)]
fn padding_pair_check(nodes0: &[u8], nodes1: &[u8], at: usize) -> Result<(), Error> {
    let mut rem0 = &nodes0[at..];
    let mut rem1 = &nodes1[at..];
    while rem0.len() >= 8 {
        let w0 = u64::from_le_bytes([rem0[0], rem0[1], rem0[2], rem0[3], rem0[4], rem0[5], rem0[6], rem0[7]]);
        let w1 = u64::from_le_bytes([rem1[0], rem1[1], rem1[2], rem1[3], rem1[4], rem1[5], rem1[6], rem1[7]]);
        if (w0 | w1) != 0 {
            return Err(Error::Parse);
        }
        rem0 = &rem0[8..];
        rem1 = &rem1[8..];
    }
    Ok(())
}

#[inline(never)]
fn merged_tree_pair_f5<H: Digest32>(
    proof: &[u8],
    keys: &[u64; QUERIES],
    root0: &[u8; 32],
    root1: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut idx = [0u32; QUERIES];
    let mut buf_a0 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut buf_a1 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut dup = [0u8; 32];
    let mut d = 0usize;
    for &key in keys {
        let index = (key >> 8u32) as u32;
        let qi = (key & 0xff) as usize;
        let q = &proof[OFF_OPENINGS + qi * OPENING_BYTES..OFF_OPENINGS + (qi + 1) * OPENING_BYTES];
        if d > 0 && idx[d - 1] == index {
            batch_leaf_into_f5(hash, 0, q, &mut dup);
            if &buf_a0[d - 1].0[8..40] != &dup {
                return Err(Error::Merkle);
            }
            batch_leaf_into_f5(hash, 1, q, &mut dup);
            if &buf_a1[d - 1].0[8..40] != &dup {
                return Err(Error::Merkle);
            }
            continue;
        }
        batch_leaf_into_f5(hash, 0, q, buf_a0[d].digest_mut());
        batch_leaf_into_f5(hash, 1, q, buf_a1[d].digest_mut());
        idx[d] = index;
        d += 1;
    }
    let nodes0 = &proof[slot_offset(0)..slot_offset(1)];
    let nodes1 = &proof[slot_offset(1)..slot_offset(2)];
    verify_parents_pair_prefixed_f5(hash, root0, root1, &mut idx, &mut buf_a0, &mut buf_a1, d, nodes0, nodes1)
}

#[inline(never)]
fn merged_merkle_f5<H: Digest32>(
    proof: &[u8],
    p: &PreparedF5W24,
    folded_root: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut keys = merged_keys_f5(&p.queries);
    merged_tree_pair_f5(proof, &keys, &p.roots[0], &p.roots[1], hash)?;
    for i in 0..QUERIES {
        let k = &mut keys[i];
        *k = ((*k >> 10u32) << 8u32) | (*k & 255);
    }
    merged_tree_f5(proof, &keys, folded_root, 2, hash)
}

#[inline(never)]
pub fn verify_unobserved<H: Digest32>(
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    verify_unobserved_with_slices(public, None, proof, hash)
}

#[inline(never)]
pub fn verify_unobserved_with_slices<H: Digest32>(
    public: &PairForestTerminalStatement24,
    slices: Option<CanonicalPublicSlices<'_>>,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    parse_shape_f5(proof)?;
    canonical_scan_f5(proof)?;
    let mut g = [G::ZERO; COLS];
    let p = PreparedF5W24::from_proof_with_slices(public, slices, proof, hash, &mut g)?;
    let geo = checked_geometry_f5(&p.queries, &proof[OFF_GEOMETRY..])?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_g(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_g(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_g(&proof[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_g(&proof[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;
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
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
    _obs: Observer,
) -> Result<(), Error> {
    verify_unobserved(public, proof, hash)
}


#[inline(always)]
fn insert_key(keys: &mut [u64; QUERIES], i: usize, gap: usize) {
    let mut j = i;
    while j >= gap && keys[j - gap] > keys[j] {
        keys.swap(j - gap, j);
        j -= gap;
    }
}

#[inline(always)]
fn parent_level<H: Digest32>(hash: H, ix: &mut [u32; QUERIES], n: usize, mut at: usize,
    sib_buf: &mut PrefixedNode, nodes_len: usize, src: &[PrefixedNode; QUERIES], dst: &mut [PrefixedNode; QUERIES], nodes: &[u8]) -> Option<(usize, usize)> {
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let cur = ix[i];
            let parent = cur >> 1u32;
            let out = dst[w].digest_mut();
            if i + 1 < n && (ix[i + 1] >> 1u32) == parent {
                // Strictly increasing `ix` guarantees cur == 2*parent and ix[i+1] == 2*parent + 1.
                hash.digest_into(&[&src[i].0[6..40], &src[i + 1].0[8..40]], out);
                ix[w] = parent;
                w += 1;
                i += 2;
            } else {
                let next_at = at + 32;
                if next_at > nodes_len {
                    break;
                }
                let sib = &nodes[at..next_at];
                if (cur & 1) == 0 {
                    hash.digest_into(&[&src[i].0[6..40], sib], out);
                } else {
                    sib_buf.0[8..40].copy_from_slice(sib);
                    hash.digest_into(&[&sib_buf.0[6..40], &src[i].0[8..40]], out);
                }
                at = next_at;
                ix[w] = parent;
                w += 1;
                i += 1;
            }
        }

    if i == n { Some((w, at)) } else { None }
}

#[inline(always)]
fn parent_pair_level<H: Digest32>(hash: H, ix: &mut [u32; QUERIES], n: usize, mut at: usize,
    sib_buf: &mut PrefixedNode, nodes_len: usize, src0: &[PrefixedNode; QUERIES], dst0: &mut [PrefixedNode; QUERIES], nodes0: &[u8], src1: &[PrefixedNode; QUERIES], dst1: &mut [PrefixedNode; QUERIES], nodes1: &[u8]) -> Option<(usize, usize)> {
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let cur = ix[i];
            let parent = cur >> 1u32;
            let out0 = dst0[w].digest_mut();
            let out1 = dst1[w].digest_mut();
            if i + 1 < n && (ix[i + 1] >> 1u32) == parent {
                hash.digest_into(&[&src0[i].0[6..40], &src0[i + 1].0[8..40]], out0);
                hash.digest_into(&[&src1[i].0[6..40], &src1[i + 1].0[8..40]], out1);
                ix[w] = parent;
                w += 1;
                i += 2;
            } else {
                let next_at = at + 32;
                if next_at > nodes_len {
                    break;
                }
                let sib0 = &nodes0[at..next_at];
                let sib1 = &nodes1[at..next_at];
                if (cur & 1) == 0 {
                    hash.digest_into(&[&src0[i].0[6..40], sib0], out0);
                    hash.digest_into(&[&src1[i].0[6..40], sib1], out1);
                } else {
                    sib_buf.0[8..40].copy_from_slice(sib0);
                    hash.digest_into(&[&sib_buf.0[6..40], &src0[i].0[8..40]], out0);
                    sib_buf.0[8..40].copy_from_slice(sib1);
                    hash.digest_into(&[&sib_buf.0[6..40], &src1[i].0[8..40]], out1);
                }
                at = next_at;
                ix[w] = parent;
                w += 1;
                i += 1;
            }
        }

    if i == n { Some((w, at)) } else { None }
}

#[inline(always)]
fn strict_order(ix: &[u32; QUERIES], n: usize) -> Result<(), Error> {
    let mut chk = 1usize;
    while chk < n {
        if ix[chk - 1] >= ix[chk] { break; }
        chk += 1;
    }
    if chk < n { Err(Error::Parse) } else { Ok(()) }
}

#[cfg(feature = "prover")]
pub fn compute_geometry_hints_f5(queries: &[u32; QUERIES]) -> Result<Vec<u8>, Error> {
    use aspis_core::r0::CodeField;
    let mut out = Vec::with_capacity(GEOMETRY_BYTES);
    let mut i = 0;
    while i < QUERIES {
        if geometry_row(queries[i], &mut out).is_err() { break; }
        i += 1;
    }
    if i != QUERIES { return Err(Error::Query); }
    Ok(out)
}

#[cfg(feature = "prover")]
fn geometry_row(query: u32, out: &mut Vec<u8>) -> Result<(), Error> {
        use aspis_core::r0::CodeField;
        let u = query as usize;
        let fibre = domain::FibreIndex::new(u).map_err(|_| Error::Query)?;
        let domain::Point { x: circle_x, y: circle_y } = crate::fast_domain::fibre_point(fibre);
        let line_x =
            crate::fast_domain::line_node(domain::FibreIndex::new(u / 4 * 4).map_err(|_| Error::Query)?);
        let line_y = crate::fast_domain::line_node(
            domain::FibreIndex::new(u / 4 * 4 + 3).map_err(|_| Error::Query)?,
        );
        let z = line_x.mul(line_x).double().sub(M31::ONE);
    let inv = match circle_x.try_inv() { Some(x) => x, None => return Err(Error::Query) };
    out.extend_from_slice(&inv.0.to_le_bytes());
    let inv = match circle_y.try_inv() { Some(x) => x, None => return Err(Error::Query) };
    out.extend_from_slice(&inv.0.to_le_bytes());
    let inv = match line_x.try_inv() { Some(x) => x, None => return Err(Error::Query) };
    out.extend_from_slice(&inv.0.to_le_bytes());
    let inv = match line_y.try_inv() { Some(x) => x, None => return Err(Error::Query) };
    out.extend_from_slice(&inv.0.to_le_bytes());
    let inv = match z.try_inv() { Some(x) => x, None => return Err(Error::Query) };
    out.extend_from_slice(&inv.0.to_le_bytes());
    Ok(())
}

#[cfg(feature = "prover")]
pub fn build_certificate_and_hints_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    prefix_with_nodes: &[u8],
    hash: H,
) -> Result<Vec<u8>, Error> {
    if prefix_with_nodes.len() != OFF_CERTIFICATE {
        return Err(Error::Parse);
    }
    let mut g = [G::ZERO; COLS];
    let mut buf = Vec::with_capacity(crate::f5w24_format::PROOF_BYTES);
    buf.extend_from_slice(prefix_with_nodes);
    buf.resize(crate::f5w24_format::PROOF_BYTES, 0);
    let p = PreparedF5W24::from_proof(public, &buf, hash, &mut g)?;
    let hints = compute_geometry_hints_f5(&p.queries)?;
    let geo = checked_geometry_f5(&p.queries, &hints)?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &buf[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_g(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_g(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_g(&buf[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_g(&buf[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;

    let weights = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;
    let kp = powers_f::<8>(p.kappa);
    let final_msg = &buf[OFF_FINAL..OFF_OPENINGS];
    let mut f = Vec::with_capacity(64);
    for j in 0..64 { f.push(field_g(final_msg, j)); }
    let mut relation = Vec::with_capacity(64);
    for j in 0..64 {
        let mut acc = G::ZERO;
        for k in 0..8 {
            acc = acc.add(weights.dual_raw_g(k, j, &p.alpha).mul_f(kp[k]));
        }
        relation.push(acc);
    }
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
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_g(claim1, rhs2), false);
    let mut u = Vec::with_capacity(64);
    for j in 0..64 { u.push(relation[j].add_f(lambda.mul(query[j]))); }
    let half = M31(1 << 30u32);
    let mut cert = Vec::with_capacity(CERTIFICATE_BYTES);
    for b in 0..6 {
        let n = f.len() / 2;
        let (mut s0, mut s1, mut s2) = (G::ZERO, G::ZERO, G::ZERO);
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
        let r = t.scalar_f(ROW_ROUND + b as u8, &cert[80 * b..80 * b + 80], false);
        let mut next = Vec::with_capacity(n);
        for m in 0..n {
            next.push(f[2 * m].add(f[2 * m + 1].sub(f[2 * m]).mul_f(r)));
        }
        f = next;
        let mut next = Vec::with_capacity(n);
        for m in 0..n {
            next.push(u[2 * m].add(u[2 * m + 1].sub(u[2 * m]).mul_f(r)));
        }
        u = next;
    }
    buf[OFF_CERTIFICATE..OFF_GEOMETRY].copy_from_slice(&cert);
    buf[OFF_GEOMETRY..].copy_from_slice(&hints);
    Ok(buf)
}

#[cfg(feature = "sbpf-mod64-fold")]
#[inline(never)]
fn lane_vals_f<const STRIDE: usize>(
    openings: &[u8],
    at: usize,
    circle: &[[F; QUERIES]; 4],
) -> [F; 4] {
    let mut m0 = [0u32; QUERIES];
    let mut m1 = [0u32; QUERIES];
    let mut m2 = [0u32; QUERIES];
    let mut m3 = [0u32; QUERIES];
    let count = openings.len() / OPENING_BYTES;
    let end = if count < QUERIES { count } else { QUERIES };
    for i in 0..end {
        let chunk = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        let q = &chunk[at..at + 3 * STRIDE + 4];
        let v0 = u32::from_le_bytes([q[0], q[1], q[2], q[3]]) as u64;
        let v1 = u32::from_le_bytes([q[STRIDE], q[STRIDE + 1], q[STRIDE + 2], q[STRIDE + 3]]) as u64;
        let v2 = u32::from_le_bytes([q[2 * STRIDE], q[2 * STRIDE + 1], q[2 * STRIDE + 2], q[2 * STRIDE + 3]]) as u64;
        let v3 = u32::from_le_bytes([q[3 * STRIDE], q[3 * STRIDE + 1], q[3 * STRIDE + 2], q[3 * STRIDE + 3]]) as u64;
        let u = v0 + v1;
        let w = v2 + v3;
        let x = v0 + P_U64 - v1;
        let y = v3 + P_U64 - v2;
        m0[i] = fold_m31(u + w) as u32;
        m1[i] = fold_m31(x + y) as u32;
        m2[i] = fold_m31(u + 2 * P_U64 - w) as u32;
        m3[i] = fold_m31(x + 2 * P_U64 - y) as u32;
    }
    let ms = [m0, m1, m2, m3];
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let ck = &circle[k];
        let mk = &ms[k];
        let (mut s0, mut s1, mut s2, mut s3, mut s4) = (0u64, 0u64, 0u64, 0u64, 0u64);
        const _: () = assert!(QUERIES == 21);
        for group in 0..5 {
            let mut j = 0usize;
            while j < 4 {
                let c = ck[group * 4 + j].0;
                let m = mk[group * 4 + j] as u64;
                s0 += c[0] as u64 * m;
                s1 += c[1] as u64 * m;
                s2 += c[2] as u64 * m;
                s3 += c[3] as u64 * m;
                s4 += c[4] as u64 * m;
                j += 1;
            }
            s0 %= P_U64;
            s1 %= P_U64;
            s2 %= P_U64;
            s3 %= P_U64;
            s4 %= P_U64;
        }
        {
            let c = ck[20].0;
            let m = mk[20] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;
        }
        out[k] = F([
            red_u64(s0),
            red_u64(s1),
            red_u64(s2),
            red_u64(s3),
            red_u64(s4),
        ]);
        k += 1;
    }
    out
}
