//! Native quintic F semantic transcript, counter-redraw OOD sampler, and PreparedF5.

use alloc::boxed::Box;
use alloc::vec::Vec;
use aspis_core::field::quintic::{
    circle_point_from_param_f, fold_m31, gamma_sample_f, ordinary_sample_f, red1, red_u64,
    DenseDot, Quintic as F, QuinticCirclePoint, P_U32,
};
use aspis_core::Digest32;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::f5_format::{
    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FOLDED_ROOT, OFF_FINAL,
    OFF_INACTIVE, OFF_ROUND0, OFF_SEMANTIC, OFF_Y1, SEMANTIC_PREFIX_BYTES,
};
use crate::f5_weights::{field_f, kappa_sum_f, powers_f};
use crate::r1_wire;
use crate::transport::Variant;
use crate::verifier::Error;

pub const OOD_MAX_ATTEMPTS: u8 = 16;

pub struct TranscriptF5<H: Digest32> {
    pub state: [u8; 32],
    hash: H,
}

impl<H: Digest32> TranscriptF5<H> {
    pub fn new(hash: H, semantic_state: [u8; 32], variant: Variant) -> Self {
        let domain: &[u8] = b"UNPROVED:V2:F5:PRIVATE-SALTED:P3";
        Self {
            state: hash.digest(&[domain, &[variant.tag()], &semantic_state]),
            hash,
        }
    }

    pub fn resume(hash: H, state: [u8; 32]) -> Self {
        Self { state, hash }
    }

    pub fn absorb(&mut self, row: u8, payload: &[u8]) {
        self.state = self.hash.digest(&[
            &self.state,
            &[0, 0xa0 + row],
            &(payload.len() as u32).to_le_bytes(),
            payload,
        ]);
    }

    pub fn block(&mut self, row: u8, payload: &[u8]) -> [u8; 32] {
        self.absorb(row, payload);
        let block = self.hash.digest(&[&self.state, &[1]]);
        self.state = self.hash.digest(&[&self.state, &[2]]);
        block
    }

    pub fn scalar_f(&mut self, row: u8, payload: &[u8], nonzero: bool) -> F {
        let block = self.block(row, payload);
        if nonzero {
            gamma_sample_f(&block)
        } else {
            ordinary_sample_f(&block)
        }
    }

    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; 17], Error> {
        let mut inner = crate::transcript::Transcript::resume(self.hash, self.state);
        let q = inner.queries(row, payload)?;
        self.state = inner.state;
        Ok(q)
    }
}

/// Deterministic counter-redraw OOD circle sampler over F \ M31 (no fallback point).
#[inline(never)]
pub fn sample_ood_f_one<H: Digest32>(
    state: [u8; 32],
    row: u8,
    framed: &[u8],
    hash: H,
) -> Option<(QuinticCirclePoint, [u8; 32])> {
    let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], framed]);
    let mut counter = 0u8;
    while counter < OOD_MAX_ATTEMPTS {
        let block = hash.digest(&[&absorbed, &[1, counter]]);
        let t = ordinary_sample_f(&block);
        if let Some(pt) = circle_point_from_param_f(t) {
            let next = hash.digest(&[&absorbed, &[2, counter]]);
            return Some((pt, next));
        }
        counter += 1;
    }
    None
}

#[inline(never)]
pub fn sample_ood_f_pair<H: Digest32>(
    state: [u8; 32],
    r25: &[u8],
    r26: &[u8],
    hash: H,
) -> Option<([QuinticCirclePoint; 2], [u8; 32])> {
    let (z0, state1) = sample_ood_f_one(state, 25, r25, hash)?;
    let (z1, state2) = sample_ood_f_one(state1, 26, r26, hash)?;
    if z0 == z1 {
        return None;
    }
    Some(([z0, z1], state2))
}

#[inline(never)]
pub fn decode_f_slice(bytes: &[u8], count: usize) -> Result<Vec<F>, Error> {
    if bytes.len() != count * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut out = aspis_core::r0::heap::filled(count, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut bad = 0u32;
    for (i, b) in bytes.chunks_exact(20).enumerate() {
        let l0 = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let l1 = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let l2 = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let l3 = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        let l4 = u32::from_le_bytes([b[16], b[17], b[18], b[19]]);
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        out[i] = F([l0, l1, l2, l3, l4]);
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    Ok(out)
}

#[inline(never)]
pub fn wide_round_f5(bytes: &[u8], running: F, alpha: F) -> Result<F, Error> {
    let mut p = [[0u64; 5]; 28];
    let mut sums = [0u64; 5];
    let mut bad = 0u32;
    for (i, b) in bytes.chunks_exact(20).enumerate() {
        let l0 = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let l1 = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let l2 = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let l3 = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        let l4 = u32::from_le_bytes([b[16], b[17], b[18], b[19]]);
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        p[i] = [l0 as u64, l1 as u64, l2 as u64, l3 as u64, l4 as u64];
        sums[0] += p[i][0];
        sums[1] += p[i][1];
        sums[2] += p[i][2];
        sums[3] += p[i][3];
        sums[4] += p[i][4];
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    if red_u64(sums[0] + p[0][0]) != running.0[0] { return Err(Error::Semantic); }
    if red_u64(sums[1] + p[0][1]) != running.0[1] { return Err(Error::Semantic); }
    if red_u64(sums[2] + p[0][2]) != running.0[2] { return Err(Error::Semantic); }
    if red_u64(sums[3] + p[0][3]) != running.0[3] { return Err(Error::Semantic); }
    if red_u64(sums[4] + p[0][4]) != running.0[4] { return Err(Error::Semantic); }
    let b0 = alpha.0[0] as u64;
    let b1 = alpha.0[1] as u64;
    let b2 = alpha.0[2] as u64;
    let b3 = alpha.0[3] as u64;
    let b4 = alpha.0[4] as u64;
    let mut a = p[27];
    let mut j = 27;
    while j > 0 {
        j -= 1;
        let a0 = a[0];
        let a1 = a[1];
        let a2 = a[2];
        let a3 = a[3];
        let a4 = a[4];
        let c0 = fold_m31(a0 * b0);
        let c1 = fold_m31(a0 * b1 + a1 * b0);
        let c2 = fold_m31(a0 * b2 + a1 * b1 + a2 * b0);
        let c3 = fold_m31(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        let c4 = fold_m31(fold_m31(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) + a4 * b0);
        let c5 = fold_m31(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1);
        let c6 = fold_m31(a2 * b4 + a3 * b3 + a4 * b2);
        let c7 = fold_m31(a3 * b4 + a4 * b3);
        let c8 = fold_m31(a4 * b4);
        let pj = p[j];
        a = [
            red1(c0 + 6 * c5 + pj[0]) as u64,
            red1(c1 + c5 + 6 * c6 + pj[1]) as u64,
            red1(c2 + c6 + 6 * c7 + pj[2]) as u64,
            red1(c3 + c7 + 6 * c8 + pj[3]) as u64,
            red1(c4 + c8 + pj[4]) as u64,
        ];
    }
    let out = [a[0] as u32, a[1] as u32, a[2] as u32, a[3] as u32, a[4] as u32];
    if out[0] >= P_U32 || out[1] >= P_U32 || out[2] >= P_U32 || out[3] >= P_U32 || out[4] >= P_U32 {
        return Err(Error::Semantic);
    }
    Ok(F(out))
}

#[inline(never)]
pub fn read_state_f5<H: Digest32>(
    public: Public<'_>,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    if sem_prefix.len() != SEMANTIC_PREFIX_BYTES {
        return Err(Error::Semantic);
    }
    let public_bytes = public.public_bytes().map_err(|_| Error::Semantic)?;
    let root = &sem_prefix[..32];
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        DOMAIN_TAG,
        &[0],
        &(public_bytes.len() as u32).to_le_bytes(),
        &public_bytes,
        root,
    ]);
    let mut wide = [F::ZERO; 15];
    let mut alpha = [F::ZERO; 10];
    let (at, state, running) = read_rows(sem_prefix, hash, state, &mut wide, &mut alpha)?;
    let tail = &sem_prefix[at..];
    let payload25 = parse_record_f5(25, tail)?;
    let values = decode_f_slice(payload25, 4 * COLS)?;
    let claims: &[[F; COLS]; 3] = values[..3 * COLS]
        .as_chunks::<COLS>()
        .0
        .try_into()
        .map_err(|_| Error::Semantic)?;
    let terminal = public
        .terminal_f5(claims, &alpha, &wide)
        .map_err(|_| Error::Semantic)?;
    // Single F mask column D is lane 27 -> index 3*28 + 27 = 111.
    let mask = values[3 * COLS + 27];
    if running != mask.add(wide[11].mul(terminal)) {
        return Err(Error::Semantic);
    }
    Ok((alpha, values, state))
}

pub struct PreparedF5 {
    pub roots: [[u8; 32]; 2],
    pub gamma: F,
    pub kappa: F,
    pub alpha: [F; 2],
    pub rho: F,
    pub queries: [u32; 17],
    pub point_alpha: Box<[F; 10]>,
    pub z: [QuinticCirclePoint; 2],
    pub claim: F,
    pub state: [u8; 32],
}

#[inline(never)]
fn batch_parts_and_horner_f5(
    g: &[F; COLS],
    values: &[F],
    endpoint: &[F],
    y1_bytes: &[u8],
    inactive: F,
    kappa: F,
) -> F {
    let mut parts = [F::ZERO; 7];
    parts[0] = inactive;
    for row in 0..4 {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], values[COLS * row + j]);
        }
        parts[1 + row] = values[COLS * row].add(dot.finish());
    }
    {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], endpoint[j]);
        }
        parts[5] = endpoint[0].add(dot.finish());
    }
    {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], field_f(y1_bytes, j));
        }
        parts[6] = field_f(y1_bytes, 0).add(dot.finish());
    }
    kappa_sum_f(kappa, &parts)
}

impl PreparedF5 {
    #[inline(never)]
    pub fn from_proof<H: Digest32>(
        public: Public<'_>,
        proof: &[u8],
        hash: H,
        g: &mut [F; COLS],
    ) -> Result<Box<Self>, Error> {
        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];
        let r26 = &proof[OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES..OFF_Y1];
        let (point, values, state) = read_state_f5(public, sem_prefix, hash)?;
        let r25_len = 5 + 4 * COLS * F_BYTES;
        let r25 = &sem_prefix[SEMANTIC_PREFIX_BYTES - r25_len..];
        let endpoint_bytes = parse_record_f5(26, r26)?;
        let endpoint = decode_f_slice(endpoint_bytes, COLS)?;
        let (z, state) = match sample_ood_f_pair(state, r25, r26, hash) { Some(v) => v, None => return Err(Error::Semantic) };

        // c1_root at sem_prefix[0..32]; row 0 (5 B) + row 1 (5 B) + row 2 header (5 B) -> c2_root at [47..79].
        let roots = [
            sem_prefix[..32].try_into().unwrap(),
            sem_prefix[47..79].try_into().unwrap(),
        ];

        let y1_bytes = &proof[OFF_Y1..OFF_INACTIVE];
        let inactive = match F::from_le_bytes(&proof[OFF_INACTIVE..OFF_ROUND0]) { Some(v) => v, None => return Err(Error::Parse) };
        let round0 = &proof[OFF_ROUND0..OFF_FOLDED_ROOT];
        let folded_and_r1 = &proof[OFF_FOLDED_ROOT..OFF_FINAL];
        let final_message = &proof[OFF_FINAL..crate::f5_format::OFF_OPENINGS];

        let mut t = TranscriptF5::new(hash, state, Variant::S2);
        let gamma = t.scalar_f(27, y1_bytes, true);
        let kappa = t.scalar_f(28, &proof[OFF_INACTIVE..OFF_ROUND0], false);
        let alpha0 = t.scalar_f(29, round0, false);
        let alpha1 = t.scalar_f(30, folded_and_r1, false);
        let queries = t.queries(31, final_message)?;
        let rho = t.scalar_f(32, &[], false);

        *g = powers_f::<COLS>(gamma);
        let claim = batch_parts_and_horner_f5(g, &values, &endpoint, y1_bytes, inactive, kappa);
        Ok(Box::new(Self {
            roots,
            gamma,
            kappa,
            alpha: [alpha0, alpha1],
            rho,
            queries,
            point_alpha: Box::new(point),
            z,
            claim,
            state: t.state,
        }))
    }
}

#[inline(always)]
fn read_row<H: Digest32>(row: u8, sem_prefix: &[u8], at: usize, hash: H,
    state: [u8; 32], running: F) -> Result<(usize, [u8; 32], F, F), Error> {
    let size = if row < 15 {
        match row_shape_f5(row) { Some(v) => v.1, None => return Err(Error::Semantic) }
    } else { 28 * F_BYTES };
    let end = at + 5 + size;
    let record = match sem_prefix.get(at..end) { Some(v) => v, None => return Err(Error::Semantic) };
    let payload = parse_record_f5(row, record)?;
    let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);
    let block = hash.digest(&[&absorbed, &[1]]);
    let sample = ordinary_sample_f(&block);
    let next = hash.digest(&[&absorbed, &[2]]);
    let sum = if row < 14 { running } else if row == 14 {
        match F::from_le_bytes(payload) { Some(v) => v, None => return Err(Error::Semantic) }
    } else { wide_round_f5(payload, running, sample)? };
    Ok((end, next, sample, sum))
}

#[inline(always)]
fn read_rows<H: Digest32>(sem_prefix: &[u8], hash: H, mut state: [u8; 32],
    wide: &mut [F; 15], alpha: &mut [F; 10]) -> Result<(usize, [u8; 32], F), Error> {
    let mut running = F::ZERO;
    let mut at = 32usize;
    let mut failure = None;
    for row in 0..25u8 {
        match read_row(row, sem_prefix, at, hash, state, running) {
            Ok((end, next, sample, sum)) => {
                at = end;
                state = next;
                running = sum;
                match row {
                    0..=1 => wide[13 + row as usize] = sample,
                    2 => wide[12] = sample,
                    3..=14 => wide[(row - 3) as usize] = sample,
                    _ => alpha[(row - 15) as usize] = sample,
                }
            }
            Err(e) => { failure = Some(e); break; }
        }
    }
    if let Some(e) = failure { return Err(e); }
    Ok((at, state, running))
}
