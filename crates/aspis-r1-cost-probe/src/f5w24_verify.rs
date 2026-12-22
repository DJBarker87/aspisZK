//! Native quintic F semantic transcript, simultaneous 3-point OOD sampler,
//! G-aff opening transcript, and PreparedF5W24.

use alloc::boxed::Box;
use alloc::vec::Vec;
use aspis_core::field::decic::{gamma_sample_g, ordinary_sample_g, Decic as G};
use aspis_core::field::quintic::{
    circle_point_from_param_f, gamma_sample_f, ordinary_sample_f, red_u64,
    DenseDot, Prepared, Quintic as F, QuinticCirclePoint, P_U32,
};
use aspis_core::Digest32;
use aspis_statement::pool_v1::f5w24_terminal::terminal_f5w24;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;
use crate::f5w24_format::{
    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FINAL, OFF_FOLDED_ROOT, QUERIES, TREE_LEVELS,
    OFF_INACTIVE, OFF_OOD, OFF_OPENINGS, OFF_ROUND0, OFF_SEMANTIC, SEMANTIC_PREFIX_BYTES,
};
use crate::f5w24_weights::field_f;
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
        let domain: &[u8] = b"UNPROVED:V2:F5G:PRIVATE-SALTED:P3";
        Self {
            state: hash.digest(&[domain, &[variant.tag()], &semantic_state]),
            hash,
        }
    }

    pub fn resume(hash: H, state: [u8; 32]) -> Self {
        Self { state, hash }
    }

    #[inline(always)]
    pub fn absorb(&mut self, row: u8, payload: &[u8]) {
        let mut hdr = [0u8; 38];
        hdr[..32].copy_from_slice(&self.state);
        hdr[32] = 0;
        hdr[33] = 0xa0 + row;
        hdr[34..38].copy_from_slice(&(payload.len() as u32).to_le_bytes());
        let mut next = [0u8; 32];
        if payload.is_empty() {
            self.hash.digest_into(&[&hdr], &mut next);
        } else {
            self.hash.digest_into(&[&hdr, payload], &mut next);
        }
        self.state = next;
    }

    #[inline(always)]
    pub fn block(&mut self, row: u8, payload: &[u8]) -> [u8; 32] {
        self.absorb(row, payload);
        let mut buf = [0u8; 33];
        buf[..32].copy_from_slice(&self.state);
        let mut block = [0u8; 32];
        buf[32] = 1;
        self.hash.digest_into(&[&buf], &mut block);
        buf[32] = 2;
        self.hash.digest_into(&[&buf], &mut self.state);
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

    #[inline(never)]
    pub fn scalar_g(&mut self, row: u8, payload: &[u8], nonzero: bool) -> G {
        self.absorb(row, payload);
        let mut buf = [0u8; 34];
        buf[..32].copy_from_slice(&self.state);
        buf[32] = 1;
        let mut b0 = [0u8; 32];
        let mut b1 = [0u8; 32];
        buf[33] = 0;
        self.hash.digest_into(&[&buf], &mut b0);
        buf[33] = 1;
        self.hash.digest_into(&[&buf], &mut b1);
        buf[32] = 2;
        self.hash.digest_into(&[&buf[..33]], &mut self.state);
        if nonzero {
            gamma_sample_g(&b0, &b1)
        } else {
            ordinary_sample_g(&b0, &b1)
        }
    }

    /// Independent affine column-batching coefficients g[0] = 1, g[1..30] in G
    /// drawn from 58 domain-separated SHA-256 blocks off one absorbed row-30 state.
    #[inline(never)]
    pub fn sample_affine_g(&mut self, row: u8, payload: &[u8]) -> [G; COLS] {
        self.absorb(row, payload);
        let mut buf = [0u8; 35];
        buf[..32].copy_from_slice(&self.state);
        buf[32] = 1;
        let mut b0 = [0u8; 32];
        let mut b1 = [0u8; 32];
        let mut out = [G::ZERO; COLS];
        out[0] = G::ONE;
        let mut j = 1usize;
        while j < COLS {
            buf[33] = j as u8;
            buf[34] = 0;
            self.hash.digest_into(&[&buf], &mut b0);
            buf[34] = 1;
            self.hash.digest_into(&[&buf], &mut b1);
            out[j] = ordinary_sample_g(&b0, &b1);
            j += 1;
        }
        buf[32] = 2;
        self.hash.digest_into(&[&buf[..33]], &mut self.state);
        out
    }

    #[inline(never)]
    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; QUERIES], Error> {
        self.absorb(row, payload);
        let mut accepted = [0u32; QUERIES];
        let mut accepted_len = 0usize;
        let mut draws = 0usize;
        let mut buf = [0u8; 33];
        let mut block = [0u8; 32];
        let mut state = self.state;
        let mut iter = 0usize;
        while iter < 8 {
            buf[..32].copy_from_slice(&state);
            buf[32] = 1;
            self.hash.digest_into(&[&buf], &mut block);
            buf[32] = 2;
            self.hash.digest_into(&[&buf], &mut state);
            let mut done = false;
            let mut i = 0usize;
            while i < 8 {
                if accepted_len == QUERIES || draws == 64 {
                    done = true;
                    break;
                }
                let j = 4 * i;
                let cand = u32::from_le_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]])
                    & ((1u32 << (TREE_LEVELS as u32)) - 1);
                draws += 1;
                let mut seen = false;
                let mut k = 0usize;
                while k < accepted_len {
                    if accepted[k] == cand {
                        seen = true;
                        break;
                    }
                    k += 1;
                }
                if !seen {
                    accepted[accepted_len] = cand;
                    accepted_len += 1;
                }
                i += 1;
            }
            if done {
                break;
            }
            iter += 1;
        }
        self.state = state;
        if accepted_len == QUERIES {
            Ok(accepted)
        } else {
            Err(Error::Transcript)
        }
    }
}

/// Simultaneous 3-point OOD circle sampler over F \ M31 (OOD.md Section 7).
/// Absorbs r27 once, draws (z0, z1, z2) atomically with tags [1, draw_idx, counter],
/// enforces pairwise distinctness, and advances once with [2, c0, c1, c2].
#[inline(never)]
pub fn sample_ood_f_simul<H: Digest32>(
    state: [u8; 32],
    r27: &[u8],
    hash: H,
) -> Option<([QuinticCirclePoint; 3], [u8; 32])> {
    let mut hdr = [0u8; 34];
    hdr[..32].copy_from_slice(&state);
    hdr[32] = 0;
    hdr[33] = 0xa0 + 27;
    let mut buf = [0u8; 36];
    let absorbed_out: &mut [u8; 32] = (&mut buf[..32]).try_into().unwrap();
    hash.digest_into(&[&hdr, r27], absorbed_out);
    buf[32] = 1;
    let mut block = [0u8; 32];
    let mut pts = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3];
    let mut counters = [0u8; 3];
    let mut draw = 0u8;
    while draw < 3 {
        buf[33] = draw;
        let mut c = 0u8;
        let mut found = false;
        while c < OOD_MAX_ATTEMPTS {
            buf[34] = c;
            hash.digest_into(&[&buf[..35]], &mut block);
            let t = ordinary_sample_f(&block);
            if let Some(pt) = circle_point_from_param_f(t) {
                pts[draw as usize] = pt;
                counters[draw as usize] = c;
                found = true;
                break;
            }
            c += 1;
        }
        if !found {
            return None;
        }
        draw += 1;
    }
    if pts[0] == pts[1] || pts[0] == pts[2] || pts[1] == pts[2] {
        return None;
    }
    buf[32] = 2;
    buf[33] = counters[0];
    buf[34] = counters[1];
    buf[35] = counters[2];
    let mut next = [0u8; 32];
    hash.digest_into(&[&buf], &mut next);
    Some((pts, next))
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
    if bytes.len() != 27 * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut coeffs = [F::ZERO; 27];
    let c0 = field_f(bytes, 0);
    coeffs[0] = c0;
    let mut bad = (c0.0[0] | c0.0[0].wrapping_add(1))
        | (c0.0[1] | c0.0[1].wrapping_add(1))
        | (c0.0[2] | c0.0[2].wrapping_add(1))
        | (c0.0[3] | c0.0[3].wrapping_add(1))
        | (c0.0[4] | c0.0[4].wrapping_add(1));
    let mut s0 = 2 * c0.0[0] as u64;
    let mut s1 = 2 * c0.0[1] as u64;
    let mut s2 = 2 * c0.0[2] as u64;
    let mut s3 = 2 * c0.0[3] as u64;
    let mut s4 = 2 * c0.0[4] as u64;

    let mut idx = 1usize;
    while idx < 27 {
        let v = field_f(bytes, idx);
        coeffs[idx] = v;
        let l0 = v.0[0];
        let l1 = v.0[1];
        let l2 = v.0[2];
        let l3 = v.0[3];
        let l4 = v.0[4];
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        s0 += l0 as u64;
        s1 += l1 as u64;
        s2 += l2 as u64;
        s3 += l3 as u64;
        s4 += l4 as u64;
        idx += 1;
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    let sums = [red_u64(s0), red_u64(s1), red_u64(s2), red_u64(s3), red_u64(s4)];
    let mut c1_limbs = [0u32; 5];
    let mut k = 0;
    while k < 5 {
        c1_limbs[k] = if running.0[k] >= sums[k] {
            running.0[k] - sums[k]
        } else {
            running.0[k] + P_U32 - sums[k]
        };
        k += 1;
    }
    let c1 = F(c1_limbs);
    let p_alpha = Prepared::new(alpha);
    let mut acc = coeffs[26];
    let mut j = 26usize;
    while j > 1 {
        j -= 1;
        acc = p_alpha.mul_add(acc, coeffs[j]);
    }
    acc = p_alpha.mul_add(acc, c1);
    acc = p_alpha.mul_add(acc, c0);
    Ok(acc)
}

pub struct CanonicalPublicSlices<'a> {
    pub pay_bytes: &'a [u8],
    pub live_tree_bytes: &'a [u8],
    pub afterstate_bytes: &'a [u8],
}

#[inline(never)]
pub fn read_state_f5_with_slices<H: Digest32>(
    public: &PairForestTerminalStatement24,
    slices: Option<CanonicalPublicSlices<'_>>,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    if sem_prefix.len() != SEMANTIC_PREFIX_BYTES {
        return Err(Error::Semantic);
    }
    let root = &sem_prefix[..32];
    let mut state = if let Some(s) = slices {
        let total_len: u32 = (8 + s.pay_bytes.len() + 1 + 8 + 8 + s.live_tree_bytes.len() + s.afterstate_bytes.len()) as u32;
        let mut hdr = [0u8; 96];
        let mut hlen = 0usize;
        hdr[hlen..hlen + r1_wire::DOMAIN.len()].copy_from_slice(r1_wire::DOMAIN);
        hlen += r1_wire::DOMAIN.len();
        hdr[hlen..hlen + DOMAIN_TAG.len()].copy_from_slice(DOMAIN_TAG);
        hlen += DOMAIN_TAG.len();
        hdr[hlen] = 0;
        hlen += 1;
        hdr[hlen..hlen + 4].copy_from_slice(&total_len.to_le_bytes());
        hlen += 4;
        hdr[hlen..hlen + 8].copy_from_slice(b"ASF24V01");
        hlen += 8;
        let mut meta = [0u8; 17];
        meta[0] = public.transition.output_lane;
        meta[1..9].copy_from_slice(&public.transition.checkpoint_sequence.to_le_bytes());
        meta[9..17].copy_from_slice(&public.transition.live_snapshot.sequence.to_le_bytes());
        hash.digest(&[
            &hdr[..hlen],
            s.pay_bytes,
            &meta,
            s.live_tree_bytes,
            s.afterstate_bytes,
            root,
        ])
    } else {
        let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
        hash.digest(&[
            r1_wire::DOMAIN,
            DOMAIN_TAG,
            &[0],
            &(public_bytes.len() as u32).to_le_bytes(),
            &public_bytes,
            root,
        ])
    };
    let mut wide = [F::ZERO; 17];
    let mut alpha = [F::ZERO; 10];
    let (at, state, running) = read_rows(sem_prefix, hash, state, &mut wide, &mut alpha)?;
    let tail = &sem_prefix[at..];
    let payload27 = parse_record_f5(27, tail)?;
    let values = decode_f_slice(payload27, 4 * COLS)?;
    let claims: &[[F; COLS]; 3] = values[..3 * COLS]
        .as_chunks::<COLS>()
        .0
        .try_into()
        .map_err(|_| Error::Semantic)?;
    let terminal = terminal_f5w24(public, claims, &alpha, &wide)
        .map_err(|_| Error::Semantic)?;
    let mask = values[3 * COLS + 29];
    if running != mask.add(wide[11].mul(terminal)) {
        return Err(Error::Semantic);
    }
    Ok((alpha, values, state))
}

pub struct PreparedF5W24 {
    pub roots: [[u8; 32]; 2],
    pub kappa: F,
    pub alpha: [G; 2],
    pub rho: F,
    pub queries: [u32; QUERIES],
    pub point_alpha: Box<[F; 10]>,
    pub z: [QuinticCirclePoint; 3],
    pub claim: G,
    pub state: [u8; 32],
}

/// Commuted G claim batching: pull kappa (in F) inside g[j] (in G).
///   claim = inactive + kappa * (h_0 + sum_{j=1}^{29} g[j] * h_j),
/// where h_j = sum_{k=0}^6 kappa^k * V_{k+1, j} is computed purely in F,
/// followed by two sequential 29-term F::DenseDot passes (lo then hi).
#[inline(never)]
fn batch_parts_and_horner_g_commuted(
    g: &[G; COLS],
    values: &[F],
    ood_bytes: &[u8],
    inactive: G,
    kappa: F,
) -> G {
    let p_kappa = Prepared::new(kappa);
    let mut h = [F::ZERO; COLS];
    let mut j = 0usize;
    while j < COLS {
        let mut v = field_f(ood_bytes, 2 * COLS + j);
        v = p_kappa.mul_add(v, field_f(ood_bytes, COLS + j));
        v = p_kappa.mul_add(v, field_f(ood_bytes, j));
        v = p_kappa.mul_add(v, values[3 * COLS + j]);
        v = p_kappa.mul_add(v, values[2 * COLS + j]);
        v = p_kappa.mul_add(v, values[COLS + j]);
        h[j] = p_kappa.mul_add(v, values[j]);
        j += 1;
    }
    let mut dot_lo = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_lo.push(g[j].lo, h[j]);
        j += 1;
    }
    let lo = dot_lo.finish().add(h[0]);
    let mut dot_hi = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_hi.push(g[j].hi, h[j]);
        j += 1;
    }
    let hi = dot_hi.finish();
    G::new(lo, hi).mul_f_add(kappa, inactive)
}

#[inline(never)]
pub fn read_state_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    read_state_f5_with_slices(public, None, sem_prefix, hash)
}

impl PreparedF5W24 {
    #[inline(never)]
    pub fn from_proof<H: Digest32>(
        public: &PairForestTerminalStatement24,
        proof: &[u8],
        hash: H,
        g: &mut [G; COLS],
    ) -> Result<Box<Self>, Error> {
        Self::from_proof_with_slices(public, None, proof, hash, g)
    }

    #[inline(never)]
    pub fn from_proof_with_slices<H: Digest32>(
        public: &PairForestTerminalStatement24,
        slices: Option<CanonicalPublicSlices<'_>>,
        proof: &[u8],
        hash: H,
        g: &mut [G; COLS],
    ) -> Result<Box<Self>, Error> {
        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];
        let (point, values, state) = read_state_f5_with_slices(public, slices, sem_prefix, hash)?;
        let r27_len = 5 + 4 * COLS * F_BYTES;
        let r27 = &sem_prefix[SEMANTIC_PREFIX_BYTES - r27_len..];
        let (z, state) = match sample_ood_f_simul(state, r27, hash) { Some(v) => v, None => return Err(Error::Semantic) };

        // c1_root at sem_prefix[0..32]; rows 0..=3 (20 B) + row 4 header (5 B) -> c2_root at [57..89].
        let roots = [
            sem_prefix[..32].try_into().unwrap(),
            sem_prefix[57..89].try_into().unwrap(),
        ];

        let ood_bytes = &proof[OFF_OOD..OFF_INACTIVE];
        let inactive = match G::from_le_bytes(&proof[OFF_INACTIVE..OFF_ROUND0]) { Some(v) => v, None => return Err(Error::Parse) };
        let round0 = &proof[OFF_ROUND0..OFF_FOLDED_ROOT];
        let folded_and_r1 = &proof[OFF_FOLDED_ROOT..OFF_FINAL];
        let final_message = &proof[OFF_FINAL..OFF_OPENINGS];

        let mut t = TranscriptF5::new(hash, state, Variant::S2);
        *g = t.sample_affine_g(30, ood_bytes);
        let kappa = t.scalar_f(31, &proof[OFF_INACTIVE..OFF_ROUND0], false);
        let alpha0 = t.scalar_g(32, round0, false);
        let alpha1 = t.scalar_g(33, folded_and_r1, false);
        let queries = t.queries(34, final_message)?;
        let rho = t.scalar_f(35, &[], false);

        let claim = batch_parts_and_horner_g_commuted(g, &values, ood_bytes, inactive, kappa);
        Ok(Box::new(Self {
            roots,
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
    mut state: [u8; 32], running: F) -> Result<(usize, [u8; 32], F, F), Error> {
    let size = if row < 17 {
        match row_shape_f5(row) { Some(v) => v.1, None => return Err(Error::Semantic) }
    } else { 27 * F_BYTES };
    let end = at + 5 + size;
    let record = match sem_prefix.get(at..end) { Some(v) => v, None => return Err(Error::Semantic) };
    let payload = parse_record_f5(row, record)?;
    let mut hdr = [0u8; 39];
    let mut sbuf = [0u8; 33];
    let mut block = [0u8; 32];
    hdr[..32].copy_from_slice(&state);
    hdr[32] = 0;
    hdr[33] = 0xa0 + row;
    let absorbed_out: &mut [u8; 32] = (&mut sbuf[..32]).try_into().unwrap();
    if size == 0 {
        hdr[34..39].copy_from_slice(record);
        hash.digest_into(&[&hdr], absorbed_out);
    } else {
        hash.digest_into(&[&hdr[..34], record], absorbed_out);
    }
    sbuf[32] = 1;
    hash.digest_into(&[&sbuf], &mut block);
    let sample = ordinary_sample_f(&block);
    sbuf[32] = 2;
    hash.digest_into(&[&sbuf], &mut state);
    let sum = if row < 16 { running } else if row == 16 {
        match F::from_le_bytes(payload) { Some(v) => v, None => return Err(Error::Semantic) }
    } else { wide_round_f5(payload, running, sample)? };
    Ok((end, state, sample, sum))
}

#[inline(always)]
fn read_rows<H: Digest32>(sem_prefix: &[u8], hash: H, mut state: [u8; 32],
    wide: &mut [F; 17], alpha: &mut [F; 10]) -> Result<(usize, [u8; 32], F), Error> {
    let mut running = F::ZERO;
    let mut at = 32usize;
    let mut failure = None;
    for row in 0..27u8 {
        match read_row(row, sem_prefix, at, hash, state, running) {
            Ok((end, next, sample, sum)) => {
                at = end;
                state = next;
                running = sum;
                match row {
                    0..=3 => wide[13 + row as usize] = sample,
                    4 => wide[12] = sample,
                    5..=16 => wide[(row - 5) as usize] = sample,
                    _ => alpha[(row - 17) as usize] = sample,
                }
            }
            Err(e) => { failure = Some(e); break; }
        }
    }
    if let Some(e) = failure { return Err(e); }
    Ok((at, state, running))
}
