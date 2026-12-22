//! Native quintic F prover for width-16 (28-column: 26 base M31 + H + D) one-tx proofs.
//!
//! Features:
//! - Single-column F masking D (280 selected F entries + 744 spare F entries, inactive-balanced)
//! - Single-copy F helper H (214 active rows + 810 F-random inactive padding rows, inactive-balanced)
//! - Single-pass F payment constraint combination (theta in F)
//! - Full F sumcheck round challenges alpha[0..10]
//! - Counter-redraw OOD circle points z0, z1 in C(F) \ C(M31) (no fallback point)
//! - Active F-linear rank guard before publishing (retries on rejection)
//! - Chunked 2^24-fibre commitment builder (C1: 496 B/leaf, C2: 80 B/leaf, folded: 80 B/leaf)

use alloc::{boxed::Box, vec, vec::Vec};
#[derive(Clone, Copy)]
struct Host;
impl Digest32 for Host {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] { aspis_prover::host_hashv(parts) }
}
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{ordinary_sample_f, Quintic as F, QuinticCirclePoint};
use aspis_core::field::M31;
use aspis_core::r0::domain::{self, FibreIndex, Point};
use aspis_core::r0::encoder::eval_message;
use aspis_core::r0::fold::phi_inverse;
use aspis_core::r0::heap::filled;
use aspis_core::r0::{merkle, CodeField, FIBRE_COUNT};
use aspis_core::state_only_hiding::StateOnlyHidingContext;
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::Digest32;
use aspis_prover::state_only_entropy::StateOnlyAttemptSecrets;
use aspis_prover::state_only_hiding::InMemoryStateOnlyMaskNonceStore;
use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};
use aspis_statement::pool_v1::f5w24_copy::{
    build_copy_helper_f5w24, Variant24, ACTIVE_ROW_MASKS_24,
};
use aspis_statement::pool_v1::f5w24_terminal::terminal_f5w24;
use aspis_statement::pool_v1::f5w24_trace::{apply_hiding_noise_24, Trace24};
use aspis_statement::pool_v1::f5w24_types::{PairForestTerminalStatement24, PaymentPublic24};
use crate::f5w24_format::{
    encode_record_f5, C1_LEAF_BYTES, C1_POINT_BYTES, C2_LEAF_BYTES, C2_POINT_BYTES, COLS, DOMAIN_TAG, F_BYTES,
    FOLDED_LEAF_BYTES, MAGIC, OFF_CERTIFICATE, QUERIES, SLOT_NODES,
};
use crate::f5w24_one_tx::build_certificate_and_hints_f5;
use crate::f5w24_rank::{fold_f_to_g_dual, fold_g, hiding_rank_f5, ranks_joint_g, selected, trace_guard_w24};
use crate::f5w24_verify::{sample_ood_f_simul, TranscriptF5};
use crate::f5w24_weights::PointWeightsF5W24;
use crate::r1_wire;
use crate::transport::Variant;
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

const BLOCK: usize = 1 << 18u32;

const SUBTREE_BITS: usize = 8;
const SUBTREE_LEAVES: usize = 1 << (SUBTREE_BITS as u32); // 256 leaves per subtree
const TOP_LEAVES: usize = FIBRE_COUNT >> (SUBTREE_BITS as u32);
const KEEP_LEVEL: usize = 8;
const SHIFT_PER_LEVEL: usize = 1;
const TOTAL_TREE_LEVELS: usize = 21;
const TOP_TREE_LEVELS: usize = 13;
const TREE_ARITY_LOCAL: usize = 2;

#[inline]
fn reduce_subtree_root<H: Digest32>(hash: H, buf: &mut [[u8; 32]], fast_sha: bool) -> [u8; 32] {
    debug_assert_eq!(buf.len(), SUBTREE_LEAVES);
    if fast_sha {
        return crate::speed_kernels::reduce_subtree_root_fast(buf, TREE_ARITY_LOCAL, KEEP_LEVEL);
    }
    let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
    let mut len = SUBTREE_LEAVES;
    for _ in 0..KEEP_LEVEL {
        let next_len = len / TREE_ARITY_LOCAL;
        for p in 0..next_len {
            let base = p * TREE_ARITY_LOCAL;
            let g = &buf[base..base + TREE_ARITY_LOCAL];
            buf[p] = hash.digest(&[&prefix, &g[0], &g[1]]);
        }
        len = next_len;
    }
    debug_assert_eq!(len, 1);
    buf[0]
}

struct LocalSubtree {
    subtree_id: u32,
    levels: Vec<Vec<[u8; 32]>>,
    root: [u8; 32],
}

impl LocalSubtree {
    fn new<H: Digest32>(hash: H, subtree_id: u32, leaves: Vec<[u8; 32]>, fast_sha: bool) -> Self {
        debug_assert_eq!(leaves.len(), SUBTREE_LEAVES);
        let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
        let mut levels = Vec::with_capacity(KEEP_LEVEL);
        levels.push(leaves);
        for d in 0..(KEEP_LEVEL - 1) {
            let prev = &levels[d];
            let next_len = prev.len() / TREE_ARITY_LOCAL;
            let next = if fast_sha {
                let mut tmp = prev.clone();
                crate::speed_kernels::reduce_binary_level_inplace(&mut tmp, next_len);
                tmp.truncate(next_len);
                tmp
            } else {
                let mut v = Vec::with_capacity(next_len);
                for g in prev.chunks_exact(TREE_ARITY_LOCAL) {
                    v.push(hash.digest(&[&prefix, &g[0], &g[1]]));
                }
                v
            };
            levels.push(next);
        }
        let top = &levels[KEEP_LEVEL - 1];
        debug_assert_eq!(top.len(), TREE_ARITY_LOCAL);
        let root = if fast_sha {
            let mut tmp = top.clone();
            crate::speed_kernels::reduce_binary_level_inplace(&mut tmp, 1);
            tmp[0]
        } else {
            let g = &top[..TREE_ARITY_LOCAL];
            hash.digest(&[&prefix, &g[0], &g[1]])
        };
        Self {
            subtree_id,
            levels,
            root,
        }
    }
}

struct PrunedArityTree {
    levels: Vec<Vec<[u8; 32]>>,
}

impl PrunedArityTree {
    fn from_top_leaves<H: Digest32>(hash: H, top_leaves: Vec<[u8; 32]>, fast_sha: bool) -> Option<Self> {
        if top_leaves.len() != TOP_LEAVES {
            return None;
        }
        let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
        let mut levels = Vec::with_capacity(TOP_TREE_LEVELS + 1);
        levels.push(top_leaves);
        for d in 0..TOP_TREE_LEVELS {
            let prev = &levels[d];
            let next_len = prev.len() / TREE_ARITY_LOCAL;
            let next = if fast_sha {
                let mut tmp = prev.clone();
                crate::speed_kernels::reduce_binary_level_inplace(&mut tmp, next_len);
                tmp.truncate(next_len);
                tmp
            } else {
                let mut v = Vec::with_capacity(next_len);
                for g in prev.chunks_exact(TREE_ARITY_LOCAL) {
                    v.push(hash.digest(&[&prefix, &g[0], &g[1]]));
                }
                v
            };
            levels.push(next);
        }
        Some(Self { levels })
    }

    fn root(&self) -> [u8; 32] {
        self.levels[TOP_TREE_LEVELS][0]
    }

    fn multiproof_recomputed<H, FLeaves>(
        &self,
        hash: H,
        indices: &[u32],
        fast_sha: bool,
        build_subtree_leaves: FLeaves,
    ) -> Option<Vec<u8>>
    where
        H: Digest32 + Sync,
        FLeaves: Fn(u32) -> Result<Vec<[u8; 32]>, Error> + Sync,
    {
        if indices.is_empty() { return None; }
        let mut sub_ids = Vec::new();
        let mut valid = true;
        for i in 0..indices.len() {
            if i > 0 && indices[i-1] >= indices[i] { valid = false; break; }
            sub_ids.push(indices[i] >> (SUBTREE_BITS as u32));
        }
        if !valid || indices[indices.len()-1] as usize >= FIBRE_COUNT { return None; }
        sub_ids.dedup();
        let count = sub_ids.len();
        let mut locals = Vec::with_capacity(count);
        for idx in 0..count {
            let sid = sub_ids[idx];
            if let Ok(leaves) = build_subtree_leaves(sid) {
                let local = LocalSubtree::new(hash, sid, leaves, fast_sha);
                if local.root == self.levels[0][sid as usize] { locals.push(local); }
            }
        }
        if locals.len() != count { return None; }
        let mut out = Vec::new();
        let mut row = indices.to_vec();
        let mut found = true;
        for depth in 0..TOTAL_TREE_LEVELS {
            let mut next = Vec::new();
            let mut i = 0;
            while found && i < row.len() {
                let parent = row[i] >> (SHIFT_PER_LEVEL as u32);
                let base = parent << (SHIFT_PER_LEVEL as u32);
                for slot in 0..(TREE_ARITY_LOCAL as u32) {
                    let child = base | slot;
                    if i < row.len() && row[i] == child {
                        i += 1;
                    } else if depth < KEEP_LEVEL {
                        let shift = SHIFT_PER_LEVEL * (KEEP_LEVEL - depth);
                        let sid = child >> (shift as u32);
                        let local_idx = (child & ((1u32 << (shift as u32)) - 1)) as usize;
                        let mut pos = 0;
                        while pos < count && locals[pos].subtree_id != sid { pos += 1; }
                        if pos == count { found = false; break; }
                        out.extend_from_slice(&locals[pos].levels[depth][local_idx]);
                    } else {
                        out.extend_from_slice(&self.levels[depth - KEEP_LEVEL][child as usize]);
                    }
                }
                next.push(parent);
            }
            row = next;
        }
        if found { Some(out) } else { None }
    }
}

const MAX_ATTEMPTS: u8 = 8;

const STREAM_BLOCK: usize = 1024; // 4 subtrees of 256 leaves; 512 KiB C1 buffer fits in L2 cache

/// Shared read-only low circle points (`len` entries, 8 KiB for 1024, 2 KiB for 256).
struct SharedLoPoints {
    len: usize,
    lo_pts: Vec<aspis_core::field::CM31>,
}

impl SharedLoPoints {
    fn new(len: usize) -> Result<Self, Error> {
        debug_assert!(len.is_power_of_two() && len >= 256);
        let g = aspis_core::field::CM31::new(M31(2), M31(1268011823));
        let mut lo_pts = Vec::with_capacity(len);
        for lo in 0..len {
            let r = (lo as u32).reverse_bits() as u64 >> 11u32;
            lo_pts.push(g.pow(128 + 512 * r));
        }
        Ok(Self { len, lo_pts })
    }
}

/// Per-worker factored block domain using half-twiddle tables (`lvl[2*j+1] == -lvl[2*j]`).
struct BlockDomainF5 {
    len: usize,
    xy: Vec<Point<M31>>,
    lvl_even: [Vec<u32>; 8],
    lvl_tmp: Vec<M31>,
}

impl BlockDomainF5 {
    fn new(len: usize) -> Result<Self, Error> {
        debug_assert!(len.is_power_of_two() && len >= 256);
        let xy = filled(len, Point { x: M31::ZERO, y: M31::ZERO }).map_err(|_| Error::Allocation)?;
        let lvl_even = [
            filled(len >> 1u32, 0u32).map_err(|_| Error::Allocation)?,
            filled(len >> 2u32, 0u32).map_err(|_| Error::Allocation)?,
            filled(len >> 3u32, 0u32).map_err(|_| Error::Allocation)?,
            filled(len >> 4u32, 0u32).map_err(|_| Error::Allocation)?,
            filled(len >> 5u32, 0u32).map_err(|_| Error::Allocation)?,
            filled(len >> 6u32, 0u32).map_err(|_| Error::Allocation)?,
            filled(len >> 7u32, 0u32).map_err(|_| Error::Allocation)?,
            filled(len >> 8u32, 0u32).map_err(|_| Error::Allocation)?,
        ];
        let lvl_tmp = filled(len, M31::ZERO).map_err(|_| Error::Allocation)?;
        Ok(Self {
            len,
            xy,
            lvl_even,
            lvl_tmp,
        })
    }

    fn fill_block(&mut self, shared: &SharedLoPoints, start: usize) {
        debug_assert_eq!(self.len, shared.len);
        debug_assert_eq!(start & (self.len - 1), 0);
        let g = aspis_core::field::CM31::new(M31(2), M31(1268011823));
        let r_start = (start as u32).reverse_bits() as u64 >> 11u32;
        let hi_pt = g.pow(512 * r_start);
        for lo in 0..self.len {
            let pt = shared.lo_pts[lo].mul(hi_pt);
            self.xy[lo] = Point { x: pt.a, y: pt.b };
            let v0 = pt.a.mul(pt.a).double().sub(M31::ONE);
            self.lvl_tmp[lo] = v0;
            if (lo & 1) == 0 {
                self.lvl_even[0][lo >> 1u32] = v0.0;
            } else {
                debug_assert_eq!(v0, M31::ZERO.sub(self.lvl_tmp[lo - 1]));
            }
        }
        let mut cur_len = self.len;
        for d in 0..7usize {
            let next_len = cur_len >> 1u32;
            let dst_even = &mut self.lvl_even[d + 1];
            for j in 0..next_len {
                let v = self.lvl_tmp[2 * j];
                let nv = v.mul(v).double().sub(M31::ONE);
                self.lvl_tmp[j] = nv;
                if (j & 1) == 0 {
                    dst_even[j >> 1u32] = nv.0;
                } else {
                    debug_assert_eq!(nv, M31::ZERO.sub(self.lvl_tmp[j - 1]));
                }
            }
            cur_len = next_len;
        }
    }

    fn eval_256_m31x4(
        &self,
        coeffs: &[crate::speed_kernels::M31x4; 256],
        buf_a: &mut [crate::speed_kernels::M31x4],
        buf_b: &mut [crate::speed_kernels::M31x4],
    ) {
        let n = self.len;
        let m = n >> 8u32;
        {
            let tw7 = &self.lvl_even[7];
            for g in 0..128usize {
                let aj = coeffs[((2 * g) as u8).reverse_bits() as usize];
                let bj = coeffs[((2 * g + 1) as u8).reverse_bits() as usize];
                let out = &mut buf_b[g * (2 * m)..(g + 1) * (2 * m)];
                for j in 0..m {
                    let t = bj.mul_scalar(tw7[j]);
                    out[2 * j] = aj.add(t);
                    out[2 * j + 1] = aj.sub(t);
                }
            }
        }
        fn stage(n: usize, depth: usize, tw: &[u32],
                 src: &[crate::speed_kernels::M31x4], dst: &mut [crate::speed_kernels::M31x4]) {
            let num_groups = 1usize << (depth as u32);
            let chunk_len = n >> (depth as u32);
            let half_len = chunk_len >> 1u32;
            for g in 0..num_groups {
                let a = &src[(2 * g) * half_len..(2 * g + 1) * half_len];
                let b = &src[(2 * g + 1) * half_len..(2 * g + 2) * half_len];
                let out = &mut dst[g * chunk_len..(g + 1) * chunk_len];
                for j in 0..half_len {
                    let aj = a[j];
                    let t = b[j].mul_scalar(tw[j]);
                    out[2 * j] = aj.add(t);
                    out[2 * j + 1] = aj.sub(t);
                }
            }
        }
        stage(n, 6, &self.lvl_even[6], buf_b, buf_a);
        stage(n, 5, &self.lvl_even[5], buf_a, buf_b);
        stage(n, 4, &self.lvl_even[4], buf_b, buf_a);
        stage(n, 3, &self.lvl_even[3], buf_a, buf_b);
        stage(n, 2, &self.lvl_even[2], buf_b, buf_a);
        stage(n, 1, &self.lvl_even[1], buf_a, buf_b);
        stage(n, 0, &self.lvl_even[0], buf_b, buf_a);

    }
}

fn eval_q1_at_g(q1: &[G], u_idx: usize) -> G {
    let x0 = crate::fast_domain::line_node(FibreIndex::new(u_idx).unwrap());
    let mut basis = [M31::ONE; 256];
    let mut x = x0;
    for bit in 0..8 {
        let n = 1usize << (bit as u32);
        for j in 0..n {
            basis[n + j] = basis[j].mul(x);
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    let mut acc = G::ZERO;
    for j in 0..256 {
        acc = acc.add(q1[j].mul_m31(basis[j]));
    }
    acc
}

fn derive_salt_seed<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    tag: u8,
) -> [u8; 32] {
    hash.digest(&[b"UNPROVED:V2:F5W24:LEAF-SALTS", nonce, ctx_bytes, &[tag]])
}

#[inline(always)]
fn salt_at<H: Digest32>(hash: H, seed: &[u8; 32], u: usize) -> [u8; 32] {
    hash.digest(&[seed, &(u as u32).to_le_bytes()])
}

fn inactive_sum_f(values: &[F; 1024], masks: &[u16; 64]) -> F {
    let mut sum = F::ZERO;
    for row in 0..1024 {
        if masks[row >> 4u32] & (1u16 << ((row & 15) as u32)) == 0 {
            sum = sum.add(values[row]);
        }
    }
    sum
}

/// Exact threshold `U - (U mod p^5)` where `U = 2^256` and `p = 2^31 - 1`,
/// stored as little-endian 64-bit limbs `[w0, w1, w2, w3]`.
/// Because `U - R = floor(U / p^5) * p^5` is an exact multiple of `|F| = p^5`,
/// accepting a uniform 256-bit little-endian block iff `x < U - R` and reducing
/// modulo `p^5` produces an exact uniform element of `F` with zero modular bias.
pub const UNIFORM_F_LIMIT_LE_U64: [u64; 4] = [
    0x0000_4fff_ffff_dd00,
    0x0000_1bff_ffff_ba00,
    0xffff_ffff_ffff_fba0,
    0xffff_ffff_ffff_ffff,
];

/// Return `Some(ordinary_sample_f(block))` iff the little-endian 256-bit
/// integer encoded by `block` is strictly less than `U - (U mod p^5)`.
#[inline(always)]
pub fn try_sample_f_uniform(block: &[u8; 32]) -> Option<F> {
    let x3 = u64::from_le_bytes(block[24..32].try_into().unwrap());
    let x2 = u64::from_le_bytes(block[16..24].try_into().unwrap());
    let x1 = u64::from_le_bytes(block[8..16].try_into().unwrap());
    let x0 = u64::from_le_bytes(block[0..8].try_into().unwrap());
    if [x3, x2, x1, x0]
        < [
            UNIFORM_F_LIMIT_LE_U64[3],
            UNIFORM_F_LIMIT_LE_U64[2],
            UNIFORM_F_LIMIT_LE_U64[1],
            UNIFORM_F_LIMIT_LE_U64[0],
        ]
    {
        Some(ordinary_sample_f(block))
    } else {
        None
    }
}

/// Sample one uniform private `F` mask entry for `(col_seed, row)` using the
/// two-try rejection sampler specified in `ZK128.md`:
/// - Try 0 hashes the 36-byte input `col_seed || LE32(row)`.
/// - On rejection (`>= U - R`), try 1 hashes the 37-byte input
///   `col_seed || LE32(row) || 0x01`.
/// - On two rejections, returns `Err(Error::Semantic)`.
#[inline]
pub fn sample_f_uniform_row<H: Digest32>(
    hash: H,
    col_seed: &[u8; 32],
    row: u32,
) -> Result<F, Error> {
    let row_le = row.to_le_bytes();
    let block0 = hash.digest(&[col_seed, &row_le]);
    if let Some(v) = try_sample_f_uniform(&block0) {
        return Ok(v);
    }
    let block1 = hash.digest(&[col_seed, &row_le, &[1u8]]);
    match try_sample_f_uniform(&block1) { Some(x) => Ok(x), None => Err(Error::Semantic) }
}

fn derive_f5_column<H: Digest32>(
    hash: H,
    domain_sep: &[u8],
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
) -> Result<[F; 1024], Error> {
    let seed = hash.digest(&[domain_sep, nonce, ctx_bytes]);
    let mut out = [F::ZERO; 1024];
    let mut row = 0;
    while row < 1024 {
        match sample_f_uniform_row(hash, &seed, row as u32) {
            Ok(x) => out[row] = x,
            Err(_) => break,
        }
        row += 1;
    }
    if row != 1024 { return Err(Error::Semantic); }
    Ok(out)
}

fn derive_balanced_d<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> Result<[F; 1024], Error> {
    let mut d = derive_f5_column(hash, b"UNPROVED:V2:F5W24:MASK-D", nonce, ctx_bytes)?;
    // Find an inactive row whose S2 coefficient index is NOT in the 280 selected mask indices.
    let mut fix_row = None;
    for j in 0..1024 {
        if !selected(j) {
            let r = Variant::S2.row(j);
            if masks[r >> 4u32] & (1u16 << ((r & 15) as u32)) == 0 {
                fix_row = Some(r);
                break;
            }
        }
    }
    let fix = fix_row.expect("inactive spare row for D");
    let sum = inactive_sum_f(&d, masks);
    d[fix] = d[fix].sub(sum);
    debug_assert_eq!(inactive_sum_f(&d, masks), F::ZERO);
    Ok(d)
}

fn derive_balanced_h_padding<H: Digest32>(
    hash: H,
    domain_sep: &[u8],
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> Result<[F; 1024], Error> {
    let mut pad = derive_f5_column(hash, domain_sep, nonce, ctx_bytes)?;
    let mut last_inactive = 0usize;
    for row in 0..1024 {
        if masks[row >> 4u32] & (1u16 << ((row & 15) as u32)) != 0 {
            pad[row] = F::ZERO;
        } else {
            last_inactive = row;
        }
    }
    let sum = inactive_sum_f(&pad, masks);
    pad[last_inactive] = pad[last_inactive].sub(sum);
    debug_assert_eq!(inactive_sum_f(&pad, masks), F::ZERO);
    Ok(pad)
}

fn cube_sum_f(coeffs: &[F; 1024]) -> F {
    let mut sum = F::ZERO;
    for i in 0..10 {
        let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
        let mut s = F::ZERO;
        for j in 0..28 {
            let k = start + j + 2 * (j / 14);
            s = s.add(coeffs[k]);
        }
        s = s.add(coeffs[start]);
        sum = sum.add(s);
    }
    sum.mul_m31(M31(512))
}

/// Interpolate a degree-27 polynomial over F from its values at 0, 1, ..., 27.
fn interpolate_28_f(values: &[F; 28]) -> [F; 28] {
    let mut poly = [F::ZERO; 28];
    for i in 0..28 {
        let mut basis = [F::ZERO; 28];
        basis[0] = F::ONE;
        let mut denom = M31::ONE;
        let mut deg = 0usize;
        for j in 0..28 {
            if i == j {
                continue;
            }
            let diff = if i > j {
                M31((i - j) as u32)
            } else {
                M31(aspis_core::field::P - (j - i) as u32)
            };
            denom = denom.mul(diff);
            let neg_j = if j == 0 {
                M31::ZERO
            } else {
                M31(aspis_core::field::P - j as u32)
            };
            for r in 0..deg+1 {
                let d = deg-r;
                let c = basis[d];
                basis[d + 1] = basis[d + 1].add(c);
                basis[d] = c.mul_m31(neg_j);
            }
            deg += 1;
        }
        let inv = denom.try_inv().unwrap();
        let weight = values[i].mul_m31(inv);
        for d in 0..28 {
            poly[d] = poly[d].add(basis[d].mul(weight));
        }
    }
    poly
}

fn eval_poly_28_f(poly: &[F; 28], x: F) -> F {
    let mut acc = poly[27];
    for r in 0..27 {
        let j = 26-r;
        acc = acc.mul_add(x, poly[j]);
    }
    acc
}

fn boundary_sum_28_f(poly: &[F; 28]) -> F {
    let mut sum = poly[0];
    for c in poly {
        sum = sum.add(*c);
    }
    sum
}

struct ColumnsRef {
    base: Box<[[M31; 1024]; 27]>,
    h1: Box<[F; 1024]>,
    h2: Box<[F; 1024]>,
    d: Box<[F; 1024]>,
}

impl ColumnsRef {
    #[inline(always)]
    fn get(&self, lane: usize, row: usize) -> F {
        if lane < 27 {
            F::from_m31(self.base[lane][row])
        } else if lane == 27 {
            self.h1[row]
        } else if lane == 28 {
            self.h2[row]
        } else {
            self.d[row]
        }
    }
}

struct FoldedF5 {
    plain: Vec<F>,
    /// None during rounds 0..=5 where absorbed == plain; allocated only at round 6 (size 16 -> 4.8 KiB).
    absorbed: Option<Vec<F>>,
    size: usize,
}

impl FoldedF5 {
    fn new(columns: &ColumnsRef) -> Self {
        let mut plain = Vec::with_capacity(COLS * 1024);
        for lane in 0..COLS {
            for r in 0..1024 {
                plain.push(columns.get(lane, r));
            }
        }
        Self {
            plain,
            absorbed: None,
            size: 1024,
        }
    }

    fn fold(&mut self, round: u32, r: F) {
        let half = self.size / 2;
        fn fold_one(table: &[F], size: usize, ch: F) -> Vec<F> {
            let half = size / 2;
            let mut out = Vec::with_capacity(COLS * half);
            for lane in 0..COLS {
                let base = lane * size;
                for i in 0..half {
                    let lo = table[base + i];
                    let hi = table[base + half + i];
                    out.push(lo.add(ch.mul(hi.sub(lo))));
                }
            }
            out
        };
        let new_plain = fold_one(&self.plain, self.size, r);
        let new_absorbed = if round < 6 {
            None
        } else {
            let abs_r = if round == 6 || round == 7 {
                F::ONE.sub(r)
            } else {
                r
            };
            Some(match &self.absorbed {
                Some(src) => fold_one(src, self.size, abs_r),
                None => fold_one(&self.plain, self.size, abs_r),
            })
        };
        self.plain = new_plain;
        self.absorbed = new_absorbed;
        self.size = half;
    }
}

fn line_values_into_f5(table: &[F], size: usize, sample: u32, flip: bool, out: &mut Vec<F>) {
    let half = size / 2;
    out.clear();
    let s = M31(sample);
    for lane in 0..COLS {
        let base = lane * size;
        for i in 0..half {
            let lo = table[base + i];
            let hi = table[base + half + i];
            let step = hi.sub(lo).mul_m31(s);
            out.push(if flip { hi.sub(step) } else { lo.add(step) });
        }
    }
}

fn gather_lane_claims_f5(table: &[F], half: usize, index: usize) -> [F; COLS] {
    core::array::from_fn(|lane| table[lane * half + index])
}

fn carried_claims_f5(columns: &ColumnsRef, q: &[F; 10]) -> [F; COLS] {
    let mut trailing = 0usize;
    while trailing < 10 && (q[9 - trailing] == F::ZERO || q[9 - trailing] == F::ONE) {
        trailing += 1;
    }
    let prefix_len = 10 - trailing;
    let mut suffix = 0usize;
    for c in prefix_len..10 {
        suffix = (suffix << 1u32) | usize::from(q[c] == F::ONE);
    }
    let mut weights = Vec::with_capacity(1usize << (prefix_len as u32));
    weights.push(F::ONE);
    for c in 0..prefix_len {
        let mut next = Vec::with_capacity(2 * weights.len());
        for j in 0..weights.len() {
            let w = weights[j];
            let hi = w.mul(q[c]);
            next.push(w.sub(hi));
            next.push(hi);
        }
        weights = next;
    }
    let mut out = [F::ZERO; COLS];
    for lane in 0..COLS {
        let mut sum = F::ZERO;
        for p in 0..weights.len() {
            let row = (p << (trailing as u32)) | suffix;
            let v = if lane < 27 { weights[p].mul_m31(columns.base[lane][row]) }
                    else { weights[p].mul(columns.get(lane, row)) };
            sum = sum.add(v);
        }
        out[lane] = sum;
    }
    out
}

fn point_claims_f5(columns: &ColumnsRef, alpha: &[F; 10]) -> [[F; COLS]; 3] {
    let pts = [*alpha, successor_point_f(alpha), xor12_point_f(alpha)];
    [carried_claims_f5(columns, &pts[0]), carried_claims_f5(columns, &pts[1]), carried_claims_f5(columns, &pts[2])]
}

fn mask_at(d_coeffs: &[F; 1024], x: &[F; 10]) -> F {
        let mut sum = F::ZERO;
        for i in 0..10 {
            let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
            let mut val = F::ZERO;
            for t in 0..28 {
                let j = 27-t;
                let k = start + j + 2 * (j / 14);
                val = val.mul_add(x[i], d_coeffs[k]);
            }
            sum = sum.add(val);
        }
        sum
}

fn prove_sumcheck_f5<H: Digest32>(
    hash: H,
    state: &mut [u8; 32],
    bytes: &mut Vec<u8>,
    initial_claim: F,
    columns: &ColumnsRef,
    public: &PairForestTerminalStatement24,
    wide: &[F; 17],
    d_coeffs: &[F; 1024],
) -> Result<([F; 10], F), Error> {
    let mut tables = FoldedF5::new(columns);
    let mut line_plain = Vec::with_capacity(COLS * 512);
    let mut line_absorbed = Vec::with_capacity(COLS * 8);
    let mut point = [F::ZERO; 10];
    let mut running = initial_claim;
    let mut failure = None;
    for round in 0..10u32 {
        let remaining = 9 - round;
        let half = 1usize << remaining;
        let mut flips = 0usize;
        if round < 6 {
            flips |= 8;
        }
        if round < 7 {
            flips |= 4;
        }
        let flip_here = match round { 6 | 7 => true, _ => false };
        let distinct_absorbed = flip_here || tables.absorbed.is_some();
        let mut values = [F::ZERO; 28];
        for sample in 0..28u32 {
            point[round as usize] = F::from_m31(M31(sample));
            line_values_into_f5(&tables.plain, tables.size, sample, false, &mut line_plain);
            if distinct_absorbed {
                match &tables.absorbed {
                    Some(src) => line_values_into_f5(src, tables.size, sample, flip_here, &mut line_absorbed),
                    None => line_values_into_f5(&tables.plain, tables.size, sample, flip_here, &mut line_absorbed),
                }
            }
            let mut sum = F::ZERO;
            for assignment in 0..half {
                for bit in 0..remaining {
                    let coord = (round + 1 + bit) as usize;
                    let set = ((assignment >> (remaining - 1 - bit)) & 1) == 1;
                    point[coord] = if set { F::ONE } else { F::ZERO };
                }
                let next = if assignment + 1 < half {
                    gather_lane_claims_f5(&line_plain, half, assignment + 1)
                } else {
                    carried_claims_f5(columns, &successor_point_f(&point))
                };
                let claims = [
                    gather_lane_claims_f5(&line_plain, half, assignment),
                    next,
                    if distinct_absorbed { gather_lane_claims_f5(&line_absorbed, half, assignment ^ flips) }
                    else { gather_lane_claims_f5(&line_plain, half, assignment ^ flips) },
                ];
                match terminal_f5w24(public, &claims, &point, wide) {
                    Ok(term) => sum = sum.add(mask_at(d_coeffs, &point).add(wide[11].mul(term))),
                    Err(_) => { failure = Some(Error::Semantic); break; }
                }
            }
            if failure.is_some() { break; }
            values[sample as usize] = sum;
        }
        if failure.is_some() { break; }
        let poly = interpolate_28_f(&values);
        if boundary_sum_28_f(&poly) != running {
            failure = Some(Error::Semantic); break;
        }
        let mut payload = Vec::with_capacity(27 * F_BYTES);
        payload.extend_from_slice(&poly[0].to_le_bytes());
        for k in 2..28 {
            let c = poly[k];
            payload.extend_from_slice(&c.to_le_bytes());
        }
        let row = 17 + round as u8;
        let framed = match encode_record_f5(row, &payload) {
            Ok(f) => f, Err(e) => { failure = Some(e); break; }
        };
        let absorbed = hash.digest(&[state, &[0, 0xa0 + row], &framed]);
        let block = hash.digest(&[&absorbed, &[1]]);
        let x = ordinary_sample_f(&block);
        *state = hash.digest(&[&absorbed, &[2]]);
        bytes.extend_from_slice(&framed);
        point[round as usize] = x;
        running = eval_poly_28_f(&poly, x);
        if round < 9 {
            tables.fold(round, x);
        }
    }
    if let Some(e) = failure { return Err(e); }
    Ok((point, running))
}

fn round_poly_gf(q: &[G], w: &[F]) -> [G; 7] {
    assert_eq!(q.len(), w.len());
    let mut c = [G::ZERO; 7];
    for d in 0..q.len() / 4 {
        for s in 0..4 {
            for t in 0..4 {
                c[s + PERM[t]] = c[s + PERM[t]].add(q[4 * d + s].mul_f(w[4 * d + t]));
            }
        }
    }
    for x in &mut c {
        *x = x.mul_m31(QUARTER);
    }
    c
}

fn round_poly_gg(q: &[G], w: &[G]) -> [G; 7] {
    assert_eq!(q.len(), w.len());
    let mut c = [G::ZERO; 7];
    for d in 0..q.len() / 4 {
        for s in 0..4 {
            for t in 0..4 {
                c[s + PERM[t]] = c[s + PERM[t]].add(q[4 * d + s].mul(w[4 * d + t]));
            }
        }
    }
    for x in &mut c {
        *x = x.mul_m31(QUARTER);
    }
    c
}

fn encode_g_slice(vals: &[G]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * 40);
    for v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn encode_f_slice(vals: &[F]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * F_BYTES);
    for v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn distinct_sorted(queries: &[u32; QUERIES], folded: bool) -> Vec<u32> {
    let mut out = Vec::with_capacity(QUERIES);
    for i in 0..QUERIES { out.push(if folded { queries[i] / 4 } else { queries[i] }); }
    out.sort_unstable();
    out.dedup();
    out
}

#[inline]
fn pack_c1_channel_coeffs(
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    group: usize,
    s: usize,
) -> [crate::speed_kernels::M31x4; 256] {
    use crate::speed_kernels::M31x4;
    let c0 = group * 4;
    if group < 6 {
        let b0 = &base_coeffs[c0];
        let b1 = &base_coeffs[c0 + 1];
        let b2 = &base_coeffs[c0 + 2];
        let b3 = &base_coeffs[c0 + 3];
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            M31x4::from_array([b0[idx].0, b1[idx].0, b2[idx].0, b3[idx].0])
        })
    } else if group == 6 {
        let b0 = &base_coeffs[24];
        let b1 = &base_coeffs[25];
        let b2 = &base_coeffs[26];
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            M31x4::from_array([b0[idx].0, b1[idx].0, b2[idx].0, d_coeffs[idx].0[0]])
        })
    } else {
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            let dl = d_coeffs[idx].0;
            M31x4::from_array([dl[1], dl[2], dl[3], dl[4]])
        })
    }
}

#[inline]
fn pack_c2_channel_coeffs(
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    group: usize,
    s: usize,
) -> [crate::speed_kernels::M31x4; 256] {
    use crate::speed_kernels::M31x4;
    if group == 0 {
        core::array::from_fn(|j| {
            let l = h1_coeffs[4 * j + s].0;
            M31x4::from_array([l[0], l[1], l[2], l[3]])
        })
    } else if group == 1 {
        core::array::from_fn(|j| {
            let idx = 4 * j + s;
            let l1 = h1_coeffs[idx].0;
            let l2 = h2_coeffs[idx].0;
            M31x4::from_array([l1[4], l2[0], l2[1], l2[2]])
        })
    } else {
        core::array::from_fn(|j| {
            let l2 = h2_coeffs[4 * j + s].0;
            M31x4::from_array([l2[3], l2[4], 0, 0])
        })
    }
}

fn encode_c1_block_into<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    dom: &mut BlockDomainF5,
    start: usize,
    c1_packed: &[[[crate::speed_kernels::M31x4; 256]; 4]; 8],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch: &mut [Vec<crate::speed_kernels::M31x4>; 4],
    scratch: &mut [crate::speed_kernels::M31x4],
    out_leaves: &mut [[u8; 32]],
) {
    let n = dom.len;
    dom.fill_block(shared, start);
    for group in 0..8usize {
        for s in 0..4usize {
            dom.eval_256_m31x4(&c1_packed[group][s], &mut ch[s], scratch);
        }
        let col_off = group * 16;
        for u in 0..n {
            let vals = crate::speed_kernels::phi_inverse_m31x4(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch[0][u], ch[1][u], ch[2][u], ch[3][u]],
            );
            let base = u * C1_LEAF_BYTES + col_off;
            vals[0].store_le_16(&mut leaf_bufs[base..base + 16]);
            vals[1].store_le_16(&mut leaf_bufs[base + C1_POINT_BYTES..base + C1_POINT_BYTES + 16]);
            vals[2].store_le_16(&mut leaf_bufs[base + 2 * C1_POINT_BYTES..base + 2 * C1_POINT_BYTES + 16]);
            vals[3].store_le_16(&mut leaf_bufs[base + 3 * C1_POINT_BYTES..base + 3 * C1_POINT_BYTES + 16]);
        }
    }
    if fast_sha {
        crate::speed_kernels::hash_c1_leaves_batch(
            merkle::C1_TAG,
            salt_seed,
            start,
            leaf_bufs,
            out_leaves,
        );
    } else {
        for u in 0..n {
            let salt = salt_at(hash, salt_seed, start + u);
            let leaf = &leaf_bufs[u * C1_LEAF_BYTES..(u + 1) * C1_LEAF_BYTES];
            out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C1_TAG, leaf, &salt);
        }
    }
}

fn commit_c1_f5<H: Digest32 + Sync>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    use crate::speed_kernels::M31x4;
    let c1_packed: Box<[[[M31x4; 256]; 4]; 8]> = Box::new(core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c1_channel_coeffs(base_coeffs, d_coeffs, g, s))
    }));
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = shared.len;
    let subtrees_per_block = n / SUBTREE_LEAVES;
    let num_blocks = FIBRE_COUNT / n;
    let c1_ref = &*c1_packed;
    let mut dom = BlockDomainF5::new(n)?;
    let mut leaf_bufs = vec![0u8; n * C1_LEAF_BYTES];
    let mut ch: [Vec<M31x4>; 4] = [
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
    ];
    let mut scratch = vec![M31x4::zero(); n];
    let mut block_leaves = vec![[0u8; 32]; n];
    let mut sub_buf = vec![[0u8; 32]; SUBTREE_LEAVES];
    for blk in 0..num_blocks {
        let start = blk * n;
        encode_c1_block_into(
            hash,
            fast_sha,
            shared,
            &mut dom,
            start,
            c1_ref,
            salt_seed,
            &mut leaf_bufs,
            &mut ch,
            &mut scratch,
            &mut block_leaves,
        );
        for sub in 0..subtrees_per_block {
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            let root = reduce_subtree_root(hash, &mut sub_buf, fast_sha);
            let sid = (start + off) >> (SUBTREE_BITS as u32);
            top_leaves[sid] = root;
        }
    }
    match PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha) { Some(t) => Ok(t), None => Err(Error::Allocation) }
}

fn encode_c2_block_into<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    dom: &mut BlockDomainF5,
    start: usize,
    c2_packed: &[[[crate::speed_kernels::M31x4; 256]; 4]; 3],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch: &mut [Vec<crate::speed_kernels::M31x4>; 4],
    scratch: &mut [crate::speed_kernels::M31x4],
    out_leaves: &mut [[u8; 32]],
) {
    let n = dom.len;
    dom.fill_block(shared, start);
    for group in 0..3usize {
        for s in 0..4usize {
            dom.eval_256_m31x4(&c2_packed[group][s], &mut ch[s], scratch);
        }
        let col_off = group * 16;
        if group < 2 {
            for u in 0..n {
                let vals = crate::speed_kernels::phi_inverse_m31x4(
                    dom.xy[u].x,
                    dom.xy[u].y,
                    [ch[0][u], ch[1][u], ch[2][u], ch[3][u]],
                );
                let base = u * C2_LEAF_BYTES + col_off;
                vals[0].store_le_16(&mut leaf_bufs[base..base + 16]);
                vals[1].store_le_16(&mut leaf_bufs[base + C2_POINT_BYTES..base + C2_POINT_BYTES + 16]);
                vals[2].store_le_16(&mut leaf_bufs[base + 2 * C2_POINT_BYTES..base + 2 * C2_POINT_BYTES + 16]);
                vals[3].store_le_16(&mut leaf_bufs[base + 3 * C2_POINT_BYTES..base + 3 * C2_POINT_BYTES + 16]);
            }
        } else {
            for u in 0..n {
                let vals = crate::speed_kernels::phi_inverse_m31x4(
                    dom.xy[u].x,
                    dom.xy[u].y,
                    [ch[0][u], ch[1][u], ch[2][u], ch[3][u]],
                );
                let base = u * C2_LEAF_BYTES + col_off;
                vals[0].store_le_8(&mut leaf_bufs[base..base + 8]);
                vals[1].store_le_8(&mut leaf_bufs[base + C2_POINT_BYTES..base + C2_POINT_BYTES + 8]);
                vals[2].store_le_8(&mut leaf_bufs[base + 2 * C2_POINT_BYTES..base + 2 * C2_POINT_BYTES + 8]);
                vals[3].store_le_8(&mut leaf_bufs[base + 3 * C2_POINT_BYTES..base + 3 * C2_POINT_BYTES + 8]);
            }
        }
    }
    if fast_sha {
        crate::speed_kernels::hash_c2_leaves_batch(
            merkle::C2_TAG,
            salt_seed,
            start,
            leaf_bufs,
            out_leaves,
        );
    } else {
        for u in 0..n {
            let salt = salt_at(hash, salt_seed, start + u);
            let leaf = &leaf_bufs[u * C2_LEAF_BYTES..(u + 1) * C2_LEAF_BYTES];
            out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C2_TAG, leaf, &salt);
        }
    }
}

fn commit_c2_f5<H: Digest32 + Sync>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    use crate::speed_kernels::M31x4;
    let c2_packed: Box<[[[M31x4; 256]; 4]; 3]> = Box::new(core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c2_channel_coeffs(h1_coeffs, h2_coeffs, g, s))
    }));
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = shared.len;
    let subtrees_per_block = n / SUBTREE_LEAVES;
    let num_blocks = FIBRE_COUNT / n;
    let c2_ref = &*c2_packed;
    let mut dom = BlockDomainF5::new(n)?;
    let mut leaf_bufs = vec![0u8; n * C2_LEAF_BYTES];
    let mut ch: [Vec<M31x4>; 4] = [
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
    ];
    let mut scratch = vec![M31x4::zero(); n];
    let mut block_leaves = vec![[0u8; 32]; n];
    let mut sub_buf = vec![[0u8; 32]; SUBTREE_LEAVES];
    for blk in 0..num_blocks {
        let start = blk * n;
        encode_c2_block_into(
            hash,
            fast_sha,
            shared,
            &mut dom,
            start,
            c2_ref,
            salt_seed,
            &mut leaf_bufs,
            &mut ch,
            &mut scratch,
            &mut block_leaves,
        );
        for sub in 0..subtrees_per_block {
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            let root = reduce_subtree_root(hash, &mut sub_buf, fast_sha);
            let sid = (start + off) >> (SUBTREE_BITS as u32);
            top_leaves[sid] = root;
        }
    }
    match PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha) { Some(t) => Ok(t), None => Err(Error::Allocation) }
}

#[inline]
fn pack_q1_g_coeffs(q1: &[G]) -> [[crate::speed_kernels::M31x4; 256]; 3] {
    use crate::speed_kernels::M31x4;
    let c0: [M31x4; 256] = core::array::from_fn(|j| {
        let l = q1[j].lo.0;
        M31x4::from_array([l[0], l[1], l[2], l[3]])
    });
    let c1: [M31x4; 256] = core::array::from_fn(|j| {
        let l = q1[j].lo.0;
        let h = q1[j].hi.0;
        M31x4::from_array([l[4], h[0], h[1], h[2]])
    });
    let c2: [M31x4; 256] = core::array::from_fn(|j| {
        let h = q1[j].hi.0;
        M31x4::from_array([h[3], h[4], 0, 0])
    });
    [c0, c1, c2]
}

fn commit_folded_g<H: Digest32 + Sync>(
    hash: H,
    fast_sha: bool,
    shared: &SharedLoPoints,
    q1: &[G],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    use crate::speed_kernels::M31x4;
    let q1_packed = pack_q1_g_coeffs(q1);
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = shared.len; // 1024 fibres -> 256 folded leaves = 1 subtree
    debug_assert_eq!(n, 4 * SUBTREE_LEAVES);
    let active_subtrees = (FIBRE_COUNT >> 2u32) >> (SUBTREE_BITS as u32);
    let q1_ref = &q1_packed;
    let mut dom = BlockDomainF5::new(n)?;
    let mut w0 = vec![M31x4::zero(); n];
    let mut w1 = vec![M31x4::zero(); n];
    let mut w2 = vec![M31x4::zero(); n];
    let mut scratch = vec![M31x4::zero(); n];
    let mut leaf_bufs = vec![0u8; SUBTREE_LEAVES * FOLDED_LEAF_BYTES];
    let mut sub_buf = vec![[0u8; 32]; SUBTREE_LEAVES];
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for sid in 0..TOP_LEAVES {
        let leaf_base = sid << (SUBTREE_BITS as u32);
        if sid < active_subtrees {
            let start = leaf_base * 4;
            dom.fill_block(shared, start);
            dom.eval_256_m31x4(&q1_ref[0], &mut w0, &mut scratch);
            dom.eval_256_m31x4(&q1_ref[1], &mut w1, &mut scratch);
            dom.eval_256_m31x4(&q1_ref[2], &mut w2, &mut scratch);
            for k in 0..SUBTREE_LEAVES {
                let base = k * FOLDED_LEAF_BYTES;
                for s in 0..4usize {
                    let idx = 4 * k + s;
                    let off = base + 40 * s;
                    w0[idx].store_le_16(&mut leaf_bufs[off..off + 16]);
                    w1[idx].store_le_16(&mut leaf_bufs[off + 16..off + 32]);
                    w2[idx].store_le_8(&mut leaf_bufs[off + 32..off + 40]);
                }
            }
            if fast_sha {
                crate::speed_kernels::hash_folded_active_g_batch(
                    salt_seed,
                    leaf_base,
                    &leaf_bufs,
                    &mut sub_buf,
                );
            } else {
                for k in 0..SUBTREE_LEAVES {
                    let salt = salt_at(hash, salt_seed, leaf_base + k);
                    let leaf = &leaf_bufs[k * FOLDED_LEAF_BYTES..(k + 1) * FOLDED_LEAF_BYTES];
                    sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, leaf, &salt);
                }
            }
        } else if fast_sha {
            crate::speed_kernels::hash_folded_inactive_g_batch(
                salt_seed,
                leaf_base,
                &mut sub_buf,
            );
        } else {
            for k in 0..SUBTREE_LEAVES {
                let salt = salt_at(hash, salt_seed, leaf_base + k);
                sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);
            }
        }
        let root = reduce_subtree_root(hash, &mut sub_buf, fast_sha);
        top_leaves[sid] = root;
    }
    match PrunedArityTree::from_top_leaves(hash, top_leaves, fast_sha) { Some(t) => Ok(t), None => Err(Error::Allocation) }
}

fn subtree_c1_leaves<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared256: &SharedLoPoints,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    use crate::speed_kernels::M31x4;
    let n = SUBTREE_LEAVES;
    let start = (sid as usize) << (SUBTREE_BITS as u32);
    let c1_packed: [[[M31x4; 256]; 4]; 8] = core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c1_channel_coeffs(base_coeffs, d_coeffs, g, s))
    });
    let mut dom = BlockDomainF5::new(n)?;
    let mut leaf_bufs = vec![0u8; n * C1_LEAF_BYTES];
    let mut ch: [Vec<M31x4>; 4] = [
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
    ];
    let mut scratch = vec![M31x4::zero(); n];
    let mut leaves = vec![[0u8; 32]; n];
    encode_c1_block_into(
        hash,
        fast_sha,
        shared256,
        &mut dom,
        start,
        &c1_packed,
        salt_seed,
        &mut leaf_bufs,
        &mut ch,
        &mut scratch,
        &mut leaves,
    );
    Ok(leaves)
}

fn subtree_c2_leaves<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared256: &SharedLoPoints,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    use crate::speed_kernels::M31x4;
    let n = SUBTREE_LEAVES;
    let start = (sid as usize) << (SUBTREE_BITS as u32);
    let c2_packed: [[[M31x4; 256]; 4]; 3] = core::array::from_fn(|g| {
        core::array::from_fn(|s| pack_c2_channel_coeffs(h1_coeffs, h2_coeffs, g, s))
    });
    let mut dom = BlockDomainF5::new(n)?;
    let mut leaf_bufs = vec![0u8; n * C2_LEAF_BYTES];
    let mut ch: [Vec<M31x4>; 4] = [
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
        vec![M31x4::zero(); n],
    ];
    let mut scratch = vec![M31x4::zero(); n];
    let mut leaves = vec![[0u8; 32]; n];
    encode_c2_block_into(
        hash,
        fast_sha,
        shared256,
        &mut dom,
        start,
        &c2_packed,
        salt_seed,
        &mut leaf_bufs,
        &mut ch,
        &mut scratch,
        &mut leaves,
    );
    Ok(leaves)
}

fn subtree_folded_leaves_g<H: Digest32>(
    hash: H,
    fast_sha: bool,
    shared1024: &SharedLoPoints,
    q1: &[G],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    use crate::speed_kernels::M31x4;
    let leaf_base = (sid as usize) << (SUBTREE_BITS as u32);
    let mut leaves = vec![[0u8; 32]; SUBTREE_LEAVES];
    if leaf_base >= (FIBRE_COUNT >> 2u32) {
        if fast_sha {
            crate::speed_kernels::hash_folded_inactive_g_batch(salt_seed, leaf_base, &mut leaves);
        } else {
            let zero_buf = [0u8; FOLDED_LEAF_BYTES];
            for k in 0..SUBTREE_LEAVES {
                let salt = salt_at(hash, salt_seed, leaf_base + k);
                leaves[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);
            }
        }
        return Ok(leaves);
    }
    let start = leaf_base * 4;
    let n = shared1024.len; // 1024 = 4 * SUBTREE_LEAVES
    let q1_packed = pack_q1_g_coeffs(q1);
    let mut dom = BlockDomainF5::new(n)?;
    dom.fill_block(shared1024, start);
    let mut w0 = vec![M31x4::zero(); n];
    let mut w1 = vec![M31x4::zero(); n];
    let mut w2 = vec![M31x4::zero(); n];
    let mut scratch = vec![M31x4::zero(); n];
    dom.eval_256_m31x4(&q1_packed[0], &mut w0, &mut scratch);
    dom.eval_256_m31x4(&q1_packed[1], &mut w1, &mut scratch);
    dom.eval_256_m31x4(&q1_packed[2], &mut w2, &mut scratch);
    let mut leaf_bufs = vec![0u8; SUBTREE_LEAVES * FOLDED_LEAF_BYTES];
    for k in 0..SUBTREE_LEAVES {
        let base = k * FOLDED_LEAF_BYTES;
        for s in 0..4usize {
            let idx = 4 * k + s;
            let off = base + 40 * s;
            w0[idx].store_le_16(&mut leaf_bufs[off..off + 16]);
            w1[idx].store_le_16(&mut leaf_bufs[off + 16..off + 32]);
            w2[idx].store_le_8(&mut leaf_bufs[off + 32..off + 40]);
        }
    }
    if fast_sha {
        crate::speed_kernels::hash_folded_active_g_batch(salt_seed, leaf_base, &leaf_bufs, &mut leaves);
    } else {
        for k in 0..SUBTREE_LEAVES {
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            let leaf = &leaf_bufs[k * FOLDED_LEAF_BYTES..(k + 1) * FOLDED_LEAF_BYTES];
            leaves[k] = private_leaf_hash_with_digest(hash, 0x72, leaf, &salt);
        }
    }
    Ok(leaves)
}

fn open_fibre_f5(
    u: FibreIndex,
    base_coeffs: &[[M31; 1024]; 27],
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    d_coeffs: &[F; 1024],
) -> ([u8; C1_LEAF_BYTES], [u8; C2_LEAF_BYTES]) {
    let pt: Point<M31> = domain::fibre_point(u);
    let mut basis = [M31::ONE; 256];
    let mut x = pt.x.mul(pt.x).double().sub(M31::ONE);
    for bit in 0..8 {
        let n = 1usize << (bit as u32);
        for j in 0..n {
            basis[n + j] = basis[j].mul(x);
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    let mut c1_buf = [0u8; C1_LEAF_BYTES];
    for col_idx in 0..27 {
        let coeff = &base_coeffs[col_idx];
        let mut ch = [M31::ZERO; 4];
        for j in 0..256 {
            let b = basis[j];
            for k in 0..4 {
                ch[k] = ch[k].add(coeff[4 * j + k].mul(b));
            }
        }
        let vals = phi_inverse(pt.x, pt.y, ch);
        for s in 0..4 {
            let off = s * C1_POINT_BYTES + 4 * col_idx;
            c1_buf[off..off + 4].copy_from_slice(&vals[s].0.to_le_bytes());
        }
    }
    fn eval_f_col(basis: &[M31; 256], pt: Point<M31>, coeff: &[F; 1024]) -> [F; 4] {
        let mut ch = [F::ZERO; 4];
        for j in 0..256 {
            let b = basis[j];
            for k in 0..4 {
                ch[k] = ch[k].add(coeff[4 * j + k].mul_m31(b));
            }
        }
        phi_inverse(F::from_m31(pt.x), F::from_m31(pt.y), ch)
    };
    let d_vals = eval_f_col(&basis, pt, d_coeffs);
    for s in 0..4 {
        let off = s * C1_POINT_BYTES + 27 * 4;
        c1_buf[off..off + 20].copy_from_slice(&d_vals[s].to_le_bytes());
    }
    let h1_vals = eval_f_col(&basis, pt, h1_coeffs);
    let h2_vals = eval_f_col(&basis, pt, h2_coeffs);
    let mut c2_buf = [0u8; C2_LEAF_BYTES];
    for s in 0..4 {
        let off = s * C2_POINT_BYTES;
        c2_buf[off..off + 20].copy_from_slice(&h1_vals[s].to_le_bytes());
        c2_buf[off + 20..off + 40].copy_from_slice(&h2_vals[s].to_le_bytes());
    }
    (c1_buf, c2_buf)
}

fn prove_f5w24_attempt<H: Digest32 + Sync>(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    shared1024: &SharedLoPoints,
    shared256: &SharedLoPoints,
    hash: H,
    seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 4]), Error> {
    let fast_sha = true;
    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
    fn fixture_secret<H: Digest32>(hash: H, seed: &[u8], public_bytes: &[u8], dom: &[u8]) -> [u8; 32] {
        hash.digest(&[dom, seed, public_bytes, &[Variant::S2.tag()]])
    };
    let context = StateOnlyHidingContext::pool_v1_pair_forest_v1(
        hash.digest(&[&public_bytes]),
        fixture_secret(hash, seed, &public_bytes, b"UNPROVED:V2:F5W24:fixture-mask-nonce"),
    );
    let ctx_bytes = context.encode();
    let binding = hash.digest(&[
        b"UNPROVED:V2:F5W24:PRIVATE-ATTEMPT",
        &public_bytes,
        &[Variant::S2.tag()],
        &ctx_bytes,
    ]);
    let attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(
        context.mask_nonce,
        fixture_secret(hash, seed, &public_bytes, b"UNPROVED:V2:F5W24:fixture-field-entropy"),
        fixture_secret(hash, seed, &public_bytes, b"UNPROVED:V2:F5W24:fixture-leaf-seed"),
    );
    // Reserve attempt nonce durably and derive private seeds from StateOnlyAttemptSecrets.
    let mut nonce_store = InMemoryStateOnlyMaskNonceStore::default();
    let (reserved, _legacy_material) = attempt
        .reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(
            hash,
            binding,
            context,
            &mut nonce_store,
        )
        .map_err(|_| Error::Semantic)?;
    let private_trace_seed = reserved
        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7e, 0)
        .map_err(|_| Error::Semantic)?;
    let private_col_seed = reserved
        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7f, 0)
        .map_err(|_| Error::Semantic)?;
    let mut noised = Box::new(trace.clone());
    apply_hiding_noise_24(&mut noised, hash, &private_trace_seed);
    let masks = ACTIVE_ROW_MASKS_24;

    let d_rows = Box::new(derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks)?);
    let h1_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H1-PAD", &private_col_seed, &ctx_bytes, &masks)?);
    let h2_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H2-PAD", &private_col_seed, &ctx_bytes, &masks)?);

    let mut base_rows: Box<[[M31; 1024]; 27]> = vec![[M31::ZERO; 1024]; 27]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    let mut base_coeffs: Box<[[M31; 1024]; 27]> = vec![[M31::ZERO; 1024]; 27]
        .into_boxed_slice()
        .try_into()
        .unwrap();
    for i in 0..27 {
        base_rows[i] = noised.base_column_array(i);
        base_coeffs[i] = Variant::S2.coefficients(&base_rows[i]);
    }
    let d_coeffs = Box::new(Variant::S2.coefficients(&d_rows));

    let salt_seed = reserved
        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7d, 0)
        .map_err(|_| Error::Semantic)?;
    let c1_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, merkle::C1_TAG);
    let c2_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, merkle::C2_TAG);
    let folded_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, 0x72);

    let c1_tree = commit_c1_f5(hash, fast_sha, shared1024, &base_coeffs, &d_coeffs, &c1_salt_seed)?;
    commit_helpers(public, hash, fast_sha, shared1024, shared256, c1_salt_seed, c2_salt_seed, folded_salt_seed, c1_tree, base_coeffs, d_coeffs, public_bytes, noised, base_rows, d_rows, h1_pad_rows, h2_pad_rows)
}

fn commit_helpers<H: Digest32 + Sync>(
    public: &PairForestTerminalStatement24,
    hash: H,
    fast_sha: bool,
    shared1024: &SharedLoPoints,
    shared256: &SharedLoPoints,
    c1_salt_seed: [u8; 32],
    c2_salt_seed: [u8; 32],
    folded_salt_seed: [u8; 32],
    c1_tree: PrunedArityTree,
    base_coeffs: Box<[[M31; 1024]; 27]>,
    d_coeffs: Box<[F; 1024]>,
    public_bytes: Vec<u8>,
    noised: Box<Trace24>,
    base_rows: Box<[[M31; 1024]; 27]>,
    d_rows: Box<[F; 1024]>,
    h1_pad_rows: Box<[F; 1024]>,
    h2_pad_rows: Box<[F; 1024]>,
) -> Result<(Vec<u8>, [usize; 4]), Error> {
    let c1_root = c1_tree.root();

    let mut sem_bytes = Vec::with_capacity(crate::f5w24_format::SEMANTIC_BYTES);
    sem_bytes.extend_from_slice(&c1_root);
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        DOMAIN_TAG,
        &[0],
        &(public_bytes.len() as u32).to_le_bytes(),
        &public_bytes,
        &c1_root,
    ]);
    fn absorb_sample<H: Digest32>(hash: H, row: u8, payload: &[u8], st: &mut [u8; 32], buf: &mut Vec<u8>) -> Result<F, Error> {
        let framed = encode_record_f5(row, payload)?;
        let absorbed = hash.digest(&[st, &[0, 0xa0 + row], &framed]);
        let block = hash.digest(&[&absorbed, &[1]]);
        *st = hash.digest(&[&absorbed, &[2]]);
        buf.extend_from_slice(&framed);
        Ok(ordinary_sample_f(&block))
    };

    let mut wide = [F::ZERO; 17];
    wide[13] = absorb_sample(hash, 0, &[], &mut state, &mut sem_bytes)?; // lambda1
    wide[14] = absorb_sample(hash, 1, &[], &mut state, &mut sem_bytes)?; // chi1
    wide[15] = absorb_sample(hash, 2, &[], &mut state, &mut sem_bytes)?; // lambda2
    wide[16] = absorb_sample(hash, 3, &[], &mut state, &mut sem_bytes)?; // chi2

    let variant24 = match public.payment {
        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,
        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,
    };
    let h1_rows = {
        let h1_active = build_copy_helper_f5w24(
            &noised.state,
            public.transition.live_snapshot.next_pair_index,
            variant24,
            wide[13],
            wide[14],
        );
        add_padding(&h1_active, &h1_pad_rows)
    };
    drop(h1_pad_rows);
    let h2_rows = {
        let h2_active = build_copy_helper_f5w24(
            &noised.state,
            public.transition.live_snapshot.next_pair_index,
            variant24,
            wide[15],
            wide[16],
        );
        add_padding(&h2_active, &h2_pad_rows)
    };
    drop(h2_pad_rows);
    drop(noised);
    let h1_coeffs = Box::new(Variant::S2.coefficients(&h1_rows));
    let h2_coeffs = Box::new(Variant::S2.coefficients(&h2_rows));
    let c2_tree = commit_c2_f5(hash, fast_sha, shared1024, &h1_coeffs, &h2_coeffs, &c2_salt_seed)?;
    let c2_root = c2_tree.root();

    wide[12] = absorb_sample(hash, 4, &c2_root, &mut state, &mut sem_bytes)?; // theta
    fn empty_rows<H: Digest32>(hash: H, state: &mut [u8; 32],
        sem_bytes: &mut Vec<u8>, wide: &mut [F; 17]) -> Result<(), Error> {
        let mut row = 5;
        while row < 16 {
            match absorb_sample(hash, row, &[], state, sem_bytes) {
                Ok(v) => wide[(row - 5) as usize] = v,
                Err(_) => break,
            }
            row += 1;
        }
        if row != 16 { return Err(Error::Semantic); }

        Ok(())
    }
    empty_rows(hash, &mut state, &mut sem_bytes, &mut wide)?;
    let mask_sum = cube_sum_f(&d_coeffs);
    wide[11] = absorb_sample(hash, 16, &mask_sum.to_le_bytes(), &mut state, &mut sem_bytes)?; // eta

    let columns_ref = ColumnsRef {
        base: base_rows,
        h1: h1_rows,
        h2: h2_rows,
        d: d_rows,
    };
    let (alpha, final_val) = prove_sumcheck_f5(
        hash,
        &mut state,
        &mut sem_bytes,
        mask_sum,
        &columns_ref,
        public, &wide, &d_coeffs,
    )?;

    let claims = point_claims_f5(&columns_ref, &alpha);
    drop(columns_ref);
    let term_check = terminal_f5w24(public, &claims, &alpha, &wide)
        .map_err(|_| Error::Semantic)?;
    if final_val != mask_at(&d_coeffs, &alpha).add(wide[11].mul(term_check)) {
        return Err(Error::Semantic);
    }

    let payload25 = claim_payload(&base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs, &alpha, &claims);
    let rec27 = encode_record_f5(27, &payload25)?;
    let ([z0, z1, z2], state3) = match sample_ood_f_simul(state, &rec27, hash) {
        Some(x) => x, None => return Err(Error::Rejected)
    };
    sem_bytes.extend_from_slice(&rec27);
    debug_assert_eq!(sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);

    prove_opening(public, hash, fast_sha, shared1024, shared256, c1_salt_seed, c2_salt_seed, folded_salt_seed, c1_tree, base_coeffs, d_coeffs, c2_tree, h1_coeffs, h2_coeffs, sem_bytes, state3, alpha, z0, z1, z2)
}

fn prove_opening<H: Digest32 + Sync>(
    public: &PairForestTerminalStatement24,
    hash: H,
    fast_sha: bool,
    shared1024: &SharedLoPoints,
    shared256: &SharedLoPoints,
    c1_salt_seed: [u8; 32],
    c2_salt_seed: [u8; 32],
    folded_salt_seed: [u8; 32],
    c1_tree: PrunedArityTree,
    base_coeffs: Box<[[M31; 1024]; 27]>,
    d_coeffs: Box<[F; 1024]>,
    c2_tree: PrunedArityTree,
    h1_coeffs: Box<[F; 1024]>,
    h2_coeffs: Box<[F; 1024]>,
    sem_bytes: Vec<u8>,
    state3: [u8; 32],
    alpha: [F; 10],
    z0: QuinticCirclePoint,
    z1: QuinticCirclePoint,
    z2: QuinticCirclePoint,
) -> Result<(Vec<u8>, [usize; 4]), Error> {
    let ep0 = eval_at_ood(&base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs, z0);
    let ep1 = eval_at_ood(&base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs, z1);
    let y2 = eval_at_ood(&base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs, z2);
    let mut ood_bytes = Vec::with_capacity(crate::f5w24_format::OOD_ENDPOINTS_BYTES);
    ood_bytes.extend_from_slice(&encode_f_slice(&ep0));
    ood_bytes.extend_from_slice(&encode_f_slice(&ep1));
    ood_bytes.extend_from_slice(&encode_f_slice(&y2));

    let mut t = TranscriptF5::new(hash, state3, Variant::S2);
    let gp = t.sample_affine_g(30, &ood_bytes);

    let q = combine(&base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs, &gp);
    let w = PointWeightsF5W24::new(alpha, &[z0, z1, z2])?;
    let inactive = inactive_sum_g(&w, &q);
    debug_assert_eq!(inactive, G::ZERO, "all 27 base columns, H1, H2, and D must be inactive-balanced");
    let inactive_bytes = inactive.to_le_bytes();
    let kappa = t.scalar_f(31, &inactive_bytes, false);
    let weights = w.materialize(kappa);
    let c0 = round_poly_gf(&q, &weights);
    let c0_bytes = encode_g_slice(&[c0[0], c0[1], c0[2], c0[3], c0[5], c0[6]]);
    let alpha0 = t.scalar_g(32, &c0_bytes, false);
    let q1 = fold_g(&q, alpha0, false);
    let w1 = fold_f_to_g_dual(&weights, alpha0);

    let folded_tree = commit_folded_g(hash, fast_sha, shared1024, &q1, &folded_salt_seed)?;
    let folded_root = folded_tree.root();
    drop(q);
    let c1 = round_poly_gg(&q1, &w1);
    drop(w1);
    let c1_bytes = encode_g_slice(&[c1[0], c1[1], c1[2], c1[3], c1[5], c1[6]]);
    let mut payload33 = Vec::with_capacity(32 + c1_bytes.len());
    payload33.extend_from_slice(&folded_root);
    payload33.extend_from_slice(&c1_bytes);
    let alpha1 = t.scalar_g(33, &payload33, false);

    let final_message = fold_g(&q1, alpha1, false);
    let final_bytes = encode_g_slice(&final_message);
    let queries = t.queries(34, &final_bytes)?;
    let _rho = t.scalar_f(35, &[], false);

    // Active F-linear rank guard on (H1, H2, D) (600 x 3,072) AND per-column M31 trace_guard on all 27 base columns!
    let ranks = ranks_joint_g(&w, &weights, [gp[27], gp[28], gp[29]], [alpha0, alpha1], &queries);
    if !hiding_rank_f5(ranks, gp[27], gp[28]) {
        return Err(Error::Rejected);
    }
    let _base_trace_ranks = trace_guard_w24(&w, &queries, 3)?;

    // Assemble header..nodes prefix (OFF_CERTIFICATE bytes), then append certificate & geometry hints.
    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);
    prefix.extend_from_slice(MAGIC);
    prefix.push(Variant::S2.tag());
    prefix.extend_from_slice(&[0u8; 7]);
    prefix.extend_from_slice(&sem_bytes);
    prefix.extend_from_slice(&ood_bytes);
    prefix.extend_from_slice(&inactive_bytes);
    prefix.extend_from_slice(&c0_bytes);
    prefix.extend_from_slice(&folded_root);
    prefix.extend_from_slice(&c1_bytes);
    prefix.extend_from_slice(&final_bytes);

    append_openings(hash, &mut prefix, &queries, &base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs,
        &q1, &c1_salt_seed, &c2_salt_seed, &folded_salt_seed)?;
    append_paths(public, hash, fast_sha, shared1024, shared256, c1_salt_seed, c2_salt_seed, folded_salt_seed, c1_tree, base_coeffs, d_coeffs, c2_tree, h1_coeffs, h2_coeffs, folded_tree, q1, queries, ranks, prefix)
}

fn append_paths<H: Digest32 + Sync>(
    public: &PairForestTerminalStatement24,
    hash: H,
    fast_sha: bool,
    shared1024: &SharedLoPoints,
    shared256: &SharedLoPoints,
    c1_salt_seed: [u8; 32],
    c2_salt_seed: [u8; 32],
    folded_salt_seed: [u8; 32],
    c1_tree: PrunedArityTree,
    base_coeffs: Box<[[M31; 1024]; 27]>,
    d_coeffs: Box<[F; 1024]>,
    c2_tree: PrunedArityTree,
    h1_coeffs: Box<[F; 1024]>,
    h2_coeffs: Box<[F; 1024]>,
    folded_tree: PrunedArityTree,
    q1: Vec<G>,
    queries: [u32; QUERIES],
    ranks: [usize; 4],
    mut prefix: Vec<u8>,
) -> Result<(Vec<u8>, [usize; 4]), Error> {
    let c_indices = distinct_sorted(&queries, false);
    let f_indices = distinct_sorted(&queries, true);
    let mp_c1 = match c1_tree
        .multiproof_recomputed(hash, &c_indices, fast_sha, |sid| {
            subtree_c1_leaves(hash, fast_sha, shared256, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)
        })
        { Some(mp) => mp, None => return Err(Error::Merkle) };
    drop(c1_tree);
    let mp_c2 = match c2_tree
        .multiproof_recomputed(hash, &c_indices, fast_sha, |sid| {
            subtree_c2_leaves(hash, fast_sha, shared256, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)
        })
        { Some(mp) => mp, None => return Err(Error::Merkle) };
    drop(c2_tree);
    let mp_f = match folded_tree
        .multiproof_recomputed(hash, &f_indices, fast_sha, |sid| {
            subtree_folded_leaves_g(hash, fast_sha, shared1024, &q1, &folded_salt_seed, sid)
        })
        { Some(mp) => mp, None => return Err(Error::Merkle) };
    drop(folded_tree);
    fn append_slot(prefix: &mut Vec<u8>, mp: Vec<u8>, cap: usize) -> Result<(), Error> {
        let slot_bytes = cap * 32;
        if mp.len() > slot_bytes { return Err(Error::Merkle); }
        prefix.extend_from_slice(&mp);
        prefix.resize(prefix.len() + (slot_bytes - mp.len()), 0u8);
        Ok(())
    }
    append_slot(&mut prefix, mp_c1, SLOT_NODES[0])?;
    append_slot(&mut prefix, mp_c2, SLOT_NODES[1])?;
    append_slot(&mut prefix, mp_f, SLOT_NODES[2])?;
    debug_assert_eq!(prefix.len(), OFF_CERTIFICATE);

    let full = build_certificate_and_hints_f5(public, &prefix, hash)?;
    Ok((full, ranks))
}

fn prove_f5w24_with_master_seed(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    master_seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 4], u8), Error> {
    if variant != Variant::S2 {
        return Err(Error::Semantic);
    }
    let hash = Host;
    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;
    let mut result = Err(Error::AttemptsExhausted);
    for attempt in 0..MAX_ATTEMPTS {
        let seed = if attempt == 0 {
            *master_seed
        } else {
            hash.digest(&[b"UNPROVED:V2:F5W24:RETRY", master_seed, &[attempt]])
        };
        match prove_f5w24_attempt(public, trace, &shared1024, &shared256, hash, &seed) {
            Ok((proof, ranks)) => { result = Ok((proof, ranks, attempt)); break; }
            Err(Error::Rejected) => continue,
            Err(e) => { result = Err(e); break; }
        }
    }
    result
}

/// Production native/wasm32 V2 prover: draws a fresh 32-byte master seed from
/// the platform CSPRNG (`getrandom` / `crypto.getRandomValues`) on every call.
pub fn prove_f5w24_with_ranks(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
) -> Result<(Vec<u8>, [usize; 4], u8), Error> {
    let mut master_seed = [0u8; 32];
    getrandom::fill(&mut master_seed).map_err(|_| Error::Entropy)?;
    prove_f5w24_with_master_seed(public, trace, variant, &master_seed)
}

/// Production native/wasm32 V2 prover returning the 65,372-byte proof.
pub fn prove_f5w24(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
) -> Result<Vec<u8>, Error> {
    prove_f5w24_with_ranks(public, trace, variant).map(|(p, _, _)| p)
}

/// Test-only deterministic prover entrypoint gated behind `deterministic-test-seed`.
/// Available only in explicit native host `prover` test builds (rejected at compile
/// time on `wasm32`, `solana`, and non-`prover` builds including verifier-only
/// `program-build` targets; native `aspis` test builds enable `program-build`
/// alongside `prover`).
#[cfg(all(
    feature = "deterministic-test-seed",
    not(target_arch = "wasm32"),
    not(target_os = "solana")
))]
pub fn prove_f5w24_fixture_with_ranks(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    fixture_seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 4], u8), Error> {
    prove_f5w24_with_master_seed(public, trace, variant, fixture_seed)
}

#[cfg(all(
    feature = "deterministic-test-seed",
    not(target_arch = "wasm32"),
    not(target_os = "solana")
))]
pub fn prove_f5w24_fixture(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    fixture_seed: &[u8; 32],
) -> Result<Vec<u8>, Error> {
    prove_f5w24_fixture_with_ranks(public, trace, variant, fixture_seed).map(|(p, _, _)| p)
}

fn eval_at_ood(base_coeffs: &[[M31; 1024]; 27], h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024], d_coeffs: &[F; 1024], pt: QuinticCirclePoint) -> [F; COLS] {
        let mut basis = [F::ONE; 512];
        let mut width = 1usize;
        let mut factor = pt.x;
        while width < 512 {
            for j in 0..width {
                basis[width + j] = basis[j].mul(factor);
            }
            width *= 2;
            let sq = factor.mul(factor);
            factor = sq.add(sq).sub(F::ONE);
        }
        let mut out = [F::ZERO; COLS];
        for l in 0..COLS {
            let mut p0 = F::ZERO;
            let mut p1 = F::ZERO;
            if l < 27 {
                let col = &base_coeffs[l];
                for k in 0..512 {
                    p0 = p0.add(basis[k].mul_m31(col[2 * k]));
                    p1 = p1.add(basis[k].mul_m31(col[2 * k + 1]));
                }
            } else {
                for k in 0..512 {
                    p0 = p0.add((if l == 27 { h1_coeffs[2 * k] } else if l == 28 { h2_coeffs[2 * k] } else { d_coeffs[2 * k] }).mul(basis[k]));
                    p1 = p1.add((if l == 27 { h1_coeffs[2 * k + 1] } else if l == 28 { h2_coeffs[2 * k + 1] } else { d_coeffs[2 * k + 1] }).mul(basis[k]));
                }
            }
            out[l] = p0.add(pt.y.mul(p1));
        }
        out
}

fn add_padding(active: &[F; 1024], padding: &[F; 1024]) -> Box<[F; 1024]> {
    let mut out = Box::new([F::ZERO; 1024]);
    for r in 0..1024 { out[r] = active[r].add(padding[r]); }
    out
}

fn claim_payload(base_coeffs: &[[M31; 1024]; 27], h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024], d_coeffs: &[F; 1024], alpha: &[F; 10], claims: &[[F; COLS]; 3]) -> Vec<u8> {
    let mut alpha_pows = [[F::ZERO; 28]; 10];
    for i in 0..10 {
        let mut p = F::ONE;
        for j in 0..28 {
            alpha_pows[i][j] = p;
            p = p.mul(alpha[i]);
        }
    }
    let mut extras = [F::ZERO; COLS];
    for l in 0..COLS {
        let mut sum = F::ZERO;
        if l < 27 {
            let coeff = &base_coeffs[l];
            for i in 0..10 {
                let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
                for j in 0..28 {
                    let k = start + j + 2 * (j / 14);
                    sum = sum.add(alpha_pows[i][j].mul_m31(coeff[k]));
                }
            }
        } else {
            for i in 0..10 {
                let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
                for j in 0..28 {
                    let k = start + j + 2 * (j / 14);
                    sum = sum.add(alpha_pows[i][j].mul(if l == 27 { h1_coeffs[k] } else if l == 28 { h2_coeffs[k] } else { d_coeffs[k] }));
                }
            }
        }
        extras[l] = sum;
    }
    debug_assert_eq!(mask_at(&d_coeffs, &alpha), extras[29]);

    let mut payload25 = Vec::with_capacity(4 * COLS * F_BYTES);
    for i in 0..3 {
        for j in 0..COLS { payload25.extend_from_slice(&claims[i][j].to_le_bytes()); }
    }
    for j in 0..COLS { payload25.extend_from_slice(&extras[j].to_le_bytes()); }
    payload25
}

fn combine(base_coeffs: &[[M31; 1024]; 27], h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024], d_coeffs: &[F; 1024], gp: &[G; COLS]) -> Vec<G> {
    let mut q = vec![G::ZERO; 1024];
    for j in 0..1024 {
        let mut acc = G::from_m31(base_coeffs[0][j]);
        for l in 1..27 {
            acc = acc.add(gp[l].mul_m31(base_coeffs[l][j]));
        }
        acc = acc.add(gp[27].mul_f(h1_coeffs[j]));
        acc = acc.add(gp[28].mul_f(h2_coeffs[j]));
        acc = acc.add(gp[29].mul_f(d_coeffs[j]));
        q[j] = acc;
    }

    q
}

fn inactive_sum_g(w: &PointWeightsF5W24, q: &[G]) -> G {
    let mut inactive = G::ZERO;
    for j in 0..1024 {
        let w0 = w.raw(0, j);
        if w0 != F::ZERO {
            inactive = inactive.add(q[j]);
        }
    }
    inactive
}

fn append_openings<H: Digest32>(hash: H, prefix: &mut Vec<u8>, queries: &[u32; QUERIES],
    base_coeffs: &[[M31; 1024]; 27], h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024], d_coeffs: &[F; 1024], q1: &[G], c1_salt_seed: &[u8; 32],
    c2_salt_seed: &[u8; 32], folded_salt_seed: &[u8; 32]) -> Result<(), Error> {
    let mut qi = 0;
    while qi < QUERIES {
        let u = match FibreIndex::new(queries[qi] as usize) { Ok(u) => u, Err(_) => break };
        let (c1_leaf, c2_leaf) = open_fibre_f5(u, &base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs);
        prefix.extend_from_slice(&c1_leaf);
        prefix.extend_from_slice(&c2_leaf);
        prefix.extend_from_slice(&salt_at(hash, &c1_salt_seed, u.get()));
        prefix.extend_from_slice(&salt_at(hash, &c2_salt_seed, u.get()));
        let f_idx = u.get() / 4;
        for s in 0..4 {
            let v = eval_q1_at_g(&q1, 4 * f_idx + s);
            prefix.extend_from_slice(&v.to_le_bytes());
        }
        prefix.extend_from_slice(&salt_at(hash, &folded_salt_seed, f_idx));
        qi += 1;
    }
    if qi != QUERIES { return Err(Error::Query); }

    Ok(())
}

/// Production browser/wallet V2 prover with durable nonce reservation before every attempt.
///
/// Draws a fresh 32-byte seed from the platform CSPRNG (`getrandom` / `crypto.getRandomValues`)
/// on every attempt and reserves `(SHA-256(public_statement), seed)` in the caller's durable
/// nonce store BEFORE touching the prover trace. Fails closed (`Error::Entropy`) if entropy
/// fails or the nonce store refuses or reports a duplicate reservation.
pub fn prove_f5w24_with_nonce_store<F>(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    mut reserve: F,
) -> Result<(Vec<u8>, [usize; 4], u8), Error>
where
    F: FnMut(&[u8; 32], &[u8; 32]) -> bool,
{
    if variant != Variant::S2 {
        return Err(Error::Semantic);
    }
    let pub_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
    let hash = Host;
    let stmt_hash = hash.digest(&[&pub_bytes]);
    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;
    for attempt in 0..MAX_ATTEMPTS {
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
        if !reserve(&stmt_hash, &seed) {
            return Err(Error::Entropy);
        }
        match prove_f5w24_attempt(public, trace, &shared1024, &shared256, hash, &seed) {
            Ok((proof, ranks)) => return Ok((proof, ranks, attempt)),
            Err(Error::Rejected) => continue,
            Err(e) => return Err(e),
        }
    }
    Err(Error::AttemptsExhausted)
}
