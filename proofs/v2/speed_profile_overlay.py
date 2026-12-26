#!/usr/bin/env python3
"""Phase 1 time-and-SHA256 profiler overlay for Aspis V2 Stage-5 prover (F5H-A2T and F5H-A4T).

Applies cleanly on top of Stage 5 (`ram_reduce.py --stage 5`).
Adds `speed_prof.rs` with monotonic phase timers (native `Instant` or wasm32 imported
`speed_now_ms`) and active-phase tracking so a counting `HashFn` can record exact
SHA-256 calls, input bytes, and 64-byte compression blocks per phase.

Leaves the verifier, transcript, and every proof byte completely unchanged.
"""
from pathlib import Path


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


SPEED_PROF_RS = r'''//! Lightweight phase timer and SHA-256 compression counter for Aspis V2 Phase 1 profiling.
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

pub const NUM_PHASES: usize = 25;

pub const P_OTHER: usize = 0;
pub const P_DOMAIN_INIT: usize = 1;
pub const P_TRACE_MASKS_COEFFS: usize = 2;
pub const P_C1_DOMAIN_FILL: usize = 3;
pub const P_C1_LDE_BASE: usize = 4;
pub const P_C1_LDE_D: usize = 5;
pub const P_C1_SALTS: usize = 6;
pub const P_C1_LEAF_HASH: usize = 7;
pub const P_C1_MERKLE_SUB: usize = 8;
pub const P_C1_MERKLE_TOP: usize = 9;
pub const P_C2_COPY_COEFFS: usize = 10;
pub const P_C2_DOMAIN_FILL: usize = 11;
pub const P_C2_LDE: usize = 12;
pub const P_C2_SALTS: usize = 13;
pub const P_C2_LEAF_HASH: usize = 14;
pub const P_C2_MERKLE_SUB: usize = 15;
pub const P_C2_MERKLE_TOP: usize = 16;
pub const P_SUMCHECK: usize = 17;
pub const P_OOD_AND_FOLD0: usize = 18;
pub const P_FOLDED_DOMAIN_FILL: usize = 19;
pub const P_FOLDED_LDE: usize = 20;
pub const P_FOLDED_SALTS: usize = 21;
pub const P_FOLDED_LEAF_HASH: usize = 22;
pub const P_FOLDED_MERKLE: usize = 23;
pub const P_RANK_GUARDS: usize = 24;

// Extend cleanly to 28 buckets including inactive folded + opening split.
pub const NUM_BUCKETS: usize = 29;
pub const P_FOLDED_SALTS_INACTIVE: usize = 25;
pub const P_FOLDED_LEAF_INACTIVE: usize = 26;
pub const P_OPENING_SUBTREE_RECOMP: usize = 27;
pub const P_OPENING_ASSEMBLE_CERT: usize = 28;

pub const PHASE_NAMES: [&str; NUM_BUCKETS] = [
    "other",
    "domain_init",
    "trace_masks_and_coeffs",
    "c1_domain_fill",
    "c1_lde_base_27cols",
    "c1_lde_d_col",
    "c1_salts",
    "c1_leaf_hash",
    "c1_merkle_subtrees",
    "c1_merkle_top",
    "c2_copy_helpers_and_coeffs",
    "c2_domain_fill",
    "c2_lde_h1_h2",
    "c2_salts",
    "c2_leaf_hash",
    "c2_merkle_subtrees",
    "c2_merkle_top",
    "sumcheck_10_rounds",
    "ood_and_fold0",
    "folded_domain_fill",
    "folded_lde_q1",
    "folded_salts_active",
    "folded_leaf_hash_active",
    "folded_merkle_all",
    "rank_guards_joint_and_trace",
    "folded_salts_inactive",
    "folded_leaf_hash_inactive",
    "opening_subtree_recomp",
    "opening_assemble_and_cert",
];

static CURRENT: AtomicUsize = AtomicUsize::new(P_OTHER);
static LAST_NS: AtomicU64 = AtomicU64::new(0);
static PHASE_NS: [AtomicU64; NUM_BUCKETS] = [const { AtomicU64::new(0) }; NUM_BUCKETS];
static SHA_CALLS: [AtomicU64; NUM_BUCKETS] = [const { AtomicU64::new(0) }; NUM_BUCKETS];
static SHA_BYTES: [AtomicU64; NUM_BUCKETS] = [const { AtomicU64::new(0) }; NUM_BUCKETS];
static SHA_BLOCKS: [AtomicU64; NUM_BUCKETS] = [const { AtomicU64::new(0) }; NUM_BUCKETS];

#[cfg(target_arch = "wasm32")]
extern "C" {
    fn speed_now_ms() -> f64;
}

#[cfg(not(target_arch = "wasm32"))]
static START_EPOCH: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

#[inline(always)]
pub fn now_ns() -> u64 {
    #[cfg(target_arch = "wasm32")]
    {
        let ms = unsafe { speed_now_ms() };
        (ms * 1_000_000.0) as u64
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let origin = START_EPOCH.get_or_init(std::time::Instant::now);
        origin.elapsed().as_nanos() as u64
    }
}

pub fn reset() {
    for i in 0..NUM_BUCKETS {
        PHASE_NS[i].store(0, Ordering::Relaxed);
        SHA_CALLS[i].store(0, Ordering::Relaxed);
        SHA_BYTES[i].store(0, Ordering::Relaxed);
        SHA_BLOCKS[i].store(0, Ordering::Relaxed);
    }
    CURRENT.store(P_OTHER, Ordering::Relaxed);
    LAST_NS.store(now_ns(), Ordering::Relaxed);
}

#[inline(always)]
pub fn enter(phase: usize) {
    let t = now_ns();
    let prev = CURRENT.swap(phase, Ordering::Relaxed);
    let last = LAST_NS.swap(t, Ordering::Relaxed);
    if t >= last && prev < NUM_BUCKETS {
        PHASE_NS[prev].fetch_add(t - last, Ordering::Relaxed);
    }
}

pub fn finish() {
    enter(P_OTHER);
}

#[inline(always)]
pub fn record_sha(total_bytes: usize) {
    let p = CURRENT.load(Ordering::Relaxed);
    if p < NUM_BUCKETS {
        let blocks = ((total_bytes + 9 + 63) / 64) as u64;
        SHA_CALLS[p].fetch_add(1, Ordering::Relaxed);
        SHA_BYTES[p].fetch_add(total_bytes as u64, Ordering::Relaxed);
        SHA_BLOCKS[p].fetch_add(blocks, Ordering::Relaxed);
    }
}

pub fn snapshot_ns() -> [u64; NUM_BUCKETS] {
    core::array::from_fn(|i| PHASE_NS[i].load(Ordering::Relaxed))
}

pub fn snapshot_sha() -> ([u64; NUM_BUCKETS], [u64; NUM_BUCKETS], [u64; NUM_BUCKETS]) {
    (
        core::array::from_fn(|i| SHA_CALLS[i].load(Ordering::Relaxed)),
        core::array::from_fn(|i| SHA_BYTES[i].load(Ordering::Relaxed)),
        core::array::from_fn(|i| SHA_BLOCKS[i].load(Ordering::Relaxed)),
    )
}
'''


def main() -> None:
    probe_src = Path("crates/aspis-r1-cost-probe/src")
    (probe_src / "speed_prof.rs").write_text(SPEED_PROF_RS)

    lib_path = probe_src / "lib.rs"
    lib = lib_path.read_text()
    if "pub mod speed_prof;" not in lib:
        lib_path.write_text(lib + "\npub mod speed_prof;\n")

    prover_path = probe_src / "f5w24_prover.rs"
    pr = prover_path.read_text()

    # Instrument encode_c1_block_into (split fill_block, lde_base, lde_d, salts, leaf_hash)
    pr = rep_once(
        pr,
        r'''fn encode_c1_block_into<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    start: usize,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch_m31: &mut [Vec<M31>; 4],
    scratch_m31: &mut [M31],
    ch_f: &mut [Vec<F>; 4],
    scratch_f: &mut [F],
    out_leaves: &mut [[u8; 32]],
) {
    let n = dom.len;
    dom.fill_block(start);
    let mut c_m31 = [M31::ZERO; 256];
    for (col_idx, coeff) in base_coeffs.iter().enumerate() {
        for s in 0..4 {
            for j in 0..256 {
                c_m31[j] = coeff[4 * j + s];
            }
            dom.eval_256_m31(&c_m31, &mut ch_m31[s], scratch_m31);
        }
        let col_off = 4 * col_idx;
        for u in 0..n {
            let vals = phi_inverse(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch_m31[0][u], ch_m31[1][u], ch_m31[2][u], ch_m31[3][u]],
            );
            let base = u * C1_LEAF_BYTES + col_off;
            for s in 0..4 {
                let off = base + s * C1_POINT_BYTES;
                leaf_bufs[off..off + 4].copy_from_slice(&vals[s].0.to_le_bytes());
            }
        }
    }
    let mut c_f = [F::ZERO; 256];
    for s in 0..4 {
        for j in 0..256 {
            c_f[j] = d_coeffs[4 * j + s];
        }
        dom.eval_256_f(&c_f, &mut ch_f[s], scratch_f);
    }
    let d_off = 27 * 4;
    for u in 0..n {
        let vals = phi_inverse_f_m31(
            dom.xy[u].x,
            dom.xy[u].y,
            [ch_f[0][u], ch_f[1][u], ch_f[2][u], ch_f[3][u]],
        );
        let base = u * C1_LEAF_BYTES + d_off;
        for s in 0..4 {
            let off = base + s * C1_POINT_BYTES;
            leaf_bufs[off..off + 20].copy_from_slice(&vals[s].to_le_bytes());
        }
    }
    for u in 0..n {
        let salt = salt_at(hash, salt_seed, start + u);
        let leaf = &leaf_bufs[u * C1_LEAF_BYTES..(u + 1) * C1_LEAF_BYTES];
        out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C1_TAG, leaf, &salt);
    }
}''',
        r'''fn encode_c1_block_into<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    start: usize,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch_m31: &mut [Vec<M31>; 4],
    scratch_m31: &mut [M31],
    ch_f: &mut [Vec<F>; 4],
    scratch_f: &mut [F],
    salts_buf: &mut [[u8; 32]],
    out_leaves: &mut [[u8; 32]],
    in_commit: bool,
) {
    let n = dom.len;
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C1_DOMAIN_FILL); }
    dom.fill_block(start);
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C1_LDE_BASE); }
    let mut c_m31 = [M31::ZERO; 256];
    for (col_idx, coeff) in base_coeffs.iter().enumerate() {
        for s in 0..4 {
            for j in 0..256 {
                c_m31[j] = coeff[4 * j + s];
            }
            dom.eval_256_m31(&c_m31, &mut ch_m31[s], scratch_m31);
        }
        let col_off = 4 * col_idx;
        for u in 0..n {
            let vals = phi_inverse(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch_m31[0][u], ch_m31[1][u], ch_m31[2][u], ch_m31[3][u]],
            );
            let base = u * C1_LEAF_BYTES + col_off;
            for s in 0..4 {
                let off = base + s * C1_POINT_BYTES;
                leaf_bufs[off..off + 4].copy_from_slice(&vals[s].0.to_le_bytes());
            }
        }
    }
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C1_LDE_D); }
    let mut c_f = [F::ZERO; 256];
    for s in 0..4 {
        for j in 0..256 {
            c_f[j] = d_coeffs[4 * j + s];
        }
        dom.eval_256_f(&c_f, &mut ch_f[s], scratch_f);
    }
    let d_off = 27 * 4;
    for u in 0..n {
        let vals = phi_inverse_f_m31(
            dom.xy[u].x,
            dom.xy[u].y,
            [ch_f[0][u], ch_f[1][u], ch_f[2][u], ch_f[3][u]],
        );
        let base = u * C1_LEAF_BYTES + d_off;
        for s in 0..4 {
            let off = base + s * C1_POINT_BYTES;
            leaf_bufs[off..off + 20].copy_from_slice(&vals[s].to_le_bytes());
        }
    }
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C1_SALTS); }
    for u in 0..n {
        salts_buf[u] = salt_at(hash, salt_seed, start + u);
    }
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C1_LEAF_HASH); }
    for u in 0..n {
        let leaf = &leaf_bufs[u * C1_LEAF_BYTES..(u + 1) * C1_LEAF_BYTES];
        out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C1_TAG, leaf, &salts_buf[u]);
    }
}''',
    )

    pr = rep_once(
        pr,
        r'''    let mut block_leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(n) {
        encode_c1_block_into(
            hash,
            dom,
            start,
            base_coeffs,
            d_coeffs,
            salt_seed,
            &mut leaf_bufs,
            &mut ch_m31,
            &mut scratch_m31,
            &mut ch_f,
            &mut scratch_f,
            &mut block_leaves,
        );
        for sub in 0..(n / SUBTREE_LEAVES) {
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            top_leaves[(start + off) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(leaf_bufs);
    drop(ch_m31);
    drop(scratch_m31);
    drop(ch_f);
    drop(scratch_f);
    drop(block_leaves);
    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)''',
        r'''    let mut salts_buf = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut block_leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(n) {
        encode_c1_block_into(
            hash,
            dom,
            start,
            base_coeffs,
            d_coeffs,
            salt_seed,
            &mut leaf_bufs,
            &mut ch_m31,
            &mut scratch_m31,
            &mut ch_f,
            &mut scratch_f,
            &mut salts_buf,
            &mut block_leaves,
            true,
        );
        crate::speed_prof::enter(crate::speed_prof::P_C1_MERKLE_SUB);
        for sub in 0..(n / SUBTREE_LEAVES) {
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            top_leaves[(start + off) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(leaf_bufs);
    drop(ch_m31);
    drop(scratch_m31);
    drop(ch_f);
    drop(scratch_f);
    drop(salts_buf);
    drop(block_leaves);
    crate::speed_prof::enter(crate::speed_prof::P_C1_MERKLE_TOP);
    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)''',
    )

    # Instrument encode_c2_block_into & commit_c2_f5
    pr = rep_once(
        pr,
        r'''fn encode_c2_block_into<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    start: usize,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch_f: &mut [Vec<F>; 4],
    scratch_f: &mut [F],
    out_leaves: &mut [[u8; 32]],
) {
    let n = dom.len;
    dom.fill_block(start);
    let mut c_f = [F::ZERO; 256];
    for (col_off, coeffs) in [(0usize, h1_coeffs), (20usize, h2_coeffs)] {
        for s in 0..4 {
            for j in 0..256 {
                c_f[j] = coeffs[4 * j + s];
            }
            dom.eval_256_f(&c_f, &mut ch_f[s], scratch_f);
        }
        for u in 0..n {
            let vals = phi_inverse_f_m31(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch_f[0][u], ch_f[1][u], ch_f[2][u], ch_f[3][u]],
            );
            let base = u * C2_LEAF_BYTES + col_off;
            for s in 0..4 {
                let off = base + s * C2_POINT_BYTES;
                leaf_bufs[off..off + 20].copy_from_slice(&vals[s].to_le_bytes());
            }
        }
    }
    for u in 0..n {
        let salt = salt_at(hash, salt_seed, start + u);
        let leaf = &leaf_bufs[u * C2_LEAF_BYTES..(u + 1) * C2_LEAF_BYTES];
        out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C2_TAG, leaf, &salt);
    }
}''',
        r'''fn encode_c2_block_into<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    start: usize,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    leaf_bufs: &mut [u8],
    ch_f: &mut [Vec<F>; 4],
    scratch_f: &mut [F],
    salts_buf: &mut [[u8; 32]],
    out_leaves: &mut [[u8; 32]],
    in_commit: bool,
) {
    let n = dom.len;
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C2_DOMAIN_FILL); }
    dom.fill_block(start);
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C2_LDE); }
    let mut c_f = [F::ZERO; 256];
    for (col_off, coeffs) in [(0usize, h1_coeffs), (20usize, h2_coeffs)] {
        for s in 0..4 {
            for j in 0..256 {
                c_f[j] = coeffs[4 * j + s];
            }
            dom.eval_256_f(&c_f, &mut ch_f[s], scratch_f);
        }
        for u in 0..n {
            let vals = phi_inverse_f_m31(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch_f[0][u], ch_f[1][u], ch_f[2][u], ch_f[3][u]],
            );
            let base = u * C2_LEAF_BYTES + col_off;
            for s in 0..4 {
                let off = base + s * C2_POINT_BYTES;
                leaf_bufs[off..off + 20].copy_from_slice(&vals[s].to_le_bytes());
            }
        }
    }
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C2_SALTS); }
    for u in 0..n {
        salts_buf[u] = salt_at(hash, salt_seed, start + u);
    }
    if in_commit { crate::speed_prof::enter(crate::speed_prof::P_C2_LEAF_HASH); }
    for u in 0..n {
        let leaf = &leaf_bufs[u * C2_LEAF_BYTES..(u + 1) * C2_LEAF_BYTES];
        out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C2_TAG, leaf, &salts_buf[u]);
    }
}''',
    )

    pr = rep_once(
        pr,
        r'''    let mut block_leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(n) {
        encode_c2_block_into(
            hash,
            dom,
            start,
            h1_coeffs,
            h2_coeffs,
            salt_seed,
            &mut leaf_bufs,
            &mut ch_f,
            &mut scratch_f,
            &mut block_leaves,
        );
        for sub in 0..(n / SUBTREE_LEAVES) {
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            top_leaves[(start + off) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(leaf_bufs);
    drop(ch_f);
    drop(scratch_f);
    drop(block_leaves);
    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)''',
        r'''    let mut salts_buf = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut block_leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(n) {
        encode_c2_block_into(
            hash,
            dom,
            start,
            h1_coeffs,
            h2_coeffs,
            salt_seed,
            &mut leaf_bufs,
            &mut ch_f,
            &mut scratch_f,
            &mut salts_buf,
            &mut block_leaves,
            true,
        );
        crate::speed_prof::enter(crate::speed_prof::P_C2_MERKLE_SUB);
        for sub in 0..(n / SUBTREE_LEAVES) {
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            top_leaves[(start + off) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(leaf_bufs);
    drop(ch_f);
    drop(scratch_f);
    drop(salts_buf);
    drop(block_leaves);
    crate::speed_prof::enter(crate::speed_prof::P_C2_MERKLE_TOP);
    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)''',
    )

    # Instrument commit_folded_f5
    pr = rep_once(
        pr,
        r'''    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(n) {
        dom.fill_block(start);
        dom.eval_256_f(q1, &mut word, &mut scratch_f);
        let block_folded = n / 4;
        for sub in 0..(block_folded / SUBTREE_LEAVES) {
            let sub_local = sub * SUBTREE_LEAVES;
            let leaf_base = (start / 4) + sub_local;
            for k in 0..SUBTREE_LEAVES {
                let local_u = sub_local + k;
                let u = leaf_base + k;
                for s in 0..4 {
                    buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
                }
                let salt = salt_at(hash, salt_seed, u);
                sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salt);
            }
            top_leaves[leaf_base >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(word);
    drop(scratch_f);
    let active_subtrees = (1usize << 22) >> SUBTREE_BITS;
    for sid in active_subtrees..TOP_LEAVES {
        let leaf_base = sid << SUBTREE_BITS;
        for k in 0..SUBTREE_LEAVES {
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);
        }
        top_leaves[sid] = reduce_subtree_root(hash, &mut sub_buf);
    }
    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)''',
        r'''    let mut salts_sub = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(n) {
        crate::speed_prof::enter(crate::speed_prof::P_FOLDED_DOMAIN_FILL);
        dom.fill_block(start);
        crate::speed_prof::enter(crate::speed_prof::P_FOLDED_LDE);
        dom.eval_256_f(q1, &mut word, &mut scratch_f);
        let block_folded = n / 4;
        for sub in 0..(block_folded / SUBTREE_LEAVES) {
            let sub_local = sub * SUBTREE_LEAVES;
            let leaf_base = (start / 4) + sub_local;
            crate::speed_prof::enter(crate::speed_prof::P_FOLDED_SALTS);
            for k in 0..SUBTREE_LEAVES {
                salts_sub[k] = salt_at(hash, salt_seed, leaf_base + k);
            }
            crate::speed_prof::enter(crate::speed_prof::P_FOLDED_LEAF_HASH);
            for k in 0..SUBTREE_LEAVES {
                let local_u = sub_local + k;
                for s in 0..4 {
                    buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
                }
                sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salts_sub[k]);
            }
            crate::speed_prof::enter(crate::speed_prof::P_FOLDED_MERKLE);
            top_leaves[leaf_base >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(word);
    drop(scratch_f);
    let active_subtrees = (1usize << 22) >> SUBTREE_BITS;
    for sid in active_subtrees..TOP_LEAVES {
        let leaf_base = sid << SUBTREE_BITS;
        crate::speed_prof::enter(crate::speed_prof::P_FOLDED_SALTS_INACTIVE);
        for k in 0..SUBTREE_LEAVES {
            salts_sub[k] = salt_at(hash, salt_seed, leaf_base + k);
        }
        crate::speed_prof::enter(crate::speed_prof::P_FOLDED_LEAF_INACTIVE);
        for k in 0..SUBTREE_LEAVES {
            sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salts_sub[k]);
        }
        crate::speed_prof::enter(crate::speed_prof::P_FOLDED_MERKLE);
        top_leaves[sid] = reduce_subtree_root(hash, &mut sub_buf);
    }
    drop(salts_sub);
    crate::speed_prof::enter(crate::speed_prof::P_FOLDED_MERKLE);
    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)''',
    )

    # Update subtree_c1_leaves and subtree_c2_leaves callers of encode_*_block_into
    pr = rep_once(
        pr,
        r'''    let mut leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    encode_c1_block_into(
        hash,
        dom,
        start,
        base_coeffs,
        d_coeffs,
        salt_seed,
        &mut leaf_bufs,
        &mut ch_m31,
        &mut scratch_m31,
        &mut ch_f,
        &mut scratch_f,
        &mut leaves,
    );''',
        r'''    let mut salts_buf = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    encode_c1_block_into(
        hash,
        dom,
        start,
        base_coeffs,
        d_coeffs,
        salt_seed,
        &mut leaf_bufs,
        &mut ch_m31,
        &mut scratch_m31,
        &mut ch_f,
        &mut scratch_f,
        &mut salts_buf,
        &mut leaves,
        false,
    );''',
    )

    pr = rep_once(
        pr,
        r'''    let mut leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    encode_c2_block_into(
        hash,
        dom,
        start,
        h1_coeffs,
        h2_coeffs,
        salt_seed,
        &mut leaf_bufs,
        &mut ch_f,
        &mut scratch_f,
        &mut leaves,
    );''',
        r'''    let mut salts_buf = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    encode_c2_block_into(
        hash,
        dom,
        start,
        h1_coeffs,
        h2_coeffs,
        salt_seed,
        &mut leaf_bufs,
        &mut ch_f,
        &mut scratch_f,
        &mut salts_buf,
        &mut leaves,
        false,
    );''',
    )

    # Top-level phase markers in prove_f5w24_fixture_with_ranks and prove_f5w24_attempt
    pr = rep_once(
        pr,
        "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;",
        "    crate::speed_prof::reset();\n"
        "    crate::speed_prof::enter(crate::speed_prof::P_DOMAIN_INIT);\n"
        "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;",
    )
    pr = rep_once(
        pr,
        "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
        "    crate::speed_prof::enter(crate::speed_prof::P_TRACE_MASKS_COEFFS);\n"
        "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
    )
    pr = rep_once(
        pr,
        "    let h1_rows = {",
        "    crate::speed_prof::enter(crate::speed_prof::P_C2_COPY_COEFFS);\n    let h1_rows = {",
    )
    pr = rep_once(
        pr,
        "    let columns_ref = ColumnsRef {",
        "    crate::speed_prof::enter(crate::speed_prof::P_SUMCHECK);\n    let columns_ref = ColumnsRef {",
    )
    pr = rep_once(
        pr,
        "    let mut alpha_pows = [[F::ZERO; 28]; 10];",
        "    crate::speed_prof::enter(crate::speed_prof::P_OOD_AND_FOLD0);\n    let mut alpha_pows = [[F::ZERO; 28]; 10];",
    )
    pr = rep_once(
        pr,
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
        "    crate::speed_prof::enter(crate::speed_prof::P_RANK_GUARDS);\n"
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
    )
    pr = rep_once(
        pr,
        "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
        "    crate::speed_prof::enter(crate::speed_prof::P_OPENING_ASSEMBLE_CERT);\n"
        "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
    )
    pr = rep_once(
        pr,
        "    let mp_c1 = c1_tree",
        "    crate::speed_prof::enter(crate::speed_prof::P_OPENING_SUBTREE_RECOMP);\n    let mp_c1 = c1_tree",
    )
    pr = rep_once(
        pr,
        "    let full = build_certificate_and_hints_f5(public, &prefix, hash)?;",
        "    crate::speed_prof::enter(crate::speed_prof::P_OPENING_ASSEMBLE_CERT);\n"
        "    let full = build_certificate_and_hints_f5(public, &prefix, hash)?;\n"
        "    crate::speed_prof::finish();",
    )

    prover_path.write_text(pr)
    print("speed_profile_overlay.py applied cleanly.")


if __name__ == "__main__":
    main()
