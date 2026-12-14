#!/usr/bin/env python3
"""Non-invasive phase-marker hook overlay for heap profiling f5w24_prover.rs.

Adds a minimal lock-free phase-id callback module (`ram_prof`) to
`crates/aspis-r1-cost-probe/src/lib.rs` and inserts `crate::ram_prof::enter(id)`
calls at phase boundaries in `f5w24_prover.rs`. Does NOT alter any prover data
structure, allocation, or output byte.

Usage: python3 ram_profile_hooks.py
"""
from pathlib import Path


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


RAM_PROF_RS = r'''//! Minimal phase-tracking hook for counting-allocator heap profiling.
//! Zero allocations; only an atomic phase id and an optional callback.
use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

pub const PHASE_SETUP: usize = 0;
pub const PHASE_ENCODING_DOMAIN: usize = 1;
pub const PHASE_TRACE_AND_MASKS: usize = 2;
pub const PHASE_SALTS_C1: usize = 3;
pub const PHASE_SALTS_C2: usize = 4;
pub const PHASE_SALTS_FOLDED: usize = 5;
pub const PHASE_COMMIT_C1_LDE: usize = 6;
pub const PHASE_COMMIT_C1_TREE: usize = 7;
pub const PHASE_COPY_AND_C2_LDE: usize = 8;
pub const PHASE_COMMIT_C2_TREE: usize = 9;
pub const PHASE_SUMCHECK: usize = 10;
pub const PHASE_OOD_AND_FOLD0: usize = 11;
pub const PHASE_COMMIT_FOLDED_LDE: usize = 12;
pub const PHASE_COMMIT_FOLDED_TREE: usize = 13;
pub const PHASE_RANK_GUARDS: usize = 14;
pub const PHASE_OPENING_AND_CERT: usize = 15;
pub const NUM_PHASES: usize = 16;

pub const PHASE_NAMES: [&str; NUM_PHASES] = [
    "setup_fixture",
    "encoding_domain",
    "trace_and_masks",
    "salts_c1",
    "salts_c2",
    "salts_folded",
    "commit_c1_lde_and_leaves",
    "commit_c1_merkle_tree",
    "copy_helpers_and_c2_lde",
    "commit_c2_merkle_tree",
    "sumcheck_tables_and_rounds",
    "ood_evals_and_fold0",
    "commit_folded_lde_and_leaves",
    "commit_folded_merkle_tree",
    "rank_guards",
    "opening_multiproofs_and_cert",
];

static CURRENT_PHASE: AtomicUsize = AtomicUsize::new(PHASE_SETUP);
static HOOK_FN: AtomicPtr<()> = AtomicPtr::new(core::ptr::null_mut());

pub fn set_hook(f: fn(usize)) {
    HOOK_FN.store(f as *mut (), Ordering::Release);
}

#[inline(always)]
pub fn current() -> usize {
    CURRENT_PHASE.load(Ordering::Relaxed)
}

#[inline(always)]
pub fn enter(phase: usize) {
    CURRENT_PHASE.store(phase, Ordering::Relaxed);
    let ptr = HOOK_FN.load(Ordering::Acquire);
    if !ptr.is_null() {
        let f: fn(usize) = unsafe { core::mem::transmute(ptr) };
        f(phase);
    }
}
'''


def main() -> None:
    probe_src = Path("crates/aspis-r1-cost-probe/src")
    (probe_src / "ram_prof.rs").write_text(RAM_PROF_RS)

    lib_path = probe_src / "lib.rs"
    lib = lib_path.read_text()
    if "pub mod ram_prof;" not in lib:
        lib = lib + "\npub mod ram_prof;\n"
        lib_path.write_text(lib)

    pr_path = probe_src / "f5w24_prover.rs"
    pr = pr_path.read_text()

    # 1. EncodingDomainF5::new in prove_f5w24_fixture_with_ranks
    pr = rep_once(
        pr,
        "    let domain = EncodingDomainF5::new()?;",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_ENCODING_DOMAIN);\n"
        "    let domain = EncodingDomainF5::new()?;",
    )

    # 2. Trace & masks at start of prove_f5w24_attempt
    pr = rep_once(
        pr,
        "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_TRACE_AND_MASKS);\n"
        "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
    )

    # 3. Salts C1, C2, folded
    pr = rep_once(
        pr,
        "    let c1_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C1_TAG);\n"
        "    let c2_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C2_TAG);\n"
        "    let folded_salts = derive_salts(hash, &salt_seed, &ctx_bytes, 0x72);",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_SALTS_C1);\n"
        "    let c1_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C1_TAG);\n"
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_SALTS_C2);\n"
        "    let c2_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C2_TAG);\n"
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_SALTS_FOLDED);\n"
        "    let folded_salts = derive_salts(hash, &salt_seed, &ctx_bytes, 0x72);",
    )

    # 4. C1 commit (LDE + leaves vs Merkle tree)
    pr = rep_once(
        pr,
        "    let c1_tree = commit_c1_f5(hash, domain, &base_coeffs, &d_coeffs, &c1_salts)?;",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_C1_LDE);\n"
        "    let c1_tree = commit_c1_f5(hash, domain, &base_coeffs, &d_coeffs, &c1_salts)?;",
    )
    # Inside commit_c1_f5, commit_c2_f5, commit_folded_f5: split ArityTree::new cleanly
    # Split on the exact call line so each of the 3 commit functions gets its own phase marker.
    tree_call = "    ArityTree::new(hash, leaves).ok_or(Error::Allocation)"
    parts = pr.split(tree_call)
    assert len(parts) == 4, f"expected 3 ArityTree::new calls, got {len(parts) - 1}"
    phases = [
        "crate::ram_prof::PHASE_COMMIT_C1_TREE",
        "crate::ram_prof::PHASE_COMMIT_C2_TREE",
        "crate::ram_prof::PHASE_COMMIT_FOLDED_TREE",
    ]
    pr = (
        parts[0]
        + f"    crate::ram_prof::enter({phases[0]});\n"
        + tree_call
        + parts[1]
        + f"    crate::ram_prof::enter({phases[1]});\n"
        + tree_call
        + parts[2]
        + f"    crate::ram_prof::enter({phases[2]});\n"
        + tree_call
        + parts[3]
    )

    # 5. Copy helpers and C2 LDE
    pr = rep_once(
        pr,
        "    let h1_active = build_copy_helper_f5w24(",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_COPY_AND_C2_LDE);\n"
        "    let h1_active = build_copy_helper_f5w24(",
    )

    # 6. Sumcheck tables & rounds
    pr = rep_once(
        pr,
        "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_SUMCHECK);\n"
        "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
    )

    # 7. OOD evals and fold0
    pr = rep_once(
        pr,
        "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_OOD_AND_FOLD0);\n"
        "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
    )

    # 8. Folded commit
    pr = rep_once(
        pr,
        "    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salts)?;",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_FOLDED_LDE);\n"
        "    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salts)?;",
    )

    # 9. Rank guards
    pr = rep_once(
        pr,
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_RANK_GUARDS);\n"
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
    )

    # 10. Opening, multiproofs, and certificate
    pr = rep_once(
        pr,
        "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
        "    crate::ram_prof::enter(crate::ram_prof::PHASE_OPENING_AND_CERT);\n"
        "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
    )

    pr_path.write_text(pr)
    print("Applied ram_profile_hooks.py (16 phase markers, zero data changes).")


if __name__ == "__main__":
    main()
