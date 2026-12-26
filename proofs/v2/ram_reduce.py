#!/usr/bin/env python3
"""Byte-identical prover memory-reduction overlays for Aspis V2 (F5H-A4T and F5H-A2T).

Applies cleanly on top of F5H + arity_merkle.py <4|2> + arity_trim.py.
Modifies ONLY prover-side files (`f5w24_prover.rs`, and `f5w24_rank.rs` in stage 5).
Leaves the verifier, protocol, wire format, masking, query count, challenge width,
and every emitted proof byte strictly unchanged.

Cumulative stages (measure each independently):
  --stage 1 : On-the-fly leaf salts (drops 3 x 512 MiB salt Vecs = -1,536 MiB)
              and early frees of trace/row buffers.
  --stage 2 : + Pruned top-level Merkle trees (SUBTREE_LEAVES = 1024; keeps levels
              5..=12 for 4-ary = 0.67 MiB/tree or 10..=24 for 2-ary = 1.00 MiB/tree)
              with on-demand 1024-leaf subtree recomputation for the <=17 queried
              positions (-2,046 MiB A4T / -3,069 MiB A2T).
  --stage 3 : + Factored on-the-fly BlockDomain (BLOCK = 4096, ~96 KiB; eliminates
              256 MiB EncodingDomainF5), iterative ping-pong LDE butterfly (eliminates
              ~122 GB recursive Vec churn), and streaming column-by-column leaf
              hashing into reused scratch (~2.5 MiB vs 132 MiB block LDE).
  --stage 4 : + Keep M31 base columns as u32 (eliminates all_coeffs [[F; 1024]; 30]
              and columns_rows [Vec<F>; 30]), box fixed column arrays off stack so
              default 1 MiB wasm32 stack succeeds, avoid cloning FoldedF5.absorbed
              until round 6, and reuse sumcheck line scratch buffers.
  --stage 5 : + Flatten ranks_joint_f5 in f5w24_rank.rs into one 374 x 3072 flat
              Vec<F> without temporary indiv/batch Vec<Vec<F>> clones (-6.4 MiB).

Optional `--profile` injects `crate::ram_prof::enter(...)` phase markers for
counting-allocator profiling without changing any allocation or output byte.

Usage: python3 ram_reduce.py --stage <1|2|3|4|5> [--profile]
"""
import argparse
import re
from pathlib import Path


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


def detect_arity(probe_src: Path) -> int:
    fmt = (probe_src / "f5w24_format.rs").read_text()
    m = re.search(r"pub const TREE_ARITY: usize = (\d+);", fmt)
    assert m, "TREE_ARITY not found in f5w24_format.rs (apply arity_merkle.py first)"
    arity = int(m.group(1))
    assert arity in (2, 4), f"unsupported TREE_ARITY={arity}"
    return arity


def maybe_prof(enabled: bool, phase: str) -> str:
    if not enabled:
        return ""
    return f"    crate::ram_prof::enter(crate::ram_prof::{phase});\n"


def install_ram_prof(probe_src: Path) -> None:
    from ram_profile_hooks import RAM_PROF_RS

    (probe_src / "ram_prof.rs").write_text(RAM_PROF_RS)
    lib_path = probe_src / "lib.rs"
    lib = lib_path.read_text()
    if "pub mod ram_prof;" not in lib:
        lib_path.write_text(lib + "\npub mod ram_prof;\n")


def patch_stage1(pr: str, profile: bool) -> str:
    # Replace derive_salts with on-the-fly seed + salt_at
    pr = rep_once(
        pr,
        r'''fn derive_salts<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    tag: u8,
) -> Vec<[u8; 32]> {
    let seed = hash.digest(&[b"UNPROVED:V2:F5W24:LEAF-SALTS", nonce, ctx_bytes, &[tag]]);
    let mut out = Vec::with_capacity(FIBRE_COUNT);
    for u in 0..FIBRE_COUNT {
        out.push(hash.digest(&[&seed, &(u as u32).to_le_bytes()]));
    }
    out
}''',
        r'''fn derive_salt_seed<H: Digest32>(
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
}''',
    )

    # Update commit_c1_f5, commit_c2_f5, commit_folded_f5 to take &[u8; 32] salt_seed
    pr = rep_once(
        pr,
        "    d_coeffs: &[F; 1024],\n    salts: &[[u8; 32]],\n) -> Result<ArityTree, Error> {",
        "    d_coeffs: &[F; 1024],\n    salt_seed: &[u8; 32],\n) -> Result<ArityTree, Error> {",
    )
    pr = rep_once(
        pr,
        "            leaves[start + u] =\n"
        "                private_leaf_hash_with_digest(hash, merkle::C1_TAG, &leaf_buf, &salts[start + u]);",
        "            let salt = salt_at(hash, salt_seed, start + u);\n"
        "            leaves[start + u] =\n"
        "                private_leaf_hash_with_digest(hash, merkle::C1_TAG, &leaf_buf, &salt);",
    )

    pr = rep_once(
        pr,
        "    h2_coeffs: &[F; 1024],\n    salts: &[[u8; 32]],\n) -> Result<ArityTree, Error> {",
        "    h2_coeffs: &[F; 1024],\n    salt_seed: &[u8; 32],\n) -> Result<ArityTree, Error> {",
    )
    pr = rep_once(
        pr,
        "            leaves[start + u] =\n"
        "                private_leaf_hash_with_digest(hash, merkle::C2_TAG, &leaf_buf, &salts[start + u]);",
        "            let salt = salt_at(hash, salt_seed, start + u);\n"
        "            leaves[start + u] =\n"
        "                private_leaf_hash_with_digest(hash, merkle::C2_TAG, &leaf_buf, &salt);",
    )

    pr = rep_once(
        pr,
        "    q1: &[F],\n    salts: &[[u8; 32]],\n) -> Result<ArityTree, Error> {",
        "    q1: &[F],\n    salt_seed: &[u8; 32],\n) -> Result<ArityTree, Error> {",
    )
    pr = rep_once(
        pr,
        "            leaves[u] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salts[u]);",
        "            let salt = salt_at(hash, salt_seed, u);\n"
        "            leaves[u] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salt);",
    )
    pr = rep_once(
        pr,
        "    for u in (1usize << 22)..FIBRE_COUNT {\n"
        "        leaves[u] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salts[u]);\n"
        "    }",
        "    for u in (1usize << 22)..FIBRE_COUNT {\n"
        "        let salt = salt_at(hash, salt_seed, u);\n"
        "        leaves[u] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);\n"
        "    }",
    )

    # Update call sites in prove_f5w24_attempt + early drops
    pr = rep_once(
        pr,
        "    let c1_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C1_TAG);\n"
        "    let c2_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C2_TAG);\n"
        "    let folded_salts = derive_salts(hash, &salt_seed, &ctx_bytes, 0x72);\n\n"
        "    let c1_tree = commit_c1_f5(hash, domain, &base_coeffs, &d_coeffs, &c1_salts)?;",
        f"{maybe_prof(profile, 'PHASE_SALTS_C1')}"
        "    let c1_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, merkle::C1_TAG);\n"
        f"{maybe_prof(profile, 'PHASE_SALTS_C2')}"
        "    let c2_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, merkle::C2_TAG);\n"
        f"{maybe_prof(profile, 'PHASE_SALTS_FOLDED')}"
        "    let folded_salt_seed = derive_salt_seed(hash, &salt_seed, &ctx_bytes, 0x72);\n\n"
        f"{maybe_prof(profile, 'PHASE_COMMIT_C1_LDE')}"
        "    let c1_tree = commit_c1_f5(hash, domain, &base_coeffs, &d_coeffs, &c1_salt_seed)?;",
    )
    pr = rep_once(
        pr,
        "    let c2_tree = commit_c2_f5(hash, domain, &h1_coeffs, &h2_coeffs, &c2_salts)?;",
        "    drop(noised);\n"
        "    let c2_tree = commit_c2_f5(hash, domain, &h1_coeffs, &h2_coeffs, &c2_salt_seed)?;",
    )
    pr = rep_once(
        pr,
        "    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salts)?;",
        f"{maybe_prof(profile, 'PHASE_COMMIT_FOLDED_LDE')}"
        "    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salt_seed)?;",
    )
    pr = rep_once(
        pr,
        "    let claims = point_claims_f5(&columns_rows, &alpha);",
        "    let claims = point_claims_f5(&columns_rows, &alpha);\n    drop(columns_rows);",
    )
    pr = rep_once(
        pr,
        "        prefix.extend_from_slice(&c1_salts[u.get()]);\n"
        "        prefix.extend_from_slice(&c2_salts[u.get()]);\n"
        "        let f_idx = u.get() / 4;\n"
        "        for s in 0..4 {\n"
        "            let v = eval_q1_at(&q1, 4 * f_idx + s);\n"
        "            prefix.extend_from_slice(&v.to_le_bytes());\n"
        "        }\n"
        "        prefix.extend_from_slice(&folded_salts[f_idx]);",
        "        prefix.extend_from_slice(&salt_at(hash, &c1_salt_seed, u.get()));\n"
        "        prefix.extend_from_slice(&salt_at(hash, &c2_salt_seed, u.get()));\n"
        "        let f_idx = u.get() / 4;\n"
        "        for s in 0..4 {\n"
        "            let v = eval_q1_at(&q1, 4 * f_idx + s);\n"
        "            prefix.extend_from_slice(&v.to_le_bytes());\n"
        "        }\n"
        "        prefix.extend_from_slice(&salt_at(hash, &folded_salt_seed, f_idx));",
    )

    if profile:
        pr = rep_once(
            pr,
            "    let domain = EncodingDomainF5::new()?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_ENCODING_DOMAIN);\n"
            "    let domain = EncodingDomainF5::new()?;",
        )
        pr = rep_once(
            pr,
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_TRACE_AND_MASKS);\n"
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
        )
        pr = rep_once(
            pr,
            "    let h1_active = build_copy_helper_f5w24(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COPY_AND_C2_LDE);\n"
            "    let h1_active = build_copy_helper_f5w24(",
        )
        pr = rep_once(
            pr,
            "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_SUMCHECK);\n"
            "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
        )
        pr = rep_once(
            pr,
            "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OOD_AND_FOLD0);\n"
            "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
        )
        pr = rep_once(
            pr,
            "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_RANK_GUARDS);\n"
            "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
        )
        pr = rep_once(
            pr,
            "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OPENING_AND_CERT);\n"
            "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
        )
        tree_call = "    ArityTree::new(hash, leaves).ok_or(Error::Allocation)"
        parts = pr.split(tree_call)
        assert len(parts) == 4
        pr = (
            parts[0]
            + "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_C1_TREE);\n"
            + tree_call
            + parts[1]
            + "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_C2_TREE);\n"
            + tree_call
            + parts[2]
            + "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_FOLDED_TREE);\n"
            + tree_call
            + parts[3]
        )
    return pr


def build_pruned_tree_rs(arity: int) -> str:
    if arity == 4:
        keep_level = 5
        shift_per_level = 2
        total_levels = 12
        top_levels = 7
        parent_hash = "hash.digest(&[&prefix, &g[0], &g[1], &g[2], &g[3]])"
    else:
        keep_level = 10
        shift_per_level = 1
        total_levels = 24
        top_levels = 14
        parent_hash = "hash.digest(&[&prefix, &g[0], &g[1]])"

    return f'''const SUBTREE_BITS: usize = 10;
const SUBTREE_LEAVES: usize = 1 << SUBTREE_BITS; // 1024 leaves per subtree
const TOP_LEAVES: usize = FIBRE_COUNT >> SUBTREE_BITS; // 16,384 top leaves (512 KiB)
const KEEP_LEVEL: usize = {keep_level};
const SHIFT_PER_LEVEL: usize = {shift_per_level};
const TOTAL_TREE_LEVELS: usize = {total_levels};
const TOP_TREE_LEVELS: usize = {top_levels};
const TREE_ARITY_LOCAL: usize = {arity};

#[inline]
fn reduce_subtree_root<H: Digest32>(hash: H, buf: &mut [[u8; 32]]) -> [u8; 32] {{
    debug_assert_eq!(buf.len(), SUBTREE_LEAVES);
    let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
    let mut len = SUBTREE_LEAVES;
    for _ in 0..KEEP_LEVEL {{
        let next_len = len / TREE_ARITY_LOCAL;
        for p in 0..next_len {{
            let base = p * TREE_ARITY_LOCAL;
            let g = &buf[base..base + TREE_ARITY_LOCAL];
            buf[p] = {parent_hash};
        }}
        len = next_len;
    }}
    debug_assert_eq!(len, 1);
    buf[0]
}}

struct LocalSubtree {{
    subtree_id: u32,
    levels: Vec<Vec<[u8; 32]>>, // levels[0..KEEP_LEVEL], plus root
    root: [u8; 32],
}}

impl LocalSubtree {{
    fn new<H: Digest32>(hash: H, subtree_id: u32, leaves: Vec<[u8; 32]>) -> Self {{
        debug_assert_eq!(leaves.len(), SUBTREE_LEAVES);
        let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
        let mut levels = Vec::with_capacity(KEEP_LEVEL);
        levels.push(leaves);
        for d in 0..(KEEP_LEVEL - 1) {{
            let prev = &levels[d];
            let mut next = Vec::with_capacity(prev.len() / TREE_ARITY_LOCAL);
            for g in prev.chunks_exact(TREE_ARITY_LOCAL) {{
                next.push({parent_hash});
            }}
            levels.push(next);
        }}
        let top = &levels[KEEP_LEVEL - 1];
        debug_assert_eq!(top.len(), TREE_ARITY_LOCAL);
        let g = &top[..TREE_ARITY_LOCAL];
        let root = {parent_hash};
        Self {{
            subtree_id,
            levels,
            root,
        }}
    }}
}}

struct PrunedArityTree {{
    /// levels[0] is tree level KEEP_LEVEL (len = TOP_LEAVES = 16,384).
    /// levels[TOP_TREE_LEVELS] is the root (len = 1).
    levels: Vec<Vec<[u8; 32]>>,
}}

impl PrunedArityTree {{
    fn from_top_leaves<H: Digest32>(hash: H, top_leaves: Vec<[u8; 32]>) -> Option<Self> {{
        if top_leaves.len() != TOP_LEAVES {{
            return None;
        }}
        let prefix: [u8; 2] = [0x52, TREE_ARITY_LOCAL as u8];
        let mut levels = Vec::with_capacity(TOP_TREE_LEVELS + 1);
        levels.push(top_leaves);
        for d in 0..TOP_TREE_LEVELS {{
            let prev = &levels[d];
            let mut next = Vec::with_capacity(prev.len() / TREE_ARITY_LOCAL);
            for g in prev.chunks_exact(TREE_ARITY_LOCAL) {{
                next.push({parent_hash});
            }}
            levels.push(next);
        }}
        Some(Self {{ levels }})
    }}

    fn root(&self) -> [u8; 32] {{
        self.levels[TOP_TREE_LEVELS][0]
    }}

    fn multiproof_recomputed<H, FLeaves>(
        &self,
        hash: H,
        indices: &[u32],
        mut build_subtree_leaves: FLeaves,
    ) -> Option<Vec<u8>>
    where
        H: Digest32,
        FLeaves: FnMut(u32) -> Result<Vec<[u8; 32]>, Error>,
    {{
        if indices.is_empty()
            || indices.windows(2).any(|w| w[0] >= w[1])
            || (*indices.last().unwrap() as usize) >= FIBRE_COUNT
        {{
            return None;
        }}
        // Collect unique subtree ids touched by queried indices (at most 17).
        let mut sub_ids: Vec<u32> = indices.iter().map(|&idx| idx >> SUBTREE_BITS).collect();
        sub_ids.dedup();
        let mut locals: Vec<LocalSubtree> = Vec::with_capacity(sub_ids.len());
        for &sid in &sub_ids {{
            let leaves = build_subtree_leaves(sid).ok()?;
            let local = LocalSubtree::new(hash, sid, leaves);
            if local.root != self.levels[0][sid as usize] {{
                return None;
            }}
            locals.push(local);
        }}

        let mut out = Vec::new();
        let mut row = indices.to_vec();
        for depth in 0..TOTAL_TREE_LEVELS {{
            let mut next = Vec::new();
            let mut i = 0;
            while i < row.len() {{
                let parent = row[i] >> SHIFT_PER_LEVEL;
                let base = parent << SHIFT_PER_LEVEL;
                for slot in 0..(TREE_ARITY_LOCAL as u32) {{
                    let child = base | slot;
                    if row.get(i) == Some(&child) {{
                        i += 1;
                    }} else if depth < KEEP_LEVEL {{
                        let shift = SHIFT_PER_LEVEL * (KEEP_LEVEL - depth);
                        let sid = child >> shift;
                        let local_idx = (child & ((1u32 << shift) - 1)) as usize;
                        let pos = locals.binary_search_by_key(&sid, |l| l.subtree_id).ok()?;
                        out.extend_from_slice(&locals[pos].levels[depth][local_idx]);
                    }} else {{
                        out.extend_from_slice(&self.levels[depth - KEEP_LEVEL][child as usize]);
                    }}
                }}
                next.push(parent);
            }}
            row = next;
        }}
        Some(out)
    }}
}}
'''


def patch_stage2(pr: str, arity: int, profile: bool) -> str:
    # Start from stage 1 without stage 1's ArityTree::new prof hooks (we place our own hooks cleanly)
    pr = patch_stage1(pr, profile=False)

    # Replace ArityTree struct+impl with PrunedArityTree
    at_start = pr.index("struct ArityTree {")
    at_end = pr.index("const MAX_ATTEMPTS: u8 = 8;", at_start)
    pr = pr[:at_start] + build_pruned_tree_rs(arity) + "\n" + pr[at_end:]

    # Replace commit_c1_f5, commit_c2_f5, commit_folded_f5 to stream into top_leaves (16,384 nodes)
    c1_start = pr.index("fn commit_c1_f5<H: Digest32>(")
    c_end = pr.index("fn open_fibre_f5(", c1_start)
    new_commits = f'''fn commit_c1_f5<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {{
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {{
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let mut base_words: Vec<Vec<M31>> = Vec::with_capacity(27);
        for col in base_coeffs {{
            base_words.push(part.encode(col)?);
        }}
        let d_word = part.encode(d_coeffs)?;
        let mut leaf_buf = [0u8; C1_LEAF_BYTES];
        for sub in 0..(BLOCK / SUBTREE_LEAVES) {{
            let sub_base = sub * SUBTREE_LEAVES;
            for local_u in 0..SUBTREE_LEAVES {{
                let u = sub_base + local_u;
                let mut at = 0usize;
                for s in 0..4 {{
                    let idx = 4 * u + s;
                    for w in &base_words {{
                        leaf_buf[at..at + 4].copy_from_slice(&w[idx].0.to_le_bytes());
                        at += 4;
                    }}
                    leaf_buf[at..at + 20].copy_from_slice(&d_word[idx].to_le_bytes());
                    at += 20;
                }}
                debug_assert_eq!(at, C1_LEAF_BYTES);
                let salt = salt_at(hash, salt_seed, start + u);
                sub_buf[local_u] =
                    private_leaf_hash_with_digest(hash, merkle::C1_TAG, &leaf_buf, &salt);
            }}
            top_leaves[(start + sub_base) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }}
    }}
{maybe_prof(profile, 'PHASE_COMMIT_C1_TREE')}    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)
}}

fn commit_c2_f5<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {{
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {{
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let h1_word = part.encode(h1_coeffs)?;
        let h2_word = part.encode(h2_coeffs)?;
        let mut leaf_buf = [0u8; C2_LEAF_BYTES];
        for sub in 0..(BLOCK / SUBTREE_LEAVES) {{
            let sub_base = sub * SUBTREE_LEAVES;
            for local_u in 0..SUBTREE_LEAVES {{
                let u = sub_base + local_u;
                for s in 0..4 {{
                    let off = s * C2_POINT_BYTES;
                    leaf_buf[off..off + 20].copy_from_slice(&h1_word[4 * u + s].to_le_bytes());
                    leaf_buf[off + 20..off + 40].copy_from_slice(&h2_word[4 * u + s].to_le_bytes());
                }}
                let salt = salt_at(hash, salt_seed, start + u);
                sub_buf[local_u] =
                    private_leaf_hash_with_digest(hash, merkle::C2_TAG, &leaf_buf, &salt);
            }}
            top_leaves[(start + sub_base) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }}
    }}
{maybe_prof(profile, 'PHASE_COMMIT_C2_TREE')}    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)
}}

fn commit_folded_f5<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    q1: &[F],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {{
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {{
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let word = part.evaluate(q1, 0)?;
        let mut buf = [0u8; FOLDED_LEAF_BYTES];
        let block_folded = BLOCK / 4;
        for sub in 0..(block_folded / SUBTREE_LEAVES) {{
            let sub_local = sub * SUBTREE_LEAVES;
            let leaf_base = (start / 4) + sub_local;
            for k in 0..SUBTREE_LEAVES {{
                let local_u = sub_local + k;
                let u = leaf_base + k;
                for s in 0..4 {{
                    buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
                }}
                let salt = salt_at(hash, salt_seed, u);
                sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salt);
            }}
            top_leaves[leaf_base >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }}
    }}
    let active_subtrees = (1usize << 22) >> SUBTREE_BITS;
    for sid in active_subtrees..TOP_LEAVES {{
        let leaf_base = sid << SUBTREE_BITS;
        for k in 0..SUBTREE_LEAVES {{
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);
        }}
        top_leaves[sid] = reduce_subtree_root(hash, &mut sub_buf);
    }}
{maybe_prof(profile, 'PHASE_COMMIT_FOLDED_TREE')}    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)
}}

fn subtree_c1_leaves<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {{
    let start = (sid as usize) << SUBTREE_BITS;
    let part = domain.slice_block(start, start + SUBTREE_LEAVES);
    let mut base_words: Vec<Vec<M31>> = Vec::with_capacity(27);
    for col in base_coeffs {{
        base_words.push(part.encode(col)?);
    }}
    let d_word = part.encode(d_coeffs)?;
    let mut leaves = Vec::with_capacity(SUBTREE_LEAVES);
    let mut leaf_buf = [0u8; C1_LEAF_BYTES];
    for u in 0..SUBTREE_LEAVES {{
        let mut at = 0usize;
        for s in 0..4 {{
            let idx = 4 * u + s;
            for w in &base_words {{
                leaf_buf[at..at + 4].copy_from_slice(&w[idx].0.to_le_bytes());
                at += 4;
            }}
            leaf_buf[at..at + 20].copy_from_slice(&d_word[idx].to_le_bytes());
            at += 20;
        }}
        let salt = salt_at(hash, salt_seed, start + u);
        leaves.push(private_leaf_hash_with_digest(hash, merkle::C1_TAG, &leaf_buf, &salt));
    }}
    Ok(leaves)
}}

fn subtree_c2_leaves<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {{
    let start = (sid as usize) << SUBTREE_BITS;
    let part = domain.slice_block(start, start + SUBTREE_LEAVES);
    let h1_word = part.encode(h1_coeffs)?;
    let h2_word = part.encode(h2_coeffs)?;
    let mut leaves = Vec::with_capacity(SUBTREE_LEAVES);
    let mut leaf_buf = [0u8; C2_LEAF_BYTES];
    for u in 0..SUBTREE_LEAVES {{
        for s in 0..4 {{
            let off = s * C2_POINT_BYTES;
            leaf_buf[off..off + 20].copy_from_slice(&h1_word[4 * u + s].to_le_bytes());
            leaf_buf[off + 20..off + 40].copy_from_slice(&h2_word[4 * u + s].to_le_bytes());
        }}
        let salt = salt_at(hash, salt_seed, start + u);
        leaves.push(private_leaf_hash_with_digest(hash, merkle::C2_TAG, &leaf_buf, &salt));
    }}
    Ok(leaves)
}}

fn subtree_folded_leaves<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    q1: &[F],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {{
    let leaf_base = (sid as usize) << SUBTREE_BITS;
    let mut leaves = Vec::with_capacity(SUBTREE_LEAVES);
    if leaf_base >= (1usize << 22) {{
        let zero_buf = [0u8; FOLDED_LEAF_BYTES];
        for k in 0..SUBTREE_LEAVES {{
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            leaves.push(private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt));
        }}
        return Ok(leaves);
    }}
    let start = leaf_base * 4;
    let part = domain.slice_block(start, start + 4 * SUBTREE_LEAVES);
    let word = part.evaluate(q1, 0)?;
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    for k in 0..SUBTREE_LEAVES {{
        for s in 0..4 {{
            buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * k + s].to_le_bytes());
        }}
        let salt = salt_at(hash, salt_seed, leaf_base + k);
        leaves.push(private_leaf_hash_with_digest(hash, 0x72, &buf, &salt));
    }}
    Ok(leaves)
}}

'''
    pr = pr[:c1_start] + new_commits + pr[c_end:]

    # Update multiproof generation at opening
    pr = rep_once(
        pr,
        r'''    let c_indices = distinct_sorted(&queries, false);
    let f_indices = distinct_sorted(&queries, true);
    for (tree, indices, cap) in [
        (&c1_tree, &c_indices, SLOT_NODES[0]),
        (&c2_tree, &c_indices, SLOT_NODES[1]),
        (&folded_tree, &f_indices, SLOT_NODES[2]),
    ] {
        let mp = tree.multiproof(indices).ok_or(Error::Merkle)?;
        let slot_bytes = cap * 32;
        if mp.len() > slot_bytes {
            return Err(Error::Merkle);
        }
        prefix.extend_from_slice(&mp);
        prefix.resize(prefix.len() + (slot_bytes - mp.len()), 0u8);
    }''',
        r'''    let c_indices = distinct_sorted(&queries, false);
    let f_indices = distinct_sorted(&queries, true);
    let mp_c1 = c1_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c1_leaves(hash, domain, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c1_tree);
    let mp_c2 = c2_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c2_leaves(hash, domain, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c2_tree);
    let mp_f = folded_tree
        .multiproof_recomputed(hash, &f_indices, |sid| {
            subtree_folded_leaves(hash, domain, &q1, &folded_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(folded_tree);
    for (mp, cap) in [
        (mp_c1, SLOT_NODES[0]),
        (mp_c2, SLOT_NODES[1]),
        (mp_f, SLOT_NODES[2]),
    ] {
        let slot_bytes = cap * 32;
        if mp.len() > slot_bytes {
            return Err(Error::Merkle);
        }
        prefix.extend_from_slice(&mp);
        prefix.resize(prefix.len() + (slot_bytes - mp.len()), 0u8);
    }''',
    )

    if profile:
        pr = rep_once(
            pr,
            "    let domain = EncodingDomainF5::new()?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_ENCODING_DOMAIN);\n"
            "    let domain = EncodingDomainF5::new()?;",
        )
        pr = rep_once(
            pr,
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_TRACE_AND_MASKS);\n"
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
        )
        pr = rep_once(
            pr,
            "    let c1_salt_seed =",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_SALTS_C1);\n    let c1_salt_seed =",
        )
        pr = rep_once(
            pr,
            "    let c1_tree = commit_c1_f5(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_C1_LDE);\n    let c1_tree = commit_c1_f5(",
        )
        pr = rep_once(
            pr,
            "    let h1_active = build_copy_helper_f5w24(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COPY_AND_C2_LDE);\n    let h1_active = build_copy_helper_f5w24(",
        )
        pr = rep_once(
            pr,
            "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_SUMCHECK);\n    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
        )
        pr = rep_once(
            pr,
            "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OOD_AND_FOLD0);\n    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
        )
        pr = rep_once(
            pr,
            "    let folded_tree = commit_folded_f5(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_FOLDED_LDE);\n    let folded_tree = commit_folded_f5(",
        )
        pr = rep_once(
            pr,
            "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_RANK_GUARDS);\n    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
        )
        pr = rep_once(
            pr,
            "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OPENING_AND_CERT);\n    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
        )
    return pr


BLOCK_DOMAIN_RS = r'''const STREAM_BLOCK: usize = 4096; // 4 subtrees of 1024 leaves; fits in L2 cache

/// Factored on-the-fly block domain (length `len`, a power of 2 >= 256).
/// Exploits `rev24(start + lo) = rev24(start) + rev24(lo)` so every block needs
/// only one CM31 exponentiation (`hi_pt`) and `len` CM31 multiplications, using
/// ~96 KiB for `len = 4096` instead of 256 MiB for all 2^24 fibres.
struct BlockDomainF5 {
    len: usize,
    lo_pts: Vec<aspis_core::field::CM31>,
    xy: Vec<Point<M31>>,
    levels: [Vec<M31>; 9],
}

impl BlockDomainF5 {
    fn new(len: usize) -> Result<Self, Error> {
        debug_assert!(len.is_power_of_two() && len >= 256);
        let g = aspis_core::field::CM31::new(M31(2), M31(1268011823));
        let mut lo_pts = Vec::with_capacity(len);
        for lo in 0..len {
            let r = (lo as u32).reverse_bits() as u64 >> 8;
            lo_pts.push(g.pow(16 + 64 * r));
        }
        let xy = filled(len, Point { x: M31::ZERO, y: M31::ZERO }).map_err(|_| Error::Allocation)?;
        let mut levels_vec = Vec::with_capacity(9);
        for d in 0..9usize {
            levels_vec.push(filled(len >> d, M31::ZERO).map_err(|_| Error::Allocation)?);
        }
        let levels: [Vec<M31>; 9] = levels_vec.try_into().map_err(|_| Error::Allocation)?;
        Ok(Self {
            len,
            lo_pts,
            xy,
            levels,
        })
    }

    fn fill_block(&mut self, start: usize) {
        debug_assert_eq!(start & (self.len - 1), 0);
        let g = aspis_core::field::CM31::new(M31(2), M31(1268011823));
        let r_start = (start as u32).reverse_bits() as u64 >> 8;
        let hi_pt = g.pow(64 * r_start);
        for lo in 0..self.len {
            let pt = self.lo_pts[lo].mul(hi_pt);
            self.xy[lo] = Point { x: pt.a, y: pt.b };
            self.levels[0][lo] = pt.a.mul(pt.a).double().sub(M31::ONE);
        }
        debug_assert_eq!(self.xy[0], domain::fibre_point(FibreIndex::new(start).unwrap()));
        debug_assert_eq!(
            self.xy[self.len - 1],
            domain::fibre_point(FibreIndex::new(start + self.len - 1).unwrap())
        );
        for d in 0..8usize {
            let (left, right) = self.levels.split_at_mut(d + 1);
            let prev = &left[d];
            let next = &mut right[0];
            for j in 0..next.len() {
                let v = prev[2 * j];
                next[j] = v.mul(v).double().sub(M31::ONE);
            }
        }
    }

    /// Zero-allocation iterative ping-pong butterfly for 256 M31 coefficients.
    /// Result is written into `buf_a` (even number of swaps: 8).
    fn eval_256_m31(&self, coeffs: &[M31; 256], buf_a: &mut [M31], buf_b: &mut [M31]) {
        let n = self.len;
        let m = n >> 8;
        for k in 0..256usize {
            let c = coeffs[(k as u8).reverse_bits() as usize];
            let base = k * m;
            buf_a[base..base + m].fill(c);
        }
        let mut src: &mut [M31] = buf_a;
        let mut dst: &mut [M31] = buf_b;
        for depth in (0..8usize).rev() {
            let num_groups = 1usize << depth;
            let chunk_len = n >> depth;
            let half_len = chunk_len >> 1;
            let lvl = &self.levels[depth];
            for g in 0..num_groups {
                let a = &src[(2 * g) * half_len..(2 * g + 1) * half_len];
                let b = &src[(2 * g + 1) * half_len..(2 * g + 2) * half_len];
                let out = &mut dst[g * chunk_len..(g + 1) * chunk_len];
                for j in 0..half_len {
                    let aj = a[j];
                    let bj = b[j];
                    out[2 * j] = aj.add(bj.mul(lvl[2 * j]));
                    out[2 * j + 1] = aj.add(bj.mul(lvl[2 * j + 1]));
                }
            }
            core::mem::swap(&mut src, &mut dst);
        }
    }

    /// Zero-allocation iterative ping-pong butterfly for 256 F coefficients using `mul_m31`.
    /// Result is written into `buf_a` (even number of swaps: 8).
    fn eval_256_f(&self, coeffs: &[F], buf_a: &mut [F], buf_b: &mut [F]) {
        debug_assert_eq!(coeffs.len(), 256);
        let n = self.len;
        let m = n >> 8;
        for k in 0..256usize {
            let c = coeffs[(k as u8).reverse_bits() as usize];
            let base = k * m;
            buf_a[base..base + m].fill(c);
        }
        let mut src: &mut [F] = buf_a;
        let mut dst: &mut [F] = buf_b;
        for depth in (0..8usize).rev() {
            let num_groups = 1usize << depth;
            let chunk_len = n >> depth;
            let half_len = chunk_len >> 1;
            let lvl = &self.levels[depth];
            for g in 0..num_groups {
                let a = &src[(2 * g) * half_len..(2 * g + 1) * half_len];
                let b = &src[(2 * g + 1) * half_len..(2 * g + 2) * half_len];
                let out = &mut dst[g * chunk_len..(g + 1) * chunk_len];
                for j in 0..half_len {
                    let aj = a[j];
                    let bj = b[j];
                    out[2 * j] = aj.add(bj.mul_m31(lvl[2 * j]));
                    out[2 * j + 1] = aj.add(bj.mul_m31(lvl[2 * j + 1]));
                }
            }
            core::mem::swap(&mut src, &mut dst);
        }
    }
}

/// Fast `phi_inverse` for F elements given M31 circle point `(x, y)` using `mul_m31`.
/// Matches `aspis_core::r0::fold::phi_inverse` identically.
#[inline(always)]
fn phi_inverse_f_m31(x: M31, y: M31, h: [F; 4]) -> [F; 4] {
    let [h0, h1, h2, h3] = h;
    let a = h1.mul_m31(y);
    let b = h2.mul_m31(x);
    let c = h3.mul_m31(x.mul(y));
    [
        h0.add(a).add(b).add(c),
        h0.sub(a).add(b).sub(c),
        h0.sub(a).sub(b).add(c),
        h0.add(a).sub(b).sub(c),
    ]
}
'''


def patch_stage3(pr: str, arity: int, profile: bool) -> str:
    pr = patch_stage2(pr, arity, profile=False)

    # Remove unused EncodingDomainF5 and replace with BlockDomainF5
    ed_start = pr.index("struct EncodingDomainF5 {")
    ed_end = pr.index("fn eval_q1_at(", ed_start)
    pr = pr[:ed_start] + BLOCK_DOMAIN_RS + "\n" + pr[ed_end:]

    # Replace commit_c1_f5 .. subtree_folded_leaves with streaming column-by-column implementations
    c1_start = pr.index("fn commit_c1_f5<H: Digest32>(")
    c_end = pr.index("fn open_fibre_f5(", c1_start)
    streaming_commits = f'''fn encode_c1_block_into<H: Digest32>(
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
) {{
    let n = dom.len;
    dom.fill_block(start);
    let mut c_m31 = [M31::ZERO; 256];
    for (col_idx, coeff) in base_coeffs.iter().enumerate() {{
        for s in 0..4 {{
            for j in 0..256 {{
                c_m31[j] = coeff[4 * j + s];
            }}
            dom.eval_256_m31(&c_m31, &mut ch_m31[s], scratch_m31);
        }}
        let col_off = 4 * col_idx;
        for u in 0..n {{
            let vals = phi_inverse(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch_m31[0][u], ch_m31[1][u], ch_m31[2][u], ch_m31[3][u]],
            );
            let base = u * C1_LEAF_BYTES + col_off;
            for s in 0..4 {{
                let off = base + s * C1_POINT_BYTES;
                leaf_bufs[off..off + 4].copy_from_slice(&vals[s].0.to_le_bytes());
            }}
        }}
    }}
    let mut c_f = [F::ZERO; 256];
    for s in 0..4 {{
        for j in 0..256 {{
            c_f[j] = d_coeffs[4 * j + s];
        }}
        dom.eval_256_f(&c_f, &mut ch_f[s], scratch_f);
    }}
    let d_off = 27 * 4;
    for u in 0..n {{
        let vals = phi_inverse_f_m31(
            dom.xy[u].x,
            dom.xy[u].y,
            [ch_f[0][u], ch_f[1][u], ch_f[2][u], ch_f[3][u]],
        );
        let base = u * C1_LEAF_BYTES + d_off;
        for s in 0..4 {{
            let off = base + s * C1_POINT_BYTES;
            leaf_bufs[off..off + 20].copy_from_slice(&vals[s].to_le_bytes());
        }}
    }}
    for u in 0..n {{
        let salt = salt_at(hash, salt_seed, start + u);
        let leaf = &leaf_bufs[u * C1_LEAF_BYTES..(u + 1) * C1_LEAF_BYTES];
        out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C1_TAG, leaf, &salt);
    }}
}}

fn commit_c1_f5<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {{
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = dom.len;
    let mut leaf_bufs = filled(n * C1_LEAF_BYTES, 0u8).map_err(|_| Error::Allocation)?;
    let mut ch_m31: [Vec<M31>; 4] = [
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
    ];
    let mut scratch_m31 = filled(n, M31::ZERO).map_err(|_| Error::Allocation)?;
    let mut ch_f: [Vec<F>; 4] = [
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
    ];
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut block_leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(n) {{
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
        for sub in 0..(n / SUBTREE_LEAVES) {{
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            top_leaves[(start + off) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }}
    }}
    drop(leaf_bufs);
    drop(ch_m31);
    drop(scratch_m31);
    drop(ch_f);
    drop(scratch_f);
    drop(block_leaves);
{maybe_prof(profile, 'PHASE_COMMIT_C1_TREE')}    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)
}}

fn encode_c2_block_into<H: Digest32>(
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
) {{
    let n = dom.len;
    dom.fill_block(start);
    let mut c_f = [F::ZERO; 256];
    for (col_off, coeffs) in [(0usize, h1_coeffs), (20usize, h2_coeffs)] {{
        for s in 0..4 {{
            for j in 0..256 {{
                c_f[j] = coeffs[4 * j + s];
            }}
            dom.eval_256_f(&c_f, &mut ch_f[s], scratch_f);
        }}
        for u in 0..n {{
            let vals = phi_inverse_f_m31(
                dom.xy[u].x,
                dom.xy[u].y,
                [ch_f[0][u], ch_f[1][u], ch_f[2][u], ch_f[3][u]],
            );
            let base = u * C2_LEAF_BYTES + col_off;
            for s in 0..4 {{
                let off = base + s * C2_POINT_BYTES;
                leaf_bufs[off..off + 20].copy_from_slice(&vals[s].to_le_bytes());
            }}
        }}
    }}
    for u in 0..n {{
        let salt = salt_at(hash, salt_seed, start + u);
        let leaf = &leaf_bufs[u * C2_LEAF_BYTES..(u + 1) * C2_LEAF_BYTES];
        out_leaves[u] = private_leaf_hash_with_digest(hash, merkle::C2_TAG, leaf, &salt);
    }}
}}

fn commit_c2_f5<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {{
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = dom.len;
    let mut leaf_bufs = filled(n * C2_LEAF_BYTES, 0u8).map_err(|_| Error::Allocation)?;
    let mut ch_f: [Vec<F>; 4] = [
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
    ];
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut block_leaves = filled(n, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(n) {{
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
        for sub in 0..(n / SUBTREE_LEAVES) {{
            let off = sub * SUBTREE_LEAVES;
            sub_buf.copy_from_slice(&block_leaves[off..off + SUBTREE_LEAVES]);
            top_leaves[(start + off) >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }}
    }}
    drop(leaf_bufs);
    drop(ch_f);
    drop(scratch_f);
    drop(block_leaves);
{maybe_prof(profile, 'PHASE_COMMIT_C2_TREE')}    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)
}}

fn commit_folded_f5<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    q1: &[F],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {{
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = dom.len; // 4096 fibres -> 1024 folded leaves = 1 subtree!
    let mut word = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(n) {{
        dom.fill_block(start);
        dom.eval_256_f(q1, &mut word, &mut scratch_f);
        let block_folded = n / 4;
        for sub in 0..(block_folded / SUBTREE_LEAVES) {{
            let sub_local = sub * SUBTREE_LEAVES;
            let leaf_base = (start / 4) + sub_local;
            for k in 0..SUBTREE_LEAVES {{
                let local_u = sub_local + k;
                let u = leaf_base + k;
                for s in 0..4 {{
                    buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
                }}
                let salt = salt_at(hash, salt_seed, u);
                sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salt);
            }}
            top_leaves[leaf_base >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }}
    }}
    drop(word);
    drop(scratch_f);
    let active_subtrees = (1usize << 22) >> SUBTREE_BITS;
    for sid in active_subtrees..TOP_LEAVES {{
        let leaf_base = sid << SUBTREE_BITS;
        for k in 0..SUBTREE_LEAVES {{
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt);
        }}
        top_leaves[sid] = reduce_subtree_root(hash, &mut sub_buf);
    }}
{maybe_prof(profile, 'PHASE_COMMIT_FOLDED_TREE')}    PrunedArityTree::from_top_leaves(hash, top_leaves).ok_or(Error::Allocation)
}}

fn subtree_c1_leaves<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    base_coeffs: &[[M31; 1024]; 27],
    d_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {{
    let n = SUBTREE_LEAVES;
    let start = (sid as usize) << SUBTREE_BITS;
    let mut leaf_bufs = filled(n * C1_LEAF_BYTES, 0u8).map_err(|_| Error::Allocation)?;
    let mut ch_m31: [Vec<M31>; 4] = [
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, M31::ZERO).map_err(|_| Error::Allocation)?,
    ];
    let mut scratch_m31 = filled(n, M31::ZERO).map_err(|_| Error::Allocation)?;
    let mut ch_f: [Vec<F>; 4] = [
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
    ];
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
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
        &mut leaves,
    );
    Ok(leaves)
}}

fn subtree_c2_leaves<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    h1_coeffs: &[F; 1024],
    h2_coeffs: &[F; 1024],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {{
    let n = SUBTREE_LEAVES;
    let start = (sid as usize) << SUBTREE_BITS;
    let mut leaf_bufs = filled(n * C2_LEAF_BYTES, 0u8).map_err(|_| Error::Allocation)?;
    let mut ch_f: [Vec<F>; 4] = [
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
        filled(n, F::ZERO).map_err(|_| Error::Allocation)?,
    ];
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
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
        &mut leaves,
    );
    Ok(leaves)
}}

fn subtree_folded_leaves<H: Digest32>(
    hash: H,
    dom4: &mut BlockDomainF5,
    q1: &[F],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {{
    let leaf_base = (sid as usize) << SUBTREE_BITS;
    let mut leaves = Vec::with_capacity(SUBTREE_LEAVES);
    if leaf_base >= (1usize << 22) {{
        let zero_buf = [0u8; FOLDED_LEAF_BYTES];
        for k in 0..SUBTREE_LEAVES {{
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            leaves.push(private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt));
        }}
        return Ok(leaves);
    }}
    let start = leaf_base * 4;
    let n = dom4.len; // 4096 = 4 * SUBTREE_LEAVES
    dom4.fill_block(start);
    let mut word = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    dom4.eval_256_f(q1, &mut word, &mut scratch_f);
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    for k in 0..SUBTREE_LEAVES {{
        for s in 0..4 {{
            buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * k + s].to_le_bytes());
        }}
        let salt = salt_at(hash, salt_seed, leaf_base + k);
        leaves.push(private_leaf_hash_with_digest(hash, 0x72, &buf, &salt));
    }}
    Ok(leaves)
}}

'''
    pr = pr[:c1_start] + streaming_commits + pr[c_end:]

    # Update prove_f5w24_attempt signature and domain creation
    pr = rep_once(
        pr,
        "    domain: &EncodingDomainF5,",
        "    dom4: &mut BlockDomainF5,\n    dom1: &mut BlockDomainF5,",
    )
    pr = rep_once(
        pr,
        "    let c1_tree = commit_c1_f5(hash, domain, &base_coeffs, &d_coeffs, &c1_salt_seed)?;",
        "    let c1_tree = commit_c1_f5(hash, dom4, &base_coeffs, &d_coeffs, &c1_salt_seed)?;",
    )
    pr = rep_once(
        pr,
        "    let c2_tree = commit_c2_f5(hash, domain, &h1_coeffs, &h2_coeffs, &c2_salt_seed)?;",
        "    let c2_tree = commit_c2_f5(hash, dom4, &h1_coeffs, &h2_coeffs, &c2_salt_seed)?;",
    )
    pr = rep_once(
        pr,
        "    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salt_seed)?;",
        "    let folded_tree = commit_folded_f5(hash, dom4, &q1, &folded_salt_seed)?;",
    )
    pr = rep_once(
        pr,
        "            subtree_c1_leaves(hash, domain, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)",
        "            subtree_c1_leaves(hash, dom1, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)",
    )
    pr = rep_once(
        pr,
        "            subtree_c2_leaves(hash, domain, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)",
        "            subtree_c2_leaves(hash, dom1, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)",
    )
    pr = rep_once(
        pr,
        "            subtree_folded_leaves(hash, domain, &q1, &folded_salt_seed, sid)",
        "            subtree_folded_leaves(hash, dom4, &q1, &folded_salt_seed, sid)",
    )
    pr = rep_once(
        pr,
        "    let domain = EncodingDomainF5::new()?;",
        "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;\n"
        "    let mut dom1 = BlockDomainF5::new(SUBTREE_LEAVES)?;",
    )
    pr = rep_once(
        pr,
        "        match prove_f5w24_attempt(public, trace, &domain, hash, raw_hash, &seed) {",
        "        match prove_f5w24_attempt(public, trace, &mut dom4, &mut dom1, hash, raw_hash, &seed) {",
    )

    if profile:
        pr = rep_once(
            pr,
            "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_ENCODING_DOMAIN);\n"
            "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;",
        )
        pr = rep_once(
            pr,
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_TRACE_AND_MASKS);\n"
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
        )
        pr = rep_once(
            pr,
            "    let c1_salt_seed =",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_SALTS_C1);\n    let c1_salt_seed =",
        )
        pr = rep_once(
            pr,
            "    let c1_tree = commit_c1_f5(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_C1_LDE);\n    let c1_tree = commit_c1_f5(",
        )
        pr = rep_once(
            pr,
            "    let h1_active = build_copy_helper_f5w24(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COPY_AND_C2_LDE);\n    let h1_active = build_copy_helper_f5w24(",
        )
        pr = rep_once(
            pr,
            "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_SUMCHECK);\n    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {",
        )
        pr = rep_once(
            pr,
            "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OOD_AND_FOLD0);\n    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {",
        )
        pr = rep_once(
            pr,
            "    let folded_tree = commit_folded_f5(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_FOLDED_LDE);\n    let folded_tree = commit_folded_f5(",
        )
        pr = rep_once(
            pr,
            "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_RANK_GUARDS);\n    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
        )
        pr = rep_once(
            pr,
            "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OPENING_AND_CERT);\n    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
        )
    return pr


COMPACT_SUMCHECK_RS = r'''struct ColumnsRef<'a> {
    base: &'a [[M31; 1024]; 27],
    h1: &'a [F; 1024],
    h2: &'a [F; 1024],
    d: &'a [F; 1024],
}

impl<'a> ColumnsRef<'a> {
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
    fn new(columns: &ColumnsRef<'_>) -> Self {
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
        let fold_one = |table: &[F], size: usize, ch: F| -> Vec<F> {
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
            let src = self.absorbed.as_deref().unwrap_or(&self.plain);
            Some(fold_one(src, self.size, abs_r))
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

fn carried_claims_f5(columns: &ColumnsRef<'_>, q: &[F; 10]) -> [F; COLS] {
    let mut trailing = 0usize;
    while trailing < 10 && (q[9 - trailing] == F::ZERO || q[9 - trailing] == F::ONE) {
        trailing += 1;
    }
    let prefix_len = 10 - trailing;
    let mut suffix = 0usize;
    for c in prefix_len..10 {
        suffix = (suffix << 1) | usize::from(q[c] == F::ONE);
    }
    let mut weights = Vec::with_capacity(1usize << prefix_len);
    weights.push(F::ONE);
    for c in 0..prefix_len {
        let mut next = Vec::with_capacity(2 * weights.len());
        for &w in &weights {
            let hi = w.mul(q[c]);
            next.push(w.sub(hi));
            next.push(hi);
        }
        weights = next;
    }
    core::array::from_fn(|lane| {
        let mut sum = F::ZERO;
        if lane < 27 {
            let col = &columns.base[lane];
            for (p, &w) in weights.iter().enumerate() {
                sum = sum.add(w.mul_m31(col[(p << trailing) | suffix]));
            }
        } else {
            let col = if lane == 27 {
                columns.h1
            } else if lane == 28 {
                columns.h2
            } else {
                columns.d
            };
            for (p, &w) in weights.iter().enumerate() {
                sum = sum.add(w.mul(col[(p << trailing) | suffix]));
            }
        }
        sum
    })
}

fn point_claims_f5(columns: &ColumnsRef<'_>, alpha: &[F; 10]) -> [[F; COLS]; 3] {
    let pts = [*alpha, successor_point_f(alpha), xor12_point_f(alpha)];
    core::array::from_fn(|k| carried_claims_f5(columns, &pts[k]))
}

fn prove_sumcheck_f5<H, C>(
    hash: H,
    state: &mut [u8; 32],
    bytes: &mut Vec<u8>,
    initial_claim: F,
    columns: &ColumnsRef<'_>,
    compose: &mut C,
) -> Result<([F; 10], F), Error>
where
    H: Digest32,
    C: FnMut(&[[F; COLS]; 3], &[F; 10]) -> Result<F, Error>,
{
    let mut tables = FoldedF5::new(columns);
    let mut line_plain = Vec::with_capacity(COLS * 512);
    let mut line_absorbed = Vec::with_capacity(COLS * 8);
    let mut point = [F::ZERO; 10];
    let mut running = initial_claim;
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
        let flip_here = round == 6 || round == 7;
        let distinct_absorbed = flip_here || tables.absorbed.is_some();
        let mut values = [F::ZERO; 28];
        for sample in 0..28u32 {
            point[round as usize] = F::from_m31(M31(sample));
            line_values_into_f5(&tables.plain, tables.size, sample, false, &mut line_plain);
            let absorbed_slice: &[F] = if distinct_absorbed {
                let src = tables.absorbed.as_deref().unwrap_or(&tables.plain);
                line_values_into_f5(src, tables.size, sample, flip_here, &mut line_absorbed);
                &line_absorbed
            } else {
                &line_plain
            };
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
                    gather_lane_claims_f5(absorbed_slice, half, assignment ^ flips),
                ];
                sum = sum.add(compose(&claims, &point)?);
            }
            values[sample as usize] = sum;
        }
        let poly = interpolate_28_f(&values);
        if boundary_sum_28_f(&poly) != running {
            return Err(Error::Semantic);
        }
        let mut payload = Vec::with_capacity(27 * F_BYTES);
        payload.extend_from_slice(&poly[0].to_le_bytes());
        for c in &poly[2..] {
            payload.extend_from_slice(&c.to_le_bytes());
        }
        let row = 17 + round as u8;
        let framed = encode_record_f5(row, &payload)?;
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
    Ok((point, running))
}'''


def patch_stage4(pr: str, arity: int, profile: bool) -> str:
    pr = patch_stage3(pr, arity, profile=False)

    # Ensure alloc::boxed::Box is imported
    pr = rep_once(
        pr,
        "use alloc::{vec, vec::Vec};",
        "use alloc::{boxed::Box, vec, vec::Vec};",
    )

    # Replace FoldedF5..prove_sumcheck_f5 with zero-clone, M31-native, scratch-reusing version
    sc_start = pr.index("struct FoldedF5 {")
    sc_end = pr.index("\n\nfn round_poly_f5(", sc_start)
    pr = pr[:sc_start] + COMPACT_SUMCHECK_RS + pr[sc_end:]

    # Box fixed arrays in prove_f5w24_attempt (fixes default 1 MiB wasm32 stack overflow!)
    # and keep base_coeffs as M31 (u32) throughout OOD, extras, and gamma batching (no all_coeffs [[F; 1024]; 30]).
    pr = rep_once(
        pr,
        r'''    let mut noised = trace.clone();
    apply_hiding_noise_24(&mut noised, raw_hash, &private_trace_seed);
    let masks = ACTIVE_ROW_MASKS_24;

    let d_rows = derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks);
    let h1_pad_rows = derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H1-PAD", &private_col_seed, &ctx_bytes, &masks);
    let h2_pad_rows = derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H2-PAD", &private_col_seed, &ctx_bytes, &masks);

    let base_rows: [[M31; 1024]; 27] = core::array::from_fn(|i| noised.base_column_array(i));
    let base_coeffs: [[M31; 1024]; 27] =
        core::array::from_fn(|i| Variant::S2.coefficients(&base_rows[i]));
    let d_coeffs = Variant::S2.coefficients(&d_rows);''',
        r'''    let mut noised = Box::new(trace.clone());
    apply_hiding_noise_24(&mut noised, raw_hash, &private_trace_seed);
    let masks = ACTIVE_ROW_MASKS_24;

    let d_rows = Box::new(derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks));
    let h1_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H1-PAD", &private_col_seed, &ctx_bytes, &masks));
    let h2_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H2-PAD", &private_col_seed, &ctx_bytes, &masks));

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
    let d_coeffs = Box::new(Variant::S2.coefficients(&d_rows));''',
    )

    pr = rep_once(
        pr,
        r'''    let h1_active = build_copy_helper_f5w24(
        &noised.state,
        public.transition.live_snapshot.next_pair_index,
        variant24,
        wide[13],
        wide[14],
    );
    let h2_active = build_copy_helper_f5w24(
        &noised.state,
        public.transition.live_snapshot.next_pair_index,
        variant24,
        wide[15],
        wide[16],
    );
    let h1_rows: [F; 1024] = core::array::from_fn(|r| h1_active[r].add(h1_pad_rows[r]));
    let h2_rows: [F; 1024] = core::array::from_fn(|r| h2_active[r].add(h2_pad_rows[r]));
    let h1_coeffs = Variant::S2.coefficients(&h1_rows);
    let h2_coeffs = Variant::S2.coefficients(&h2_rows);
    drop(noised);''',
        r'''    let h1_rows = {
        let h1_active = build_copy_helper_f5w24(
            &noised.state,
            public.transition.live_snapshot.next_pair_index,
            variant24,
            wide[13],
            wide[14],
        );
        let mut out = Box::new([F::ZERO; 1024]);
        for r in 0..1024 {
            out[r] = h1_active[r].add(h1_pad_rows[r]);
        }
        out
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
        let mut out = Box::new([F::ZERO; 1024]);
        for r in 0..1024 {
            out[r] = h2_active[r].add(h2_pad_rows[r]);
        }
        out
    };
    drop(h2_pad_rows);
    drop(noised);
    let h1_coeffs = Box::new(Variant::S2.coefficients(&h1_rows));
    let h2_coeffs = Box::new(Variant::S2.coefficients(&h2_rows));''',
    )

    pr = rep_once(
        pr,
        r'''    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {
        if l < 27 {
            base_rows[l].iter().map(|&v| F::from_m31(v)).collect()
        } else if l == 27 {
            h1_rows.to_vec()
        } else if l == 28 {
            h2_rows.to_vec()
        } else {
            d_rows.to_vec()
        }
    });''',
        r'''    let columns_ref = ColumnsRef {
        base: &base_rows,
        h1: &h1_rows,
        h2: &h2_rows,
        d: &d_rows,
    };''',
    )

    pr = rep_once(
        pr,
        "        &columns_rows,",
        "        &columns_ref,",
    )
    pr = rep_once(
        pr,
        "    let claims = point_claims_f5(&columns_rows, &alpha);\n    drop(columns_rows);",
        "    let claims = point_claims_f5(&columns_ref, &alpha);\n"
        "    drop(base_rows);\n"
        "    drop(h1_rows);\n"
        "    drop(h2_rows);\n"
        "    drop(d_rows);",
    )

    # Replace all_coeffs + extras + eval_at_ood + q with direct M31 u32 + F evaluation (saves 614 KiB stack!)
    pr = rep_once(
        pr,
        r'''    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {
        if l < 27 {
            core::array::from_fn(|j| F::from_m31(base_coeffs[l][j]))
        } else if l == 27 {
            h1_coeffs
        } else if l == 28 {
            h2_coeffs
        } else {
            d_coeffs
        }
    });

    let extras: [F; COLS] = core::array::from_fn(|l| {
        let coeff = &all_coeffs[l];
        let mut sum = F::ZERO;
        for i in 0..10 {
            let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
            for j in 0..28 {
                let k = start + j + 2 * (j / 14);
                sum = sum.add(alpha[i].pow(j as u64).mul(coeff[k]));
            }
        }
        sum
    });
    debug_assert_eq!(mask_at(&alpha), extras[29]);

    let mut payload25 = Vec::with_capacity(4 * COLS * F_BYTES);
    for c_row in &claims {
        for v in c_row {
            payload25.extend_from_slice(&v.to_le_bytes());
        }
    }
    for v in &extras {
        payload25.extend_from_slice(&v.to_le_bytes());
    }
    let rec27 = encode_record_f5(27, &payload25)?;
    let (z0, state1) = sample_ood_f_one(state, 27, &rec27, hash).ok_or(Error::Rejected)?;
    sem_bytes.extend_from_slice(&rec27);

    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {
        let p = Point { x: pt.x, y: pt.y };
        core::array::from_fn(|l| eval_message(&all_coeffs[l], p))
    };
    let ep0 = eval_at_ood(z0);
    let rec28 = encode_record_f5(28, &encode_f_slice(&ep0))?;
    let (z1, state2) = sample_ood_f_one(state1, 28, &rec28, hash).ok_or(Error::Rejected)?;
    if z0 == z1 {
        return Err(Error::Rejected);
    }
    sem_bytes.extend_from_slice(&rec28);

    let ep1 = eval_at_ood(z1);
    let rec29 = encode_record_f5(29, &encode_f_slice(&ep1))?;
    let (z2, state3) = sample_ood_f_one(state2, 29, &rec29, hash).ok_or(Error::Rejected)?;
    if z2 == z0 || z2 == z1 {
        return Err(Error::Rejected);
    }
    sem_bytes.extend_from_slice(&rec29);
    debug_assert_eq!(sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);

    let y2 = eval_at_ood(z2);
    let y1_bytes = encode_f_slice(&y2);

    let mut t = TranscriptF5::new(hash, state3, Variant::S2);
    let gamma = t.scalar_f(30, &y1_bytes, true);
    let gp = powers_f::<COLS>(gamma);

    let mut q = vec![F::ZERO; 1024];
    for j in 0..1024 {
        let mut acc = all_coeffs[0][j];
        for l in 1..COLS {
            acc = acc.add(gp[l].mul(all_coeffs[l][j]));
        }
        q[j] = acc;
    }''',
        r'''    let mut alpha_pows = [[F::ZERO; 28]; 10];
    for i in 0..10 {
        let mut p = F::ONE;
        for j in 0..28 {
            alpha_pows[i][j] = p;
            p = p.mul(alpha[i]);
        }
    }
    let extras: [F; COLS] = core::array::from_fn(|l| {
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
            let coeff: &[F; 1024] = if l == 27 {
                &h1_coeffs
            } else if l == 28 {
                &h2_coeffs
            } else {
                &d_coeffs
            };
            for i in 0..10 {
                let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
                for j in 0..28 {
                    let k = start + j + 2 * (j / 14);
                    sum = sum.add(alpha_pows[i][j].mul(coeff[k]));
                }
            }
        }
        sum
    });
    debug_assert_eq!(mask_at(&alpha), extras[29]);

    let mut payload25 = Vec::with_capacity(4 * COLS * F_BYTES);
    for c_row in &claims {
        for v in c_row {
            payload25.extend_from_slice(&v.to_le_bytes());
        }
    }
    for v in &extras {
        payload25.extend_from_slice(&v.to_le_bytes());
    }
    let rec27 = encode_record_f5(27, &payload25)?;
    let (z0, state1) = sample_ood_f_one(state, 27, &rec27, hash).ok_or(Error::Rejected)?;
    sem_bytes.extend_from_slice(&rec27);

    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {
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
        core::array::from_fn(|l| {
            let mut p0 = F::ZERO;
            let mut p1 = F::ZERO;
            if l < 27 {
                let col = &base_coeffs[l];
                for k in 0..512 {
                    p0 = p0.add(basis[k].mul_m31(col[2 * k]));
                    p1 = p1.add(basis[k].mul_m31(col[2 * k + 1]));
                }
            } else {
                let col: &[F; 1024] = if l == 27 {
                    &h1_coeffs
                } else if l == 28 {
                    &h2_coeffs
                } else {
                    &d_coeffs
                };
                for k in 0..512 {
                    p0 = p0.add(col[2 * k].mul(basis[k]));
                    p1 = p1.add(col[2 * k + 1].mul(basis[k]));
                }
            }
            p0.add(pt.y.mul(p1))
        })
    };
    let ep0 = eval_at_ood(z0);
    let rec28 = encode_record_f5(28, &encode_f_slice(&ep0))?;
    let (z1, state2) = sample_ood_f_one(state1, 28, &rec28, hash).ok_or(Error::Rejected)?;
    if z0 == z1 {
        return Err(Error::Rejected);
    }
    sem_bytes.extend_from_slice(&rec28);

    let ep1 = eval_at_ood(z1);
    let rec29 = encode_record_f5(29, &encode_f_slice(&ep1))?;
    let (z2, state3) = sample_ood_f_one(state2, 29, &rec29, hash).ok_or(Error::Rejected)?;
    if z2 == z0 || z2 == z1 {
        return Err(Error::Rejected);
    }
    sem_bytes.extend_from_slice(&rec29);
    debug_assert_eq!(sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);

    let y2 = eval_at_ood(z2);
    let y1_bytes = encode_f_slice(&y2);

    let mut t = TranscriptF5::new(hash, state3, Variant::S2);
    let gamma = t.scalar_f(30, &y1_bytes, true);
    let gp = powers_f::<COLS>(gamma);

    let mut q = vec![F::ZERO; 1024];
    for j in 0..1024 {
        let mut acc = F::from_m31(base_coeffs[0][j]);
        for l in 1..27 {
            acc = acc.add(gp[l].mul_m31(base_coeffs[l][j]));
        }
        acc = acc.add(gp[27].mul(h1_coeffs[j]));
        acc = acc.add(gp[28].mul(h2_coeffs[j]));
        acc = acc.add(gp[29].mul(d_coeffs[j]));
        q[j] = acc;
    }''',
    )

    # Free q and w1 as soon as folded_tree + c1 are computed (before rank_guards)
    pr = rep_once(
        pr,
        "    let c1 = round_poly_f5(&q1, &w1);",
        "    drop(q);\n    let c1 = round_poly_f5(&q1, &w1);\n    drop(w1);",
    )

    if profile:
        pr = rep_once(
            pr,
            "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_ENCODING_DOMAIN);\n"
            "    let mut dom4 = BlockDomainF5::new(STREAM_BLOCK)?;",
        )
        pr = rep_once(
            pr,
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_TRACE_AND_MASKS);\n"
            "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
        )
        pr = rep_once(
            pr,
            "    let c1_salt_seed =",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_SALTS_C1);\n    let c1_salt_seed =",
        )
        pr = rep_once(
            pr,
            "    let c1_tree = commit_c1_f5(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_C1_LDE);\n    let c1_tree = commit_c1_f5(",
        )
        pr = rep_once(
            pr,
            "    let h1_rows = {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COPY_AND_C2_LDE);\n    let h1_rows = {",
        )
        pr = rep_once(
            pr,
            "    let columns_ref = ColumnsRef {",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_SUMCHECK);\n    let columns_ref = ColumnsRef {",
        )
        pr = rep_once(
            pr,
            "    let mut alpha_pows = [[F::ZERO; 28]; 10];",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OOD_AND_FOLD0);\n    let mut alpha_pows = [[F::ZERO; 28]; 10];",
        )
        pr = rep_once(
            pr,
            "    let folded_tree = commit_folded_f5(",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_COMMIT_FOLDED_LDE);\n    let folded_tree = commit_folded_f5(",
        )
        pr = rep_once(
            pr,
            "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_RANK_GUARDS);\n    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);",
        )
        pr = rep_once(
            pr,
            "    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
            "    crate::ram_prof::enter(crate::ram_prof::PHASE_OPENING_AND_CERT);\n    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);",
        )
    return pr


FLAT_RANKS_JOINT_RS = r'''fn eliminate_groups_flat_f5(
    m: &mut [F],
    rows: usize,
    cols: usize,
    classes: &[u8],
    num_groups: usize,
) -> Vec<usize> {
    let mut rank = 0usize;
    let mut out = vec![0usize; num_groups];
    let mut nonzero_cols = Vec::with_capacity(cols);
    for group in 0..num_groups {
        for j in 0..cols {
            if classes[j] as usize != group {
                continue;
            }
            let Some(i) = (rank..rows).find(|&i| m[i * cols + j] != F::ZERO) else {
                continue;
            };
            if i != rank {
                let r_off = rank * cols;
                let i_off = i * cols;
                for k in 0..cols {
                    m.swap(r_off + k, i_off + k);
                }
            }
            let (top, rest) = m.split_at_mut((rank + 1) * cols);
            let p = &mut top[rank * cols..(rank + 1) * cols];
            let inv = p[j].try_inv().unwrap();
            nonzero_cols.clear();
            for k in 0..cols {
                if p[k] != F::ZERO {
                    p[k] = p[k].mul(inv);
                    nonzero_cols.push(k);
                }
            }
            for row in rest.chunks_exact_mut(cols) {
                let x = row[j];
                if x == F::ZERO {
                    continue;
                }
                for &k in &nonzero_cols {
                    row[k] = row[k].sub(x.mul(p[k]));
                }
            }
            rank += 1;
        }
        out[group] = rank;
    }
    out
}

/// Joint (H1, H2, D) F-linear opening-map rank on spare S, selected D mask H_sel (280),
/// and active H1/H2 copy rows (414). Single flat 374 x 3072 Vec<F> (21.91 MiB, zero clones).
pub fn ranks_joint_f5(
    w: &PointWeightsF5W24,
    weights: &[F],
    gamma: F,
    alpha: [F; 2],
    queries: &[u32],
) -> [usize; 3] {
    let active = |j: usize| w.raw(0, j) == F::ZERO;
    assert_eq!(queries.len(), 17);
    assert_eq!((0..1024).filter(|&j| active(j)).count(), 207);
    assert_eq!((0..1024).filter(|&j| selected(j)).count(), 280);
    assert!((0..1024).all(|j| !selected(j) || !active(j)));

    const ROWS: usize = 374;
    const NCOLS: usize = 3072;
    let mut m = vec![F::ZERO; ROWS * NCOLS];
    let mut row_idx = 0usize;
    let g2 = gamma.square();

    fn push_indiv(m: &mut [F], row_idx: &mut usize, buf: &[F; 1024]) {
        m[*row_idx * NCOLS..*row_idx * NCOLS + 1024].copy_from_slice(buf);
        *row_idx += 1;
        m[*row_idx * NCOLS + 1024..*row_idx * NCOLS + 2048].copy_from_slice(buf);
        *row_idx += 1;
        m[*row_idx * NCOLS + 2048..*row_idx * NCOLS + 3072].copy_from_slice(buf);
        *row_idx += 1;
    }
    fn push_batch(m: &mut [F], row_idx: &mut usize, buf: &[F; 1024], gamma: F, g2: F) {
        let base = *row_idx * NCOLS;
        for j in 0..1024 {
            let x = buf[j];
            if x != F::ZERO {
                m[base + j] = x;
                m[base + 1024 + j] = x.mul(gamma);
                m[base + 2048 + j] = x.mul(g2);
            }
        }
        *row_idx += 1;
    }

    let mut buf = [F::ZERO; 1024];
    let a = powers_f::<4>(alpha[0]);
    let b = powers_f::<4>(alpha[1]);

    // 1. 8 individual point-weight rows (24 rows in m)
    for k in 0..8 {
        for j in 0..1024 {
            buf[j] = w.raw(k, j);
        }
        push_indiv(&mut m, &mut row_idx, &buf);
    }
    // 2. 68 individual query fibre rows (204 rows in m)
    for &u in queries {
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            buf.fill(F::ZERO);
            for j in 0..256 {
                buf[4 * j + s] = F::from_m31(base[j]);
            }
            push_indiv(&mut m, &mut row_idx, &buf);
        }
    }
    // 3. 64 batched final-message rows
    for block in 0..64 {
        buf.fill(F::ZERO);
        for s in 0..16 {
            buf[16 * block + s] = a[s % 4].mul(b[s / 4]);
        }
        push_batch(&mut m, &mut row_idx, &buf, gamma, g2);
    }
    // 4. 68 batched folded-query rows
    for &u in queries {
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            buf.fill(F::ZERO);
            for j in 0..64 {
                for t in 0..4 {
                    buf[16 * j + 4 * s + t] = a[t].mul_m31(base[4 * j]);
                }
            }
            push_batch(&mut m, &mut row_idx, &buf, gamma, g2);
        }
    }
    // 5. 14 batched fold-relation rows
    let next = fold_f5(weights, alpha[0], true);
    for r in 0..7 {
        buf.fill(F::ZERO);
        for j in 0..1024 {
            for t in 0..4 {
                if j % 4 + PERM[t] == r {
                    buf[j] = weights[j / 4 * 4 + t];
                }
            }
        }
        push_batch(&mut m, &mut row_idx, &buf, gamma, g2);
        buf.fill(F::ZERO);
        for j in 0..1024 {
            for t in 0..4 {
                if j / 4 % 4 + PERM[t] == r {
                    buf[j] = a[j % 4].mul(next[j / 16 * 4 + t]);
                }
            }
        }
        push_batch(&mut m, &mut row_idx, &buf, gamma, g2);
    }
    assert_eq!(row_idx, ROWS);

    let classes: Vec<u8> = (0..NCOLS)
        .map(|j| {
            if j < 2048 {
                if active(j % 1024) { 2 } else { 0 }
            } else if selected(j - 2048) {
                1
            } else {
                0
            }
        })
        .collect();
    let res = eliminate_groups_flat_f5(&mut m, ROWS, NCOLS, &classes, 3);
    [res[0], res[1], res[2]]
}'''


def patch_stage5_rank(probe_src: Path) -> None:
    rk_path = probe_src / "f5w24_rank.rs"
    rk = rk_path.read_text()
    start = rk.index("/// Joint (H, D) F-linear opening-map rank")
    end = rk.index("\n\n/// Separate single-column F-linear opening-map ranks", start)
    rk = rk[:start] + FLAT_RANKS_JOINT_RS + rk[end:]
    rk_path.write_text(rk)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", type=int, required=True, choices=[1, 2, 3, 4, 5])
    ap.add_argument("--profile", action="store_true")
    args = ap.parse_args()

    probe_src = Path("crates/aspis-r1-cost-probe/src")
    arity = detect_arity(probe_src)
    if args.profile:
        install_ram_prof(probe_src)

    pr_path = probe_src / "f5w24_prover.rs"
    pr = pr_path.read_text()
    if args.stage == 1:
        pr = patch_stage1(pr, args.profile)
    elif args.stage == 2:
        pr = patch_stage2(pr, arity, args.profile)
    elif args.stage == 3:
        pr = patch_stage3(pr, arity, args.profile)
    elif args.stage in (4, 5):
        pr = patch_stage4(pr, arity, args.profile)
    pr_path.write_text(pr)

    if args.stage == 5:
        patch_stage5_rank(probe_src)

    print(
        f"Applied ram_reduce.py (arity={arity}, stage={args.stage}, profile={args.profile})."
    )


if __name__ == "__main__":
    main()
