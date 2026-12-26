#!/usr/bin/env python3
"""Parameterized smaller-domain overlay on top of binary G-aff opt7 (`prepare_bincu.sh <dir> opt7`).

Scales the Circle STARK leaf domain from 2^24 to N = 2^b (n0 = 4N = 2^(b+2),
rate rho = 1024 / (4N) = 2^(8 - b)) and query count from 17 to q, preserving
every protocol invariant, every hardened adapter/pool settlement check, and
every bincu opt1..opt7 SBF v3 optimisation.

Usage:
    python3 docs/v2-128/domain2_scale.py <workspace_root> <log2_n> <queries>
Example:
    python3 docs/v2-128/domain2_scale.py . 22 19
    python3 docs/v2-128/domain2_scale.py . 21 21
    python3 docs/v2-128/domain2_scale.py . 20 23
"""

from pathlib import Path
import re
import sys

P = (1 << 31) - 1
G_GEN = (2, 1268011823)


def rep_once(s: str, old: str, new: str, label: str = "") -> str:
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


def cm31_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (
        (x[0] * y[0] - x[1] * y[1]) % P,
        (x[0] * y[1] + x[1] * y[0]) % P,
    )


def cm31_pow(base: tuple[int, int], exp: int) -> tuple[int, int]:
    res = (1, 0)
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = cm31_mul(res, b)
        b = cm31_mul(b, b)
        e >>= 1
    return res


def bitrev(x: int, width: int) -> int:
    r = 0
    for _ in range(width):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


def exact_binary_slot_nodes(levels: int, q: int, active_bits: int) -> int:
    sibs = 2 - q
    for k in range(1, levels):
        sibs += min(q, 1 << max(0, active_bits - k))
    return sibs


def build_fast_domain_rs(b: int) -> str:
    b_lo = (b + 1) // 2
    b_hi = b - b_lo
    n_lo = 1 << b_lo
    n_hi = 1 << b_hi
    mask_lo = n_lo - 1
    coset = 1 << (28 - b)
    step = 4 * coset

    table_a = [cm31_pow(G_GEN, coset + step * (bitrev(lo, b_lo) << b_hi)) for lo in range(n_lo)]
    table_b = [cm31_pow(G_GEN, step * bitrev(hi, b_hi)) for hi in range(n_hi)]

    def fmt_table(name: str, rows: list[tuple[int, int]]) -> str:
        items = ", ".join(f"({x}, {y})" for x, y in rows)
        return f"const {name}: [(u32, u32); {len(rows)}] = [{items}];\n"

    return (
        f"//! Exact, factored evaluation of the checked 2^{b}-fibre circle domain.\n"
        f"//!\n"
        f"//! Splits u = (hi << {b_lo}) + lo so rev{b}(u) = (rev{b_lo}(lo) << {b_hi}) + rev{b_hi}(hi)\n"
        f"//! and g^({coset} + {step}*rev{b}(u)) = TABLE_A[lo] * TABLE_B[hi].\n\n"
        "use aspis_core::field::{CM31, M31};\n"
        "use aspis_core::r0::domain::{FibreIndex, Point};\n\n"
        + fmt_table("TABLE_A", table_a)
        + fmt_table("TABLE_B", table_b)
        + "\n"
        "#[inline]\n"
        "fn table_value(value: (u32, u32)) -> CM31 {\n"
        "    CM31::new(M31(value.0), M31(value.1))\n"
        "}\n\n"
        "/// Return exactly the core R0 fibre point for this checked index.\n"
        "#[inline]\n"
        "pub fn fibre_point(u: FibreIndex) -> Point<M31> {\n"
        "    let index = u.get();\n"
        f"    let left = table_value(TABLE_A[index & {mask_lo}]);\n"
        f"    let right = table_value(TABLE_B[index >> {b_lo}u32]);\n"
        "    let point = left.mul(right);\n"
        "    Point {\n"
        "        x: point.a,\n"
        "        y: point.b,\n"
        "    }\n"
        "}\n\n"
        "/// Return the R0 line node `2*x^2 - 1` for this checked fibre index.\n"
        "#[inline]\n"
        "pub fn line_node(u: FibreIndex) -> M31 {\n"
        "    let x = fibre_point(u).x;\n"
        "    let square = x.mul(x);\n"
        "    square.double().sub(M31::ONE)\n"
        "}\n"
    )


def patch_all(root: Path, b: int, q: int) -> None:
    assert 16 <= b <= 24, f"unsupported log2_n={b}"
    assert 1 <= q <= 40, f"unsupported queries={q}"

    rev_shift = 32 - b
    coset = 1 << (28 - b)
    step = 4 * coset
    sc = exact_binary_slot_nodes(b, q, b)
    sf = exact_binary_slot_nodes(b, q, b - 2)
    fixed_bytes = 16 + 8024 + 1800 + 40 + 240 + 32 + 240 + 2560 + 480
    proof_bytes = fixed_bytes + q * (928 + 20) + 32 * (2 * sc + sf)
    domain_tag = f"v2-f5h-a2t-gaff-b{b}-q{q}"
    assert len(domain_tag) == 23, f"expected 23-byte DOMAIN_TAG, got {len(domain_tag)}"

    # 1. crates/aspis-core/src/r0/mod.rs
    p = root / "crates/aspis-core/src/r0/mod.rs"
    s = p.read_text()
    s = rep_once(s, "pub const WORD_LEN: usize = 1 << 26;", f"pub const WORD_LEN: usize = 1 << {b + 2};", "r0/mod WORD_LEN")
    s = rep_once(s, "pub const FIBRE_COUNT: usize = 1 << 24;", f"pub const FIBRE_COUNT: usize = 1 << {b};", "r0/mod FIBRE_COUNT")
    p.write_text(s)

    # 2. crates/aspis-core/src/r0/domain.rs
    p = root / "crates/aspis-core/src/r0/domain.rs"
    s = p.read_text()
    s = rep_once(
        s,
        "    (u.0 as u32).reverse_bits() as usize >> 8u32",
        f"    (u.0 as u32).reverse_bits() as usize >> {rev_shift}u32",
        "r0/domain rev18",
    )
    s = rep_once(
        s,
        "    let value = g.pow(16 + 64 * rev18(u) as u64);",
        f"    let value = g.pow({coset} + {step} * rev18(u) as u64);",
        "r0/domain fibre_point",
    )
    p.write_text(s)

    # 3. crates/aspis-r1-cost-probe/src/fast_domain.rs
    p = root / "crates/aspis-r1-cost-probe/src/fast_domain.rs"
    p.write_text(build_fast_domain_rs(b))

    # 4. crates/aspis-r1-cost-probe/src/f5w24_format.rs
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_format.rs"
    s = p.read_text()
    s = rep_once(s, "pub const QUERIES: usize = 17;", f"pub const QUERIES: usize = {q};", "format QUERIES")
    s = rep_once(s, "pub const TREE_LEVELS: usize = 24;", f"pub const TREE_LEVELS: usize = {b};", "format TREE_LEVELS")
    s = rep_once(
        s,
        'pub const DOMAIN_TAG: &[u8] = b"v2-quintic-f5h-a2t-gaff";',
        f'pub const DOMAIN_TAG: &[u8] = b"{domain_tag}";',
        "format DOMAIN_TAG",
    )
    s = rep_once(
        s,
        "pub const SLOT_NODES: [usize; 3] = [338, 338, 306];",
        f"pub const SLOT_NODES: [usize; 3] = [{sc}, {sc}, {sf}];",
        "format SLOT_NODES",
    )
    s = rep_once(
        s,
        "const _: () = assert!(PROOF_BYTES == 60_972);",
        f"const _: () = assert!(PROOF_BYTES == {proof_bytes});",
        "format PROOF_BYTES assert",
    )
    p.write_text(s)

    # 7. crates/aspis-r1-cost-probe/src/f5w24_verify.rs
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_verify.rs"
    s = p.read_text()
    # Import QUERIES and TREE_LEVELS in f5w24_verify.rs
    s = rep_once(
        s,
        "    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FINAL, OFF_FOLDED_ROOT,",
        "    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FINAL, OFF_FOLDED_ROOT, QUERIES, TREE_LEVELS,",
        "verify imports",
    )
    s = rep_once(
        s,
        "    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; 17], Error> {\n"
        "        self.absorb(row, payload);\n"
        "        let mut accepted = [0u32; 17];",
        "    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; QUERIES], Error> {\n"
        "        self.absorb(row, payload);\n"
        "        let mut accepted = [0u32; QUERIES];",
        "verify queries fn",
    )
    s = rep_once(
        s,
        "                if accepted_len == 17 || draws == 64 {",
        "                if accepted_len == QUERIES || draws == 64 {",
        "verify queries limit",
    )
    s = rep_once(
        s,
        "                    & ((1u32 << 24) - 1);",
        "                    & ((1u32 << TREE_LEVELS) - 1);",
        "verify queries mask",
    )
    s = rep_once(
        s,
        "        if accepted_len == 17 {",
        "        if accepted_len == QUERIES {",
        "verify queries finish",
    )
    s = rep_once(
        s,
        "    pub queries: [u32; 17],",
        "    pub queries: [u32; QUERIES],",
        "verify PreparedF5W24 queries",
    )
    p.write_text(s)

    # 8. crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    s = p.read_text()
    s = rep_once(
        s,
        "    OFF_ROUND1, OPENING_BYTES, QUERIES,",
        "    OFF_ROUND1, OPENING_BYTES, QUERIES, TREE_LEVELS,",
        "one_tx import TREE_LEVELS",
    )
    s = rep_once(
        s,
        "    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << 24) {",
        "    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << TREE_LEVELS) {",
        "one_tx single bound",
    )
    s = rep_once(
        s,
        "    let mut level = 0usize;\n"
        "    while level < 24 {\n"
        "        let (src, dst): (&[PrefixedNode; QUERIES], &mut [PrefixedNode; QUERIES]) =",
        "    let mut level = 0usize;\n"
        "    while level < TREE_LEVELS {\n"
        "        let (src, dst): (&[PrefixedNode; QUERIES], &mut [PrefixedNode; QUERIES]) =",
        "one_tx single loop",
    )
    s = rep_once(
        s,
        "    if n != 1 || ix[0] != 0 || &buf_a[0].0[8..40] != root {\n"
        "        return Err(Error::Merkle);\n"
        "    }",
        "    if (TREE_LEVELS & 1) == 1 {\n"
        "        buf_a[0].0[8..40].copy_from_slice(&buf_b[0].0[8..40]);\n"
        "    }\n"
        "    if n != 1 || ix[0] != 0 || &buf_a[0].0[8..40] != root {\n"
        "        return Err(Error::Merkle);\n"
        "    }",
        "one_tx single odd root",
    )
    s = rep_once(
        s,
        "    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << 24) || nodes0.len() != nodes1.len() {",
        "    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << TREE_LEVELS) || nodes0.len() != nodes1.len() {",
        "one_tx pair bound",
    )
    s = rep_once(
        s,
        "    let mut level = 0usize;\n"
        "    while level < 24 {\n"
        "        let (src0, dst0, src1, dst1):",
        "    let mut level = 0usize;\n"
        "    while level < TREE_LEVELS {\n"
        "        let (src0, dst0, src1, dst1):",
        "one_tx pair loop",
    )
    s = rep_once(
        s,
        "    if n != 1 || ix[0] != 0 || &buf_a0[0].0[8..40] != root0 || &buf_a1[0].0[8..40] != root1 {\n"
        "        return Err(Error::Merkle);\n"
        "    }",
        "    let (got0, got1) = if (TREE_LEVELS & 1) == 0 {\n"
        "        (&buf_a0[0].0[8..40], &buf_a1[0].0[8..40])\n"
        "    } else {\n"
        "        (&buf_b0[0].0[8..40], &buf_b1[0].0[8..40])\n"
        "    };\n"
        "    if n != 1 || ix[0] != 0 || got0 != root0 || got1 != root1 {\n"
        "        return Err(Error::Merkle);\n"
        "    }",
        "one_tx pair odd root",
    )
    # Parameterize the 3-unrolled query accumulation loop in lane_vals_f for arbitrary QUERIES
    s = rep_once(
        s,
        "        let mut idx = 0usize;\n"
        "        while idx < 15 {\n",
        "        let mut idx = 0usize;\n"
        "        while idx + 3 <= QUERIES {\n",
        "one_tx lane_vals_f loop bound",
    )
    s = rep_once(
        s,
        "        let c = circle[15][k].0;\n"
        "        let m = mk[15] as u64;\n"
        "        s0 += c[0] as u64 * m;\n"
        "        s1 += c[1] as u64 * m;\n"
        "        s2 += c[2] as u64 * m;\n"
        "        s3 += c[3] as u64 * m;\n"
        "        s4 += c[4] as u64 * m;\n\n"
        "        let c = circle[16][k].0;\n"
        "        let m = mk[16] as u64;\n"
        "        s0 += c[0] as u64 * m;\n"
        "        s1 += c[1] as u64 * m;\n"
        "        s2 += c[2] as u64 * m;\n"
        "        s3 += c[3] as u64 * m;\n"
        "        s4 += c[4] as u64 * m;",
        "        while idx < QUERIES {\n"
        "            let c = circle[idx][k].0;\n"
        "            let m = mk[idx] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n"
        "            idx += 1;\n"
        "        }",
        "one_tx lane_vals_f tail",
    )
    # Use QUERIES instead of legacy multiproof::MAX_MERGED in merged_tree_f5 and merged_tree_pair_f5
    assert s.count("multiproof::MAX_MERGED") == 5, f"expected 5 MAX_MERGED, got {s.count('multiproof::MAX_MERGED')}"
    s = s.replace("multiproof::MAX_MERGED", "QUERIES")
    p.write_text(s)

    # 9. crates/aspis-r1-cost-probe/src/f5w24_rank.rs
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_rank.rs"
    s = p.read_text()
    s = rep_once(
        s,
        "use crate::f5w24_format::COLS;",
        "use crate::f5w24_format::{COLS, QUERIES};",
        "rank import QUERIES",
    )
    s = rep_once(
        s,
        "    assert_eq!(queries.len(), 17);\n"
        "    assert_eq!((0..1024).filter(|&j| active(j)).count(), 207);\n"
        "    assert_eq!((0..1024).filter(|&j| selected(j)).count(), 280);\n"
        "    assert!((0..1024).all(|j| !selected(j) || !active(j)));\n\n"
        "    const ROWS: usize = 520;",
        "    assert_eq!(queries.len(), QUERIES);\n"
        "    assert_eq!((0..1024).filter(|&j| active(j)).count(), 207);\n"
        "    assert_eq!((0..1024).filter(|&j| selected(j)).count(), 280);\n"
        "    assert!((0..1024).all(|j| !selected(j) || !active(j)));\n\n"
        "    const ROWS: usize = 180 + 20 * QUERIES;",
        "rank ROWS",
    )
    s = rep_once(
        s,
        "    assert_eq!(queries.len(), 17);\n    let n_f_kinds = 4 + ood_count;",
        "    assert_eq!(queries.len(), QUERIES);\n    let n_f_kinds = 4 + ood_count;",
        "rank trace_guard_w24 assert",
    )
    p.write_text(s)

    # 10. crates/aspis-r1-cost-probe/src/f5w24_prover.rs
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
    s = p.read_text()
    s = rep_once(
        s,
        "const TOTAL_TREE_LEVELS: usize = 24;\nconst TOP_TREE_LEVELS: usize = 14;",
        f"const TOTAL_TREE_LEVELS: usize = {b};\nconst TOP_TREE_LEVELS: usize = {b} - KEEP_LEVEL;",
        "prover TREE_LEVELS",
    )
    s = rep_once(
        s,
        "            let r = (lo as u32).reverse_bits() as u64 >> 8;\n"
        "            lo_pts.push(g.pow(16 + 64 * r));",
        f"            let r = (lo as u32).reverse_bits() as u64 >> {rev_shift};\n"
        f"            lo_pts.push(g.pow({coset} + {step} * r));",
        "prover BlockDomainF5::new",
    )
    s = rep_once(
        s,
        "        let r_start = (start as u32).reverse_bits() as u64 >> 8;\n"
        "        let hi_pt = g.pow(64 * r_start);",
        f"        let r_start = (start as u32).reverse_bits() as u64 >> {rev_shift};\n"
        f"        let hi_pt = g.pow({step} * r_start);",
        "prover BlockDomainF5::fill_block",
    )
    s = rep_once(
        s,
        "    let active_subtrees = (1usize << 22) >> SUBTREE_BITS;",
        "    let active_subtrees = (FIBRE_COUNT >> 2) >> SUBTREE_BITS;",
        "prover active_subtrees",
    )
    s = rep_once(
        s,
        "    if leaf_base >= (1usize << 22) {",
        "    if leaf_base >= (FIBRE_COUNT >> 2) {",
        "prover subtree_folded_leaves",
    )
    p.write_text(s)

    # 11. crates/aspis-r1-cost-probe/examples/bincu_fixture.rs (if present)
    p = root / "crates/aspis-r1-cost-probe/examples/bincu_fixture.rs"
    if p.exists():
        s = p.read_text()
        s = rep_once(
            s,
            "    let mut wc_full: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, 24)).collect();",
            "    let mut wc_full: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, TREE_LEVELS as u32)).collect();",
            "fixture wc_full",
        )
        s = rep_once(
            s,
            "    let mut wc_fold: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, 22)).collect();",
            "    let mut wc_fold: Vec<u32> = (0..QUERIES as u32).map(|i| bitrev(i, (TREE_LEVELS - 2) as u32)).collect();",
            "fixture wc_fold",
        )
        s = rep_once(
            s,
            "    oob_ix[QUERIES - 1] = 1u32 << 24;",
            "    oob_ix[QUERIES - 1] = 1u32 << TREE_LEVELS;",
            "fixture oob_ix",
        )
        s = rep_once(
            s,
            '    assert!(guard_base.iter().all(|&r| r == 103), "trace_guard_w24 rank drop: {:?}", guard_base);',
            '    let exp_base_rank = 35 + 4 * QUERIES;\n    assert!(guard_base.iter().all(|&r| r == exp_base_rank), "trace_guard_w24 rank drop: {:?}", guard_base);',
            "fixture guard_base rank",
        )
        s = rep_once(
            s,
            "    assert_eq!(base_full, 103);",
            "    assert_eq!(base_full, exp_base_rank);",
            "fixture base_full rank",
        )
        p.write_text(s)

    print(
        f"domain2_scale.py OK: b={b} (N={1 << b:,}, n0={1 << (b + 2):,}), q={q}, "
        f"SLOT_NODES=[{sc}, {sc}, {sf}], PROOF_BYTES={proof_bytes:,}, DOMAIN_TAG={domain_tag}"
    )


def main() -> None:
    if len(sys.argv) != 4:
        print("usage: domain2_scale.py <root> <log2_n> <queries>", file=sys.stderr)
        sys.exit(2)
    patch_all(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))


if __name__ == "__main__":
    main()
