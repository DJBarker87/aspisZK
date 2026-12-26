#!/usr/bin/env python3
"""Overlay B2 for native quintic F: 29-column width-24 verifier modules in `aspis-r1-cost-probe`.

Transforms the Phase A `f5_{format,weights,verify,one_tx}.rs` modules into:
  - `crates/aspis-r1-cost-probe/src/f5w24_format.rs` (COLS=29, BASE_COLS=27, PROOF_BYTES=96,051)
  - `crates/aspis-r1-cost-probe/src/f5w24_weights.rs` (exact S2 inactive-row tensor for 207 active rows)
  - `crates/aspis-r1-cost-probe/src/f5w24_verify.rs` (calls `terminal_f5w24`, mask at lane 28)
  - `crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs` (`joint_base_f5w24` over 37 M31 lanes)

Leaves all Phase A (`f5_*`) and release modules untouched.
"""
from pathlib import Path
import re

TAU = [3, 4, 2, 0, 1]


def s2_row(j: int) -> int:
    out = 0
    for d in range(5):
        out |= ((j >> (2 * d)) & 3) << (2 * TAU[d])
    return out


def extract_active_masks_24(copy_rs: Path) -> list[int]:
    txt = copy_rs.read_text()
    m = re.search(r"pub const ACTIVE_ROW_MASKS_24: \[u16; 64\] = \[(.*?)\];", txt, re.S)
    assert m, "ACTIVE_ROW_MASKS_24 not found in f5w24_copy.rs"
    vals = [int(x.strip()) for x in m.group(1).split(",") if x.strip()]
    assert len(vals) == 64
    return vals


def build_s2_inactive_code(active_masks: list[int]) -> tuple[list[int], list[int], str]:
    block_masks = []
    for blk in range(64):
        m = 0
        for loc in range(16):
            j = (blk << 4) | loc
            r = s2_row(j)
            active = (active_masks[r >> 4] >> (r & 15)) & 1
            if not active:
                m |= 1 << loc
        block_masks.append(m)

    unique_masks: list[int] = []
    groups: list[int] = []
    for m in block_masks:
        if m not in unique_masks:
            unique_masks.append(m)
        groups.append(unique_masks.index(m))

    # Build inactive_tensor_24_f(ap0, ap1, groups) -> F:
    # For each (u, v) in 0..4 x 0..4, coefficient of ap1[PERM[u]] * ap0[PERM[v]] is
    # sum_{g: bit (4*u + v) set in unique_masks[g]} groups[g].
    ng = len(unique_masks)
    lines = [
        "#[inline(never)]",
        f"fn inactive_tensor_f(ap0: &[F; 4], ap1: &[F; 4], groups: &[F; {ng}]) -> F {{",
    ]
    row_exprs = []
    for u in range(4):
        col_terms = []
        for v in range(4):
            bit = 4 * u + v
            gs = [g for g, mask in enumerate(unique_masks) if (mask >> bit) & 1]
            if not gs:
                continue
            gsum = f"groups[{gs[0]}]" + "".join(f".add(groups[{g}])" for g in gs[1:])
            if v == 0:
                col_terms.append(f"({gsum}).mul(ap0[PERM[0]])")
            else:
                col_terms.append(f"({gsum}).mul(ap0[PERM[{v}]])")
        lines.append(f"    let r{u} = " + ".add(".join([col_terms[0]] + [f"{t})" for t in col_terms[1:]]) + ";")
        row_exprs.append(f"r{u}.mul(ap1[PERM[{u}]])")
    lines.append(
        "    let total = "
        + ".add(".join([row_exprs[0]] + [f"{t})" for t in row_exprs[1:]])
        + ";"
    )
    lines.append("    total.mul_m31(QUARTER.mul(QUARTER))")
    lines.append("}")
    return groups, unique_masks, "\n".join(lines)


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def edit_once(path: Path, old: str, new: str) -> None:
    s = path.read_text()
    if new in s:
        return
    path.write_text(rep_once(s, old, new))


def main() -> None:
    src = Path("crates/aspis-r1-cost-probe/src")
    copy_rs = Path("crates/aspis-statement/src/pool_v1/f5w24_copy.rs")
    active_masks = extract_active_masks_24(copy_rs)
    s2_groups, s2_masks, tensor_fn = build_s2_inactive_code(active_masks)

    # 1. f5w24_format.rs
    fmt = (src / "f5_format.rs").read_text()
    fmt = rep_once(fmt, "pub const COLS: usize = 28;", "pub const COLS: usize = 29;")
    fmt = rep_once(fmt, "pub const BASE_COLS: usize = 26;", "pub const BASE_COLS: usize = 27;")
    fmt = rep_once(fmt, 'pub const MAGIC: &[u8; 8] = b"ASPIS5F5";', 'pub const MAGIC: &[u8; 8] = b"ASPIS524";')
    fmt = rep_once(fmt, 'pub const DOMAIN_TAG: &[u8] = b"v2-quintic-f5";', 'pub const DOMAIN_TAG: &[u8] = b"v2-quintic-f5w24";')
    fmt = rep_once(fmt, "const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_054);", "const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_134);")
    fmt = rep_once(fmt, "const _: () = assert!(SEMANTIC_BYTES == 8_619);", "const _: () = assert!(SEMANTIC_BYTES == 8_719);")
    fmt = rep_once(fmt, "const _: () = assert!(OPENING_BYTES == 752);", "const _: () = assert!(OPENING_BYTES == 768);")
    fmt = rep_once(fmt, "const _: () = assert!(PROOF_BYTES == 95_659);", "const _: () = assert!(PROOF_BYTES == 96_051);")
    (src / "f5w24_format.rs").write_text(fmt)

    # 2. f5w24_weights.rs
    wts = (src / "f5_weights.rs").read_text()
    # Replace S2_INACTIVE_GROUPS, S2_INACTIVE_MASKS, inactive_groups_f, inactive_tensor_f
    g_start = wts.index("pub const S2_INACTIVE_GROUPS: [u8; 64] = [")
    g_end = wts.index("#[inline(always)]\npub fn powers_f")
    new_consts = (
        f"pub const S2_INACTIVE_GROUPS: [u8; 64] = {s2_groups!r};\n"
        f"pub const S2_INACTIVE_MASKS: [u16; {len(s2_masks)}] = {s2_masks!r};\n\n"
    )
    wts = wts[:g_start] + new_consts + wts[g_end:]
    ig_start = wts.index("fn inactive_groups_f(")
    ig_end = wts.index("#[inline(never)]\nfn point_mask_weight_f(")
    new_ig = (
        f"fn inactive_groups_f(eq: &[F; 64]) -> [F; {len(s2_masks)}] {{\n"
        f"    let mut groups = [F::ZERO; {len(s2_masks)}];\n"
        f"    let mut j = 0;\n"
        f"    while j < 64 {{\n"
        f"        let g = S2_INACTIVE_GROUPS[j] as usize;\n"
        f"        groups[g] = groups[g].add(eq[j]);\n"
        f"        j += 1;\n"
        f"    }}\n"
        f"    groups\n"
        f"}}\n\n"
        + tensor_fn
        + "\n\n"
    )
    wts = wts[:ig_start] + new_ig + wts[ig_end:]
    wts = wts.replace("PointWeightsF5", "PointWeightsF5W24")
    (src / "f5w24_weights.rs").write_text(wts)

    # 3. f5w24_verify.rs
    ver = (src / "f5_verify.rs").read_text()
    ver = ver.replace("crate::f5_format", "crate::f5w24_format")
    ver = ver.replace("crate::f5_weights", "crate::f5w24_weights")
    ver = ver.replace(
        "use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;",
        "use aspis_statement::pool_v1::f5w24_terminal::terminal_f5w24;\n"
        "use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;",
    )
    ver = ver.replace("Public<'_>", "&PairForestTerminalStatement24")
    ver = ver.replace("public.public_bytes()", "public.encode_public_bytes()")
    ver = rep_once(
        ver,
        "    let terminal = public\n        .terminal_f5(claims, &alpha, &wide)\n        .map_err(|_| Error::Semantic)?;\n    // Single F mask column D is lane 27 -> index 3*28 + 27 = 111.\n    let mask = values[3 * COLS + 27];",
        "    let terminal = terminal_f5w24(public, claims, &alpha, &wide)\n        .map_err(|_| Error::Semantic)?;\n    // Single F mask column D is lane 28 -> index 3*29 + 28 = 115.\n    let mask = values[3 * COLS + 28];",
    )
    ver = ver.replace("PreparedF5", "PreparedF5W24")
    (src / "f5w24_verify.rs").write_text(ver)

    # 4. f5w24_one_tx.rs
    otx = (src / "f5_one_tx.rs").read_text()
    otx = otx.replace("crate::f5_format", "crate::f5w24_format")
    otx = otx.replace("crate::f5_verify", "crate::f5w24_verify")
    otx = otx.replace("crate::f5_weights", "crate::f5w24_weights")
    otx = otx.replace(
        "use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;",
        "use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;",
    )
    otx = otx.replace("Public<'_>", "&PairForestTerminalStatement24")
    otx = otx.replace("PreparedF5", "PreparedF5W24")
    otx = otx.replace("PointWeightsF5", "PointWeightsF5W24")
    otx = rep_once(
        otx,
        "    for (col_idx, base_lane) in [(27usize, BASE_COLS), (26usize, BASE_COLS + 5)] {",
        "    for (col_idx, base_lane) in [(28usize, BASE_COLS), (27usize, BASE_COLS + 5)] {",
    )
    (src / "f5w24_one_tx.rs").write_text(otx)

    # 5. Export from crates/aspis-r1-cost-probe/src/lib.rs
    edit_once(
        src / "lib.rs",
        "pub mod f5_one_tx;",
        "pub mod f5_one_tx;\n"
        "pub mod f5w24_format;\n"
        "pub mod f5w24_weights;\n"
        "pub mod f5w24_verify;\n"
        "pub mod f5w24_one_tx;",
    )
    print(
        f"Applied f5w24_verifier.py cleanly "
        f"(COLS=29, BASE_COLS=27, PROOF_BYTES=96051, {len(s2_masks)} S2 inactive masks)."
    )


if __name__ == "__main__":
    main()
