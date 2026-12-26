#!/usr/bin/env python3
"""Overlay H3 for hardened native quintic V2: two independent copy checks in F and
a third out-of-domain draw z2 in F \\ M with counter redraw (REVIEW-F5.md items 3b, 3d).

Upgrades the width-24 protocol from 29 to 30 committed columns:
  - 27 base M31 columns (`state[0..24]`, `aux[0..3]`) in C1
  - 1 sumcheck mask column `D` in C1 (col 29)
  - 2 independent copy-helper columns `H1`, `H2` in C2 (cols 27, 28)
  - Two independent `(lambda, chi)` draws in F before C2 commitment, reusing copy
    selectors, tags, and weights in a single pass (`evaluate_pair_with_selectors_24`)
  - Third OOD circle draw `z2` in `C(F) \\ C(M)` via 16-attempt counter redraw, rejecting
    exhaustion or any pairwise collision among `{z0, z1, z2}`
  - Wire format `ASPIS5H1` (`PROOF_BYTES = 98,146` bytes)
  - Joint `(H1, H2, D)` F-linear rank guard (374 x 3,072) plus 103-row per-column M31
    `trace_guard_w24` over all 27 base columns

Applies cleanly on top of Phase B (`prepare_f5w24.sh`) + `f5h_settlement.py` + `f5h_privacy.py`.
"""
from pathlib import Path


def rep_once(s: str, old: str, new: str) -> str:
    if new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


PAIR_COPY_FN = r'''
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyPairTerminal24 {
    pub residual1: QM31,
    pub residual2: QM31,
    pub active: QM31,
}

/// Evaluate two independent copy checks `(lambda1, chi1, h1_z)` and `(lambda2, chi2, h2_z)`
/// while computing selectors, link weights, tags, and pattern-selector products ONCE.
#[inline(never)]
pub fn evaluate_pair_with_selectors_24(
    openings: &[QM31; POSEIDON24_WIDTH],
    h1_z: QM31,
    h2_z: QM31,
    selectors: &Selectors24,
    lambda1: QM31,
    chi1: QM31,
    lambda2: QM31,
    chi2: QM31,
    append_index: u64,
    variant: Variant24,
) -> CopyPairTerminal24 {
    let mut scratch = vec![QM31::ZERO; N_SCRATCH];

    let mut idx = 0usize;
    while idx < COPY_LINKS_24_COUNT {
        let link = COPY_LINKS_24[idx];
        let active = link_weight_24(link.wk, link.wl, append_index, variant);
        let ph = selectors.high[usize::from(link.p_row >> 4)];
        let ch = selectors.high[usize::from(link.c_row >> 4)];
        if active {
            let pg = usize::from(link.p_gl);
            let cg = usize::from(link.c_gl);
            scratch[pg] = scratch[pg].add(ph);
            scratch[cg] = scratch[cg].add(ch);
        }
        let ppg = N_GL + usize::from(link.p_gpl);
        let cpg = N_GL + usize::from(link.c_gpl);
        scratch[ppg] = scratch[ppg].add(ph);
        scratch[cpg] = scratch[cpg].add(ch);
        idx += 1;
    }

    let mut weights = [QM31::ZERO; 4];
    let mut tag_accs = [QM31::ZERO; 4];
    let mut gpl_sel = [QM31::ZERO; N_GPL];

    let mut g = 0usize;
    while g < 4 {
        let mut wt_acc = QM31::ZERO;
        let mut tag_acc = QM31::ZERO;
        let mut c = GL_OFFSETS[g];
        let c_end = GL_OFFSETS[g + 1];
        while c < c_end {
            let low = selectors.low[usize::from(GL_LOCALS[c])];
            wt_acc = wt_acc.add(low.mul(scratch[c]));
            let t0 = usize::from(TAG_OFFSETS[c]);
            let t1 = usize::from(TAG_OFFSETS[c + 1]);
            let mut dot = ScalarDot::new();
            let mut t = t0;
            while t < t1 {
                dot.push(selectors.high[usize::from(TAG_BLOCKS[t])], M31(TAG_VALS[t]));
                t += 1;
            }
            tag_acc = tag_acc.add(low.mul(dot.finish()));
            c += 1;
        }
        weights[g] = wt_acc;
        tag_accs[g] = tag_acc;

        let mut pc = GPL_OFFSETS[g];
        let pc_end = GPL_OFFSETS[g + 1];
        while pc < pc_end {
            let hs = scratch[N_GL + pc];
            let low = selectors.low[usize::from(GPL_LOCALS[pc])];
            gpl_sel[pc] = hs.mul(low);
            pc += 1;
        }
        g += 1;
    }

    let pat1 = pattern_values_windowed_24(openings, lambda1);
    let pat2 = pattern_values_windowed_24(openings, lambda2);
    let mut values1 = tag_accs;
    let mut values2 = tag_accs;
    let mut g = 0usize;
    while g < 4 {
        let mut v1 = values1[g];
        let mut v2 = values2[g];
        let mut pc = GPL_OFFSETS[g];
        let pc_end = GPL_OFFSETS[g + 1];
        while pc < pc_end {
            let s = gpl_sel[pc];
            let p_idx = usize::from(GPL_PATS[pc]);
            v1 = v1.add(s.mul(pat1[p_idx]));
            v2 = v2.add(s.mul(pat2[p_idx]));
            pc += 1;
        }
        values1[g] = v1;
        values2[g] = v2;
        g += 1;
    }

    let active = selectors.active();
    let residual1 = active.mul(copy_residual_24(
        [values1[0], values1[1]],
        [weights[0], weights[1]],
        [values1[2], values1[3]],
        [weights[2], weights[3]],
        h1_z,
        chi1,
    ));
    let residual2 = active.mul(copy_residual_24(
        [values2[0], values2[1]],
        [weights[0], weights[1]],
        [values2[2], values2[3]],
        [weights[2], weights[3]],
        h2_z,
        chi2,
    ));
    CopyPairTerminal24 {
        residual1,
        residual2,
        active,
    }
}
'''


def patch_copy_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "    CopyTerminal24 { residual, active }\n}",
        "    CopyTerminal24 { residual, active }\n}\n" + PAIR_COPY_FN,
    )
    path.write_text(s)


def patch_terminal_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "use super::f5w24_copy::{evaluate_with_selectors_24, Selectors24, Variant24};",
        "use super::f5w24_copy::{evaluate_pair_with_selectors_24, Selectors24, Variant24};",
    )
    s = rep_once(
        s,
        "pub const COLS_W24: usize = 29;\n"
        "pub const BASE_COLS_W24: usize = 27;\n"
        "pub const H_COL_W24: usize = 27;\n"
        "pub const D_COL_W24: usize = 28;\n"
        "pub const PACKED_SEMANTIC_LANES_W24: usize = 24;\n"
        "pub const THETA_LANES_W24: usize = 7 + PACKED_SEMANTIC_LANES_W24 + 1; // 32 (degree 31)",
        "pub const COLS_W24: usize = 30;\n"
        "pub const BASE_COLS_W24: usize = 27;\n"
        "pub const H1_COL_W24: usize = 27;\n"
        "pub const H2_COL_W24: usize = 28;\n"
        "pub const D_COL_W24: usize = 29;\n"
        "pub const PACKED_SEMANTIC_LANES_W24: usize = 24;\n"
        "pub const THETA_LANES_W24: usize = 7 + PACKED_SEMANTIC_LANES_W24 + 2; // 33 (degree 32)",
    )
    s = rep_once(
        s,
        "#[inline(never)]\n"
        "pub fn terminal_f5w24(\n"
        "    stmt: &PairForestTerminalStatement24,\n"
        "    claims: &[[QM31; COLS_W24]; 3],\n"
        "    alpha: &[QM31; 10],\n"
        "    wide: &[QM31; 15],\n"
        ") -> Result<QM31, ()> {",
        "#[inline(never)]\n"
        "pub fn terminal_f5w24(\n"
        "    stmt: &PairForestTerminalStatement24,\n"
        "    claims: &[[QM31; COLS_W24]; 3],\n"
        "    alpha: &[QM31; 10],\n"
        "    wide: &[QM31; 17],\n"
        ") -> Result<QM31, ()> {",
    )
    s = rep_once(
        s,
        "    let h_z = claims[0][H_COL_W24];\n"
        "    let variant = match stmt.payment {\n"
        "        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,\n"
        "        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,\n"
        "    };\n"
        "    let copy = evaluate_with_selectors_24(\n"
        "        &openings.z,\n"
        "        h_z,\n"
        "        &sel,\n"
        "        wide[13],\n"
        "        wide[14],\n"
        "        stmt.transition.live_snapshot.next_pair_index,\n"
        "        variant,\n"
        "    );\n"
        "\n"
        "    let theta = wide[12];\n"
        "    let mut comp = copy.residual;\n"
        "    let mut i = semantic.len();\n"
        "    while i > 0 {\n"
        "        i -= 1;\n"
        "        comp = comp.mul_add(theta, semantic[i]);\n"
        "    }\n"
        "    let mut i = poseidon.len();\n"
        "    while i > 0 {\n"
        "        i -= 1;\n"
        "        comp = comp.mul_add(theta, poseidon[i]);\n"
        "    }\n"
        "    let z_rand: [QM31; 10] = core::array::from_fn(|k| wide[k]);\n"
        "    let eq = equality_value_24(&z_rand, alpha);\n"
        "    let mu = wide[10];\n"
        "    let coeff = mu.add(mu.square().mul(QM31::ONE.sub(copy.active)));\n"
        "    Ok(eq.mul(comp).add(coeff.mul(h_z)))",
        "    let h1_z = claims[0][H1_COL_W24];\n"
        "    let h2_z = claims[0][H2_COL_W24];\n"
        "    let variant = match stmt.payment {\n"
        "        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,\n"
        "        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,\n"
        "    };\n"
        "    let copy = evaluate_pair_with_selectors_24(\n"
        "        &openings.z,\n"
        "        h1_z,\n"
        "        h2_z,\n"
        "        &sel,\n"
        "        wide[13],\n"
        "        wide[14],\n"
        "        wide[15],\n"
        "        wide[16],\n"
        "        stmt.transition.live_snapshot.next_pair_index,\n"
        "        variant,\n"
        "    );\n"
        "\n"
        "    let theta = wide[12];\n"
        "    let mut comp = copy.residual2.mul_add(theta, copy.residual1);\n"
        "    let mut i = semantic.len();\n"
        "    while i > 0 {\n"
        "        i -= 1;\n"
        "        comp = comp.mul_add(theta, semantic[i]);\n"
        "    }\n"
        "    let mut i = poseidon.len();\n"
        "    while i > 0 {\n"
        "        i -= 1;\n"
        "        comp = comp.mul_add(theta, poseidon[i]);\n"
        "    }\n"
        "    let z_rand: [QM31; 10] = core::array::from_fn(|k| wide[k]);\n"
        "    let eq = equality_value_24(&z_rand, alpha);\n"
        "    let mu = wide[10];\n"
        "    let mu2 = mu.square();\n"
        "    // Degree-4 in mu: mu*h1 + mu^2*(1-a)*h1 + mu^3*h2 + mu^4*(1-a)*h2.\n"
        "    let coeff = mu.add(mu2.mul(QM31::ONE.sub(copy.active)));\n"
        "    let h_comb = h1_z.add(mu2.mul(h2_z));\n"
        "    Ok(eq.mul(comp).add(coeff.mul(h_comb)))",
    )
    path.write_text(s)


def patch_format_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "pub const COLS: usize = 29;\n"
        "pub const BASE_COLS: usize = 27;\n"
        "pub const EXT_COLS: usize = 2;\n"
        "pub const F_BYTES: usize = 20;\n"
        "pub const QUERIES: usize = 17;\n"
        "\n"
        "pub const MAGIC: &[u8; 8] = b\"ASPIS524\";\n"
        "pub const DOMAIN_TAG: &[u8] = b\"v2-quintic-f5w24\";\n"
        "\n"
        "// Semantic section: c1_root (32) + 27 headers (135) + c2_root (32) + mask_sum (20)\n"
        "// + 10 rounds (10 * 560) + row 25 (112 * 20) + row 26 (28 * 20) = 8,619 bytes.\n"
        "pub const SEMANTIC_PREFIX_BYTES: usize = 32 + 26 * 5 + 32 + 20 + 10 * (28 * F_BYTES) + (4 * COLS * F_BYTES);\n"
        "pub const ROW26_RECORD_BYTES: usize = 5 + COLS * F_BYTES;\n"
        "pub const SEMANTIC_BYTES: usize = SEMANTIC_PREFIX_BYTES + ROW26_RECORD_BYTES;\n"
        "\n"
        "pub const HEADER_BYTES: usize = 16;\n"
        "pub const Y1_BYTES: usize = COLS * F_BYTES; // 560\n"
        "pub const INACTIVE_BYTES: usize = F_BYTES; // 20\n"
        "pub const ROUND_BYTES: usize = 7 * F_BYTES; // 140\n"
        "pub const FOLDED_ROOT_BYTES: usize = 32;\n"
        "pub const FINAL_BYTES: usize = 64 * F_BYTES; // 1,280\n"
        "\n"
        "pub const C1_POINT_BYTES: usize = BASE_COLS * 4 + F_BYTES; // 124\n"
        "pub const C1_LEAF_BYTES: usize = 4 * C1_POINT_BYTES; // 496\n"
        "pub const C2_LEAF_BYTES: usize = 4 * F_BYTES; // 80\n"
        "pub const FOLDED_LEAF_BYTES: usize = 4 * F_BYTES; // 80\n"
        "pub const OPENING_BYTES: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 32 + 32 + FOLDED_LEAF_BYTES + 32; // 752",
        "pub const COLS: usize = 30;\n"
        "pub const BASE_COLS: usize = 27;\n"
        "pub const EXT_COLS: usize = 3;\n"
        "pub const OOD_POINTS: usize = 3;\n"
        "pub const F_BYTES: usize = 20;\n"
        "pub const QUERIES: usize = 17;\n"
        "\n"
        "pub const MAGIC: &[u8; 8] = b\"ASPIS5H1\";\n"
        "pub const DOMAIN_TAG: &[u8] = b\"v2-quintic-f5h\";\n"
        "\n"
        "// Semantic section: c1_root (32) + 28 prefix headers (rows 0..=27: 140) + c2_root (32) + mask_sum (20)\n"
        "// + 10 rounds (10 * 560) + row 27 claims (4 * 30 * 20 = 2,400) = 8,224 B,\n"
        "// plus row 28 (OOD0 endpoints, 605 B) + row 29 (OOD1 endpoints, 605 B) = 9,434 B.\n"
        "pub const SEMANTIC_PREFIX_BYTES: usize = 32 + 28 * 5 + 32 + 20 + 10 * (28 * F_BYTES) + (4 * COLS * F_BYTES);\n"
        "pub const ROW28_RECORD_BYTES: usize = 5 + COLS * F_BYTES;\n"
        "pub const ROW29_RECORD_BYTES: usize = 5 + COLS * F_BYTES;\n"
        "pub const SEMANTIC_BYTES: usize = SEMANTIC_PREFIX_BYTES + ROW28_RECORD_BYTES + ROW29_RECORD_BYTES;\n"
        "\n"
        "pub const HEADER_BYTES: usize = 16;\n"
        "pub const Y1_BYTES: usize = COLS * F_BYTES; // 600 (OOD2 endpoints y2)\n"
        "pub const INACTIVE_BYTES: usize = F_BYTES; // 20\n"
        "pub const ROUND_BYTES: usize = 7 * F_BYTES; // 140\n"
        "pub const FOLDED_ROOT_BYTES: usize = 32;\n"
        "pub const FINAL_BYTES: usize = 64 * F_BYTES; // 1,280\n"
        "\n"
        "pub const C1_POINT_BYTES: usize = BASE_COLS * 4 + F_BYTES; // 128\n"
        "pub const C1_LEAF_BYTES: usize = 4 * C1_POINT_BYTES; // 512\n"
        "pub const C2_POINT_BYTES: usize = 2 * F_BYTES; // 40 (H1, H2)\n"
        "pub const C2_LEAF_BYTES: usize = 4 * C2_POINT_BYTES; // 160\n"
        "pub const FOLDED_LEAF_BYTES: usize = 4 * F_BYTES; // 80\n"
        "pub const OPENING_BYTES: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 32 + 32 + FOLDED_LEAF_BYTES + 32; // 848",
    )
    s = rep_once(
        s,
        "const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_134);\n"
        "const _: () = assert!(SEMANTIC_BYTES == 8_719);\n"
        "const _: () = assert!(OPENING_BYTES == 768);\n"
        "const _: () = assert!(PROOF_BYTES == 96_051);",
        "const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_224);\n"
        "const _: () = assert!(SEMANTIC_BYTES == 9_434);\n"
        "const _: () = assert!(OPENING_BYTES == 848);\n"
        "const _: () = assert!(PROOF_BYTES == 98_146);",
    )
    s = rep_once(
        s,
        "pub const fn row_shape_f5(row: u8) -> Option<(u8, usize)> {\n"
        "    match row {\n"
        "        0 | 1 | 3..=13 => Some((0, 0)),\n"
        "        2 => Some((1, 32)),\n"
        "        14 => Some((2, F_BYTES)),\n"
        "        15..=24 => Some((2, 28 * F_BYTES)),\n"
        "        25 => Some((3, 4 * COLS * F_BYTES)),\n"
        "        26 => Some((4, COLS * F_BYTES)),\n"
        "        _ => None,\n"
        "    }\n"
        "}",
        "pub const fn row_shape_f5(row: u8) -> Option<(u8, usize)> {\n"
        "    match row {\n"
        "        0..=3 | 5..=15 => Some((0, 0)),\n"
        "        4 => Some((1, 32)),\n"
        "        16 => Some((2, F_BYTES)),\n"
        "        17..=26 => Some((2, 28 * F_BYTES)),\n"
        "        27 => Some((3, 4 * COLS * F_BYTES)),\n"
        "        28 | 29 => Some((4, COLS * F_BYTES)),\n"
        "        _ => None,\n"
        "    }\n"
        "}",
    )
    path.write_text(s)


def patch_weights_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "#[inline(always)]\n"
        "pub fn kappa_sum_f(kappa: F, parts: &[F; 7]) -> F {\n"
        "    let mut sum = parts[6];\n"
        "    let mut kind = 6;\n"
        "    while kind > 0 {\n"
        "        kind -= 1;\n"
        "        sum = sum.mul_add(kappa, parts[kind]);\n"
        "    }\n"
        "    sum\n"
        "}",
        "#[inline(always)]\n"
        "pub fn kappa_sum_f(kappa: F, parts: &[F; 8]) -> F {\n"
        "    let mut sum = parts[7];\n"
        "    let mut kind = 7;\n"
        "    while kind > 0 {\n"
        "        kind -= 1;\n"
        "        sum = sum.mul_add(kappa, parts[kind]);\n"
        "    }\n"
        "    sum\n"
        "}",
    )
    s = rep_once(
        s,
        "    pub fn new(alpha: [F; 10], z: &[QuinticCirclePoint; 2]) -> Result<Self, Error> {\n"
        "        let mut wide_factors = aspis_core::r0::heap::filled(40, F::ZERO).map_err(|_| Error::Allocation)?;\n"
        "        let mut k = 0;\n"
        "        while k < 2 {",
        "    pub fn new(alpha: [F; 10], z: &[QuinticCirclePoint; 3]) -> Result<Self, Error> {\n"
        "        let mut wide_factors = aspis_core::r0::heap::filled(60, F::ZERO).map_err(|_| Error::Allocation)?;\n"
        "        let mut k = 0;\n"
        "        while k < 3 {",
    )
    s = rep_once(
        s,
        "            5 | 6 => {",
        "            5 | 6 | 7 => {",
    )
    s = rep_once(
        s,
        "            let parts: [F; 7] = core::array::from_fn(|k| self.raw(k, j));",
        "            let parts: [F; 8] = core::array::from_fn(|k| self.raw(k, j));",
    )
    s = rep_once(
        s,
        "        let mut parts = [F::ZERO; 7];\n"
        "        parts[0] = inactive_tensor_f(&a, &b, &inactive_groups_f(eq));\n"
        "        parts[4] = point_mask_weight_f(&a, &b, &self.points[0], eq);\n"
        "        let mut k = 0;\n"
        "        while k < 2 {",
        "        let mut parts = [F::ZERO; 8];\n"
        "        parts[0] = inactive_tensor_f(&a, &b, &inactive_groups_f(eq));\n"
        "        parts[4] = point_mask_weight_f(&a, &b, &self.points[0], eq);\n"
        "        let mut k = 0;\n"
        "        while k < 3 {",
    )
    path.write_text(s)


def patch_verify_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "use crate::f5w24_format::{\n"
        "    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FOLDED_ROOT, OFF_FINAL,\n"
        "    OFF_INACTIVE, OFF_ROUND0, OFF_SEMANTIC, OFF_Y1, SEMANTIC_PREFIX_BYTES,\n"
        "};",
        "use crate::f5w24_format::{\n"
        "    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FOLDED_ROOT, OFF_FINAL,\n"
        "    OFF_INACTIVE, OFF_ROUND0, OFF_SEMANTIC, OFF_Y1, ROW28_RECORD_BYTES, SEMANTIC_PREFIX_BYTES,\n"
        "};",
    )
    s = rep_once(
        s,
        "#[inline(never)]\n"
        "pub fn sample_ood_f_pair<H: Digest32>(\n"
        "    state: [u8; 32],\n"
        "    r25: &[u8],\n"
        "    r26: &[u8],\n"
        "    hash: H,\n"
        ") -> Option<([QuinticCirclePoint; 2], [u8; 32])> {\n"
        "    let (z0, state1) = sample_ood_f_one(state, 25, r25, hash)?;\n"
        "    let (z1, state2) = sample_ood_f_one(state1, 26, r26, hash)?;\n"
        "    if z0 == z1 {\n"
        "        return None;\n"
        "    }\n"
        "    Some(([z0, z1], state2))\n"
        "}",
        "#[inline(never)]\n"
        "pub fn sample_ood_f_triple<H: Digest32>(\n"
        "    state: [u8; 32],\n"
        "    r27: &[u8],\n"
        "    r28: &[u8],\n"
        "    r29: &[u8],\n"
        "    hash: H,\n"
        ") -> Option<([QuinticCirclePoint; 3], [u8; 32])> {\n"
        "    let (z0, state1) = sample_ood_f_one(state, 27, r27, hash)?;\n"
        "    let (z1, state2) = sample_ood_f_one(state1, 28, r28, hash)?;\n"
        "    let (z2, state3) = sample_ood_f_one(state2, 29, r29, hash)?;\n"
        "    if z0 == z1 || z0 == z2 || z1 == z2 {\n"
        "        return None;\n"
        "    }\n"
        "    Some(([z0, z1, z2], state3))\n"
        "}",
    )
    s = rep_once(
        s,
        "    let mut wide = [F::ZERO; 15];\n"
        "    let mut alpha = [F::ZERO; 10];\n"
        "    let mut running = F::ZERO;\n"
        "    let mut at = 32usize;\n"
        "    for row in 0..15u8 {\n"
        "        let size = row_shape_f5(row).ok_or(Error::Semantic)?.1;\n"
        "        let end = at + 5 + size;\n"
        "        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;\n"
        "        let payload = parse_record_f5(row, record)?;\n"
        "        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);\n"
        "        let block = hash.digest(&[&absorbed, &[1]]);\n"
        "        let sample = ordinary_sample_f(&block);\n"
        "        state = hash.digest(&[&absorbed, &[2]]);\n"
        "        at = end;\n"
        "        match row {\n"
        "            0..=1 => wide[13 + row as usize] = sample,\n"
        "            2 => wide[12] = sample,\n"
        "            _ => {\n"
        "                wide[(row - 3) as usize] = sample;\n"
        "                if row == 14 {\n"
        "                    running = F::from_le_bytes(payload).ok_or(Error::Semantic)?;\n"
        "                }\n"
        "            }\n"
        "        }\n"
        "    }\n"
        "    for row in 15..25u8 {\n"
        "        let end = at + 5 + 28 * F_BYTES;\n"
        "        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;\n"
        "        let payload = parse_record_f5(row, record)?;\n"
        "        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);\n"
        "        let block = hash.digest(&[&absorbed, &[1]]);\n"
        "        let x = ordinary_sample_f(&block);\n"
        "        state = hash.digest(&[&absorbed, &[2]]);\n"
        "        at = end;\n"
        "        let i = (row - 15) as usize;\n"
        "        alpha[i] = x;\n"
        "        running = wide_round_f5(payload, running, x)?;\n"
        "    }\n"
        "    let tail = &sem_prefix[at..];\n"
        "    let payload25 = parse_record_f5(25, tail)?;\n"
        "    let values = decode_f_slice(payload25, 4 * COLS)?;\n"
        "    let claims: &[[F; COLS]; 3] = values[..3 * COLS]\n"
        "        .as_chunks::<COLS>()\n"
        "        .0\n"
        "        .try_into()\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let terminal = terminal_f5w24(public, claims, &alpha, &wide)\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    // Single F mask column D is lane 28 -> index 3*29 + 28 = 115.\n"
        "    let mask = values[3 * COLS + 28];",
        "    let mut wide = [F::ZERO; 17];\n"
        "    let mut alpha = [F::ZERO; 10];\n"
        "    let mut running = F::ZERO;\n"
        "    let mut at = 32usize;\n"
        "    for row in 0..17u8 {\n"
        "        let size = row_shape_f5(row).ok_or(Error::Semantic)?.1;\n"
        "        let end = at + 5 + size;\n"
        "        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;\n"
        "        let payload = parse_record_f5(row, record)?;\n"
        "        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);\n"
        "        let block = hash.digest(&[&absorbed, &[1]]);\n"
        "        let sample = ordinary_sample_f(&block);\n"
        "        state = hash.digest(&[&absorbed, &[2]]);\n"
        "        at = end;\n"
        "        match row {\n"
        "            0..=3 => wide[13 + row as usize] = sample, // lambda1, chi1, lambda2, chi2\n"
        "            4 => wide[12] = sample,                    // theta (after c2_root)\n"
        "            _ => {\n"
        "                wide[(row - 5) as usize] = sample;     // z0..z9, mu, eta\n"
        "                if row == 16 {\n"
        "                    running = F::from_le_bytes(payload).ok_or(Error::Semantic)?;\n"
        "                }\n"
        "            }\n"
        "        }\n"
        "    }\n"
        "    for row in 17..27u8 {\n"
        "        let end = at + 5 + 28 * F_BYTES;\n"
        "        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;\n"
        "        let payload = parse_record_f5(row, record)?;\n"
        "        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);\n"
        "        let block = hash.digest(&[&absorbed, &[1]]);\n"
        "        let x = ordinary_sample_f(&block);\n"
        "        state = hash.digest(&[&absorbed, &[2]]);\n"
        "        at = end;\n"
        "        let i = (row - 17) as usize;\n"
        "        alpha[i] = x;\n"
        "        running = wide_round_f5(payload, running, x)?;\n"
        "    }\n"
        "    let tail = &sem_prefix[at..];\n"
        "    let payload27 = parse_record_f5(27, tail)?;\n"
        "    let values = decode_f_slice(payload27, 4 * COLS)?;\n"
        "    let claims: &[[F; COLS]; 3] = values[..3 * COLS]\n"
        "        .as_chunks::<COLS>()\n"
        "        .0\n"
        "        .try_into()\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let terminal = terminal_f5w24(public, claims, &alpha, &wide)\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    // Single F mask column D is lane 29 -> index 3*30 + 29 = 119.\n"
        "    let mask = values[3 * COLS + 29];",
    )
    s = rep_once(
        s,
        "    pub z: [QuinticCirclePoint; 2],",
        "    pub z: [QuinticCirclePoint; 3],",
    )
    s = rep_once(
        s,
        "#[inline(never)]\n"
        "fn batch_parts_and_horner_f5(\n"
        "    g: &[F; COLS],\n"
        "    values: &[F],\n"
        "    endpoint: &[F],\n"
        "    y1_bytes: &[u8],\n"
        "    inactive: F,\n"
        "    kappa: F,\n"
        ") -> F {\n"
        "    let mut parts = [F::ZERO; 7];\n"
        "    parts[0] = inactive;\n"
        "    for row in 0..4 {\n"
        "        let mut dot = DenseDot::new();\n"
        "        for j in 1..COLS {\n"
        "            dot.push(g[j], values[COLS * row + j]);\n"
        "        }\n"
        "        parts[1 + row] = values[COLS * row].add(dot.finish());\n"
        "    }\n"
        "    {\n"
        "        let mut dot = DenseDot::new();\n"
        "        for j in 1..COLS {\n"
        "            dot.push(g[j], endpoint[j]);\n"
        "        }\n"
        "        parts[5] = endpoint[0].add(dot.finish());\n"
        "    }\n"
        "    {\n"
        "        let mut dot = DenseDot::new();\n"
        "        for j in 1..COLS {\n"
        "            dot.push(g[j], field_f(y1_bytes, j));\n"
        "        }\n"
        "        parts[6] = field_f(y1_bytes, 0).add(dot.finish());\n"
        "    }\n"
        "    kappa_sum_f(kappa, &parts)\n"
        "}",
        "#[inline(never)]\n"
        "fn batch_parts_and_horner_f5(\n"
        "    g: &[F; COLS],\n"
        "    values: &[F],\n"
        "    endpoint0: &[F],\n"
        "    endpoint1: &[F],\n"
        "    y2_bytes: &[u8],\n"
        "    inactive: F,\n"
        "    kappa: F,\n"
        ") -> F {\n"
        "    let mut parts = [F::ZERO; 8];\n"
        "    parts[0] = inactive;\n"
        "    for row in 0..4 {\n"
        "        let mut dot = DenseDot::new();\n"
        "        for j in 1..COLS {\n"
        "            dot.push(g[j], values[COLS * row + j]);\n"
        "        }\n"
        "        parts[1 + row] = values[COLS * row].add(dot.finish());\n"
        "    }\n"
        "    {\n"
        "        let mut dot = DenseDot::new();\n"
        "        for j in 1..COLS {\n"
        "            dot.push(g[j], endpoint0[j]);\n"
        "        }\n"
        "        parts[5] = endpoint0[0].add(dot.finish());\n"
        "    }\n"
        "    {\n"
        "        let mut dot = DenseDot::new();\n"
        "        for j in 1..COLS {\n"
        "            dot.push(g[j], endpoint1[j]);\n"
        "        }\n"
        "        parts[6] = endpoint1[0].add(dot.finish());\n"
        "    }\n"
        "    {\n"
        "        let mut dot = DenseDot::new();\n"
        "        for j in 1..COLS {\n"
        "            dot.push(g[j], field_f(y2_bytes, j));\n"
        "        }\n"
        "        parts[7] = field_f(y2_bytes, 0).add(dot.finish());\n"
        "    }\n"
        "    kappa_sum_f(kappa, &parts)\n"
        "}",
    )
    s = rep_once(
        s,
        "        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];\n"
        "        let r26 = &proof[OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES..OFF_Y1];\n"
        "        let (point, values, state) = read_state_f5(public, sem_prefix, hash)?;\n"
        "        let r25_len = 5 + 4 * COLS * F_BYTES;\n"
        "        let r25 = &sem_prefix[SEMANTIC_PREFIX_BYTES - r25_len..];\n"
        "        let endpoint_bytes = parse_record_f5(26, r26)?;\n"
        "        let endpoint = decode_f_slice(endpoint_bytes, COLS)?;\n"
        "        let (z, state) = sample_ood_f_pair(state, r25, r26, hash).ok_or(Error::Semantic)?;\n"
        "\n"
        "        // c1_root at sem_prefix[0..32]; row 0 (5 B) + row 1 (5 B) + row 2 header (5 B) -> c2_root at [47..79].\n"
        "        let roots = [\n"
        "            sem_prefix[..32].try_into().unwrap(),\n"
        "            sem_prefix[47..79].try_into().unwrap(),\n"
        "        ];\n"
        "\n"
        "        let y1_bytes = &proof[OFF_Y1..OFF_INACTIVE];\n"
        "        let inactive = F::from_le_bytes(&proof[OFF_INACTIVE..OFF_ROUND0]).ok_or(Error::Parse)?;\n"
        "        let round0 = &proof[OFF_ROUND0..OFF_FOLDED_ROOT];\n"
        "        let folded_and_r1 = &proof[OFF_FOLDED_ROOT..OFF_FINAL];\n"
        "        let final_message = &proof[OFF_FINAL..crate::f5w24_format::OFF_OPENINGS];\n"
        "\n"
        "        let mut t = TranscriptF5::new(hash, state, Variant::S2);\n"
        "        let gamma = t.scalar_f(27, y1_bytes, true);\n"
        "        let kappa = t.scalar_f(28, &proof[OFF_INACTIVE..OFF_ROUND0], false);\n"
        "        let alpha0 = t.scalar_f(29, round0, false);\n"
        "        let alpha1 = t.scalar_f(30, folded_and_r1, false);\n"
        "        let queries = t.queries(31, final_message)?;\n"
        "        let rho = t.scalar_f(32, &[], false);\n"
        "\n"
        "        *g = powers_f::<COLS>(gamma);\n"
        "        let claim = batch_parts_and_horner_f5(g, &values, &endpoint, y1_bytes, inactive, kappa);",
        "        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];\n"
        "        let r28_start = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES;\n"
        "        let r28 = &proof[r28_start..r28_start + ROW28_RECORD_BYTES];\n"
        "        let r29 = &proof[r28_start + ROW28_RECORD_BYTES..OFF_Y1];\n"
        "        let (point, values, state) = read_state_f5(public, sem_prefix, hash)?;\n"
        "        let r27_len = 5 + 4 * COLS * F_BYTES;\n"
        "        let r27 = &sem_prefix[SEMANTIC_PREFIX_BYTES - r27_len..];\n"
        "        let ep0_bytes = parse_record_f5(28, r28)?;\n"
        "        let ep1_bytes = parse_record_f5(29, r29)?;\n"
        "        let endpoint0 = decode_f_slice(ep0_bytes, COLS)?;\n"
        "        let endpoint1 = decode_f_slice(ep1_bytes, COLS)?;\n"
        "        let (z, state) = sample_ood_f_triple(state, r27, r28, r29, hash).ok_or(Error::Semantic)?;\n"
        "\n"
        "        // c1_root at sem_prefix[0..32]; rows 0..=3 (20 B) + row 4 header (5 B) -> c2_root at [57..89].\n"
        "        let roots = [\n"
        "            sem_prefix[..32].try_into().unwrap(),\n"
        "            sem_prefix[57..89].try_into().unwrap(),\n"
        "        ];\n"
        "\n"
        "        let y2_bytes = &proof[OFF_Y1..OFF_INACTIVE];\n"
        "        let inactive = F::from_le_bytes(&proof[OFF_INACTIVE..OFF_ROUND0]).ok_or(Error::Parse)?;\n"
        "        let round0 = &proof[OFF_ROUND0..OFF_FOLDED_ROOT];\n"
        "        let folded_and_r1 = &proof[OFF_FOLDED_ROOT..OFF_FINAL];\n"
        "        let final_message = &proof[OFF_FINAL..crate::f5w24_format::OFF_OPENINGS];\n"
        "\n"
        "        let mut t = TranscriptF5::new(hash, state, Variant::S2);\n"
        "        let gamma = t.scalar_f(30, y2_bytes, true);\n"
        "        let kappa = t.scalar_f(31, &proof[OFF_INACTIVE..OFF_ROUND0], false);\n"
        "        let alpha0 = t.scalar_f(32, round0, false);\n"
        "        let alpha1 = t.scalar_f(33, folded_and_r1, false);\n"
        "        let queries = t.queries(34, final_message)?;\n"
        "        let rho = t.scalar_f(35, &[], false);\n"
        "\n"
        "        *g = powers_f::<COLS>(gamma);\n"
        "        let claim = batch_parts_and_horner_f5(g, &values, &endpoint0, &endpoint1, y2_bytes, inactive, kappa);",
    )
    path.write_text(s)


def patch_one_tx_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "    C2_LEAF_BYTES, CERTIFICATE_BYTES, COLS, FOLDED_LEAF_BYTES, GEOMETRY_BYTES, OFF_CERTIFICATE,",
        "    C2_LEAF_BYTES, C2_POINT_BYTES, CERTIFICATE_BYTES, COLS, FOLDED_LEAF_BYTES, GEOMETRY_BYTES, OFF_CERTIFICATE,",
    )
    s = rep_once(
        s,
        "    const LANES: usize = BASE_COLS + 10; // 36 M31 lanes: 0..26 base, 26..31 D, 31..36 H",
        "    const LANES: usize = BASE_COLS + 15; // 42 M31 lanes: 0..27 base, 27..32 D, 32..37 H1, 37..42 H2",
    )
    s = rep_once(
        s,
        "                (C1_LEAF_BYTES + 4 * (lane - (BASE_COLS + 5)), 20)",
        "                (C1_LEAF_BYTES + 4 * (lane - (BASE_COLS + 5)), C2_POINT_BYTES)",
    )
    s = rep_once(
        s,
        "    for (col_idx, base_lane) in [(28usize, BASE_COLS), (27usize, BASE_COLS + 5)] {",
        "    for (col_idx, base_lane) in [(29usize, BASE_COLS), (27usize, BASE_COLS + 5), (28usize, BASE_COLS + 10)] {",
    )
    s = rep_once(
        s,
        "    let kp = powers_f::<7>(p.kappa);\n"
        "    let final_msg = &buf[OFF_FINAL..OFF_OPENINGS];\n"
        "    let mut f: Vec<F> = (0..64).map(|j| field_f(final_msg, j)).collect();\n"
        "    let relation: Vec<F> = (0..64)\n"
        "        .map(|j| {\n"
        "            let mut acc = F::ZERO;\n"
        "            for k in 0..7 {",
        "    let kp = powers_f::<8>(p.kappa);\n"
        "    let final_msg = &buf[OFF_FINAL..OFF_OPENINGS];\n"
        "    let mut f: Vec<F> = (0..64).map(|j| field_f(final_msg, j)).collect();\n"
        "    let relation: Vec<F> = (0..64)\n"
        "        .map(|j| {\n"
        "            let mut acc = F::ZERO;\n"
        "            for k in 0..8 {",
    )
    path.write_text(s)


def patch_rank_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "fn individual_hd(m: &mut Vec<Vec<F>>, row: &[F]) {\n"
        "    let mut h = vec![F::ZERO; 2048];\n"
        "    h[0..1024].copy_from_slice(row);\n"
        "    m.push(h);\n"
        "    let mut d = vec![F::ZERO; 2048];\n"
        "    d[1024..2048].copy_from_slice(row);\n"
        "    m.push(d);\n"
        "}\n"
        "\n"
        "fn batched_hd(m: &mut Vec<Vec<F>>, row: &[F], gamma: F) {\n"
        "    let mut v = Vec::with_capacity(2048);\n"
        "    v.extend_from_slice(row);\n"
        "    for &x in row {\n"
        "        v.push(x.mul(gamma));\n"
        "    }\n"
        "    m.push(v);\n"
        "}",
        "fn individual_hhd(m: &mut Vec<Vec<F>>, row: &[F]) {\n"
        "    let mut h1 = vec![F::ZERO; 3072];\n"
        "    h1[0..1024].copy_from_slice(row);\n"
        "    m.push(h1);\n"
        "    let mut h2 = vec![F::ZERO; 3072];\n"
        "    h2[1024..2048].copy_from_slice(row);\n"
        "    m.push(h2);\n"
        "    let mut d = vec![F::ZERO; 3072];\n"
        "    d[2048..3072].copy_from_slice(row);\n"
        "    m.push(d);\n"
        "}\n"
        "\n"
        "fn batched_hhd(m: &mut Vec<Vec<F>>, row: &[F], gamma: F) {\n"
        "    let g2 = gamma.square();\n"
        "    let mut v = Vec::with_capacity(3072);\n"
        "    v.extend_from_slice(row);\n"
        "    for &x in row {\n"
        "        v.push(x.mul(gamma));\n"
        "    }\n"
        "    for &x in row {\n"
        "        v.push(x.mul(g2));\n"
        "    }\n"
        "    m.push(v);\n"
        "}",
    )
    s = rep_once(
        s,
        "    let mut indiv = Vec::with_capacity(7 + 68);\n"
        "    let mut batch = Vec::with_capacity(64 + 68 + 14);\n"
        "    for k in 0..7 {\n"
        "        indiv.push((0..1024).map(|j| w.raw(k, j)).collect());\n"
        "    }",
        "    let mut indiv = Vec::with_capacity(8 + 68);\n"
        "    let mut batch = Vec::with_capacity(64 + 68 + 14);\n"
        "    for k in 0..8 {\n"
        "        indiv.push((0..1024).map(|j| w.raw(k, j)).collect());\n"
        "    }",
    )
    s = rep_once(
        s,
        "    let (indiv, batch) = build_single_rows_f5(w, weights, alpha, queries);\n"
        "    let mut m = Vec::with_capacity(2 * indiv.len() + batch.len());\n"
        "    for row in &indiv {\n"
        "        individual_hd(&mut m, row);\n"
        "    }\n"
        "    for row in &batch {\n"
        "        batched_hd(&mut m, row, gamma);\n"
        "    }\n"
        "    assert_eq!(m.len(), 296);\n"
        "\n"
        "    let classes: Vec<u8> = (0..2048)\n"
        "        .map(|j| {\n"
        "            if j < 1024 {\n"
        "                if active(j) { 2 } else { 0 }\n"
        "            } else if selected(j - 1024) {\n"
        "                1\n"
        "            } else {\n"
        "                0\n"
        "            }\n"
        "        })\n"
        "        .collect();",
        "    let (indiv, batch) = build_single_rows_f5(w, weights, alpha, queries);\n"
        "    let mut m = Vec::with_capacity(3 * indiv.len() + batch.len());\n"
        "    for row in &indiv {\n"
        "        individual_hhd(&mut m, row);\n"
        "    }\n"
        "    for row in &batch {\n"
        "        batched_hhd(&mut m, row, gamma);\n"
        "    }\n"
        "    assert_eq!(m.len(), 374);\n"
        "\n"
        "    let classes: Vec<u8> = (0..3072)\n"
        "        .map(|j| {\n"
        "            if j < 2048 {\n"
        "                if active(j % 1024) { 2 } else { 0 }\n"
        "            } else if selected(j - 2048) {\n"
        "                1\n"
        "            } else {\n"
        "                0\n"
        "            }\n"
        "        })\n"
        "        .collect();",
    )
    s = rep_once(s, "    assert_eq!(rows.len(), 221);", "    assert_eq!(rows.len(), 222);")
    path.write_text(s)


def patch_prover_rs(path: Path) -> None:
    s = path.read_text()
    s = rep_once(
        s,
        "use crate::f5w24_format::{\n"
        "    encode_record_f5, C1_LEAF_BYTES, C1_POINT_BYTES, C2_LEAF_BYTES, COLS, DOMAIN_TAG, F_BYTES,\n"
        "    FOLDED_LEAF_BYTES, MAGIC, OFF_CERTIFICATE, QUERIES, SLOT_NODES,\n"
        "};",
        "use crate::f5w24_format::{\n"
        "    encode_record_f5, C1_LEAF_BYTES, C1_POINT_BYTES, C2_LEAF_BYTES, C2_POINT_BYTES, COLS, DOMAIN_TAG, F_BYTES,\n"
        "    FOLDED_LEAF_BYTES, MAGIC, OFF_CERTIFICATE, QUERIES, SLOT_NODES,\n"
        "};",
    )
    s = rep_once(
        s,
        "fn derive_balanced_h_padding<H: Digest32>(\n"
        "    hash: H,\n"
        "    nonce: &[u8; 32],\n"
        "    ctx_bytes: &[u8],\n"
        "    masks: &[u16; 64],\n"
        ") -> [F; 1024] {\n"
        "    let mut pad = derive_f5_column(hash, b\"UNPROVED:V2:F5W24:H-PAD\", nonce, ctx_bytes);",
        "fn derive_balanced_h_padding<H: Digest32>(\n"
        "    hash: H,\n"
        "    domain_sep: &[u8],\n"
        "    nonce: &[u8; 32],\n"
        "    ctx_bytes: &[u8],\n"
        "    masks: &[u16; 64],\n"
        ") -> [F; 1024] {\n"
        "    let mut pad = derive_f5_column(hash, domain_sep, nonce, ctx_bytes);",
    )
    s = rep_once(s, "        let row = 15 + round as u8;", "        let row = 17 + round as u8;")
    s = rep_once(
        s,
        "fn commit_c2_f5<H: Digest32>(\n"
        "    hash: H,\n"
        "    domain: &EncodingDomainF5,\n"
        "    h_coeffs: &[F; 1024],\n"
        "    salts: &[[u8; 32]],\n"
        ") -> Result<BinaryTree, Error> {\n"
        "    let mut leaves = filled(FIBRE_COUNT, [0u8; 32]).map_err(|_| Error::Allocation)?;\n"
        "    for start in (0..FIBRE_COUNT).step_by(BLOCK) {\n"
        "        let end = start + BLOCK;\n"
        "        let part = domain.slice_block(start, end);\n"
        "        let h_word = part.encode(h_coeffs)?;\n"
        "        let mut leaf_buf = [0u8; C2_LEAF_BYTES];\n"
        "        for u in 0..BLOCK {\n"
        "            for s in 0..4 {\n"
        "                leaf_buf[20 * s..20 * (s + 1)].copy_from_slice(&h_word[4 * u + s].to_le_bytes());\n"
        "            }\n"
        "            leaves[start + u] =\n"
        "                private_leaf_hash_with_digest(hash, merkle::C2_TAG, &leaf_buf, &salts[start + u]);\n"
        "        }\n"
        "    }\n"
        "    BinaryTree::new(hash, leaves).ok_or(Error::Allocation)\n"
        "}",
        "fn commit_c2_f5<H: Digest32>(\n"
        "    hash: H,\n"
        "    domain: &EncodingDomainF5,\n"
        "    h1_coeffs: &[F; 1024],\n"
        "    h2_coeffs: &[F; 1024],\n"
        "    salts: &[[u8; 32]],\n"
        ") -> Result<BinaryTree, Error> {\n"
        "    let mut leaves = filled(FIBRE_COUNT, [0u8; 32]).map_err(|_| Error::Allocation)?;\n"
        "    for start in (0..FIBRE_COUNT).step_by(BLOCK) {\n"
        "        let end = start + BLOCK;\n"
        "        let part = domain.slice_block(start, end);\n"
        "        let h1_word = part.encode(h1_coeffs)?;\n"
        "        let h2_word = part.encode(h2_coeffs)?;\n"
        "        let mut leaf_buf = [0u8; C2_LEAF_BYTES];\n"
        "        for u in 0..BLOCK {\n"
        "            for s in 0..4 {\n"
        "                let off = s * C2_POINT_BYTES;\n"
        "                leaf_buf[off..off + 20].copy_from_slice(&h1_word[4 * u + s].to_le_bytes());\n"
        "                leaf_buf[off + 20..off + 40].copy_from_slice(&h2_word[4 * u + s].to_le_bytes());\n"
        "            }\n"
        "            leaves[start + u] =\n"
        "                private_leaf_hash_with_digest(hash, merkle::C2_TAG, &leaf_buf, &salts[start + u]);\n"
        "        }\n"
        "    }\n"
        "    BinaryTree::new(hash, leaves).ok_or(Error::Allocation)\n"
        "}",
    )
    s = rep_once(
        s,
        "fn open_fibre_f5(\n"
        "    u: FibreIndex,\n"
        "    base_coeffs: &[[M31; 1024]; 27],\n"
        "    h_coeffs: &[F; 1024],\n"
        "    d_coeffs: &[F; 1024],\n"
        ") -> ([u8; C1_LEAF_BYTES], [u8; C2_LEAF_BYTES]) {",
        "fn open_fibre_f5(\n"
        "    u: FibreIndex,\n"
        "    base_coeffs: &[[M31; 1024]; 27],\n"
        "    h1_coeffs: &[F; 1024],\n"
        "    h2_coeffs: &[F; 1024],\n"
        "    d_coeffs: &[F; 1024],\n"
        ") -> ([u8; C1_LEAF_BYTES], [u8; C2_LEAF_BYTES]) {",
    )
    s = rep_once(
        s,
        "    let h_vals = eval_f_col(h_coeffs);\n"
        "    let mut c2_buf = [0u8; C2_LEAF_BYTES];\n"
        "    for s in 0..4 {\n"
        "        c2_buf[20 * s..20 * (s + 1)].copy_from_slice(&h_vals[s].to_le_bytes());\n"
        "    }",
        "    let h1_vals = eval_f_col(h1_coeffs);\n"
        "    let h2_vals = eval_f_col(h2_coeffs);\n"
        "    let mut c2_buf = [0u8; C2_LEAF_BYTES];\n"
        "    for s in 0..4 {\n"
        "        let off = s * C2_POINT_BYTES;\n"
        "        c2_buf[off..off + 20].copy_from_slice(&h1_vals[s].to_le_bytes());\n"
        "        c2_buf[off + 20..off + 40].copy_from_slice(&h2_vals[s].to_le_bytes());\n"
        "    }",
    )
    s = rep_once(
        s,
        "    let d_rows = derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks);\n"
        "    let h_pad_rows = derive_balanced_h_padding(hash, &private_col_seed, &ctx_bytes, &masks);",
        "    let d_rows = derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks);\n"
        "    let h1_pad_rows = derive_balanced_h_padding(hash, b\"UNPROVED:V2:F5H:H1-PAD\", &private_col_seed, &ctx_bytes, &masks);\n"
        "    let h2_pad_rows = derive_balanced_h_padding(hash, b\"UNPROVED:V2:F5H:H2-PAD\", &private_col_seed, &ctx_bytes, &masks);",
    )
    s = rep_once(
        s,
        "    let mut wide = [F::ZERO; 15];\n"
        "    wide[13] = absorb_sample(0, &[], &mut state, &mut sem_bytes)?; // lambda\n"
        "    wide[14] = absorb_sample(1, &[], &mut state, &mut sem_bytes)?; // chi\n"
        "\n"
        "    let variant24 = match public.payment {\n"
        "        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,\n"
        "        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,\n"
        "    };\n"
        "    let h_active = build_copy_helper_f5w24(\n"
        "        &noised.state,\n"
        "        public.transition.live_snapshot.next_pair_index,\n"
        "        variant24,\n"
        "        wide[13],\n"
        "        wide[14],\n"
        "    );\n"
        "    let h_rows: [F; 1024] = core::array::from_fn(|r| h_active[r].add(h_pad_rows[r]));\n"
        "    let h_coeffs = Variant::S2.coefficients(&h_rows);\n"
        "    let c2_tree = commit_c2_f5(hash, domain, &h_coeffs, &c2_salts)?;\n"
        "    let c2_root = c2_tree.root();\n"
        "\n"
        "    wide[12] = absorb_sample(2, &c2_root, &mut state, &mut sem_bytes)?; // theta\n"
        "    for row in 3..14u8 {\n"
        "        wide[(row - 3) as usize] = absorb_sample(row, &[], &mut state, &mut sem_bytes)?;\n"
        "    }\n"
        "\n"
        "    let mask_sum = cube_sum_f(&d_coeffs);\n"
        "    wide[11] = absorb_sample(14, &mask_sum.to_le_bytes(), &mut state, &mut sem_bytes)?; // eta\n"
        "\n"
        "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 27 {\n"
        "            base_rows[l].iter().map(|&v| F::from_m31(v)).collect()\n"
        "        } else if l == 27 {\n"
        "            h_rows.to_vec()\n"
        "        } else {\n"
        "            d_rows.to_vec()\n"
        "        }\n"
        "    });",
        "    let mut wide = [F::ZERO; 17];\n"
        "    wide[13] = absorb_sample(0, &[], &mut state, &mut sem_bytes)?; // lambda1\n"
        "    wide[14] = absorb_sample(1, &[], &mut state, &mut sem_bytes)?; // chi1\n"
        "    wide[15] = absorb_sample(2, &[], &mut state, &mut sem_bytes)?; // lambda2\n"
        "    wide[16] = absorb_sample(3, &[], &mut state, &mut sem_bytes)?; // chi2\n"
        "\n"
        "    let variant24 = match public.payment {\n"
        "        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,\n"
        "        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,\n"
        "    };\n"
        "    let h1_active = build_copy_helper_f5w24(\n"
        "        &noised.state,\n"
        "        public.transition.live_snapshot.next_pair_index,\n"
        "        variant24,\n"
        "        wide[13],\n"
        "        wide[14],\n"
        "    );\n"
        "    let h2_active = build_copy_helper_f5w24(\n"
        "        &noised.state,\n"
        "        public.transition.live_snapshot.next_pair_index,\n"
        "        variant24,\n"
        "        wide[15],\n"
        "        wide[16],\n"
        "    );\n"
        "    let h1_rows: [F; 1024] = core::array::from_fn(|r| h1_active[r].add(h1_pad_rows[r]));\n"
        "    let h2_rows: [F; 1024] = core::array::from_fn(|r| h2_active[r].add(h2_pad_rows[r]));\n"
        "    let h1_coeffs = Variant::S2.coefficients(&h1_rows);\n"
        "    let h2_coeffs = Variant::S2.coefficients(&h2_rows);\n"
        "    let c2_tree = commit_c2_f5(hash, domain, &h1_coeffs, &h2_coeffs, &c2_salts)?;\n"
        "    let c2_root = c2_tree.root();\n"
        "\n"
        "    wide[12] = absorb_sample(4, &c2_root, &mut state, &mut sem_bytes)?; // theta\n"
        "    for row in 5..16u8 {\n"
        "        wide[(row - 5) as usize] = absorb_sample(row, &[], &mut state, &mut sem_bytes)?;\n"
        "    }\n"
        "\n"
        "    let mask_sum = cube_sum_f(&d_coeffs);\n"
        "    wide[11] = absorb_sample(16, &mask_sum.to_le_bytes(), &mut state, &mut sem_bytes)?; // eta\n"
        "\n"
        "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 27 {\n"
        "            base_rows[l].iter().map(|&v| F::from_m31(v)).collect()\n"
        "        } else if l == 27 {\n"
        "            h1_rows.to_vec()\n"
        "        } else if l == 28 {\n"
        "            h2_rows.to_vec()\n"
        "        } else {\n"
        "            d_rows.to_vec()\n"
        "        }\n"
        "    });",
    )
    s = rep_once(
        s,
        "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 27 {\n"
        "            core::array::from_fn(|j| F::from_m31(base_coeffs[l][j]))\n"
        "        } else if l == 27 {\n"
        "            h_coeffs\n"
        "        } else {\n"
        "            d_coeffs\n"
        "        }\n"
        "    });",
        "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 27 {\n"
        "            core::array::from_fn(|j| F::from_m31(base_coeffs[l][j]))\n"
        "        } else if l == 27 {\n"
        "            h1_coeffs\n"
        "        } else if l == 28 {\n"
        "            h2_coeffs\n"
        "        } else {\n"
        "            d_coeffs\n"
        "        }\n"
        "    });",
    )
    s = rep_once(s, "debug_assert_eq!(mask_at(&alpha), extras[28]);", "debug_assert_eq!(mask_at(&alpha), extras[29]);")
    s = rep_once(
        s,
        "    let rec25 = encode_record_f5(25, &payload25)?;\n"
        "    let (z0, state1) = sample_ood_f_one(state, 25, &rec25, hash).ok_or(Error::Rejected)?;\n"
        "    sem_bytes.extend_from_slice(&rec25);\n"
        "\n"
        "    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {\n"
        "        let p = Point { x: pt.x, y: pt.y };\n"
        "        core::array::from_fn(|l| eval_message(&all_coeffs[l], p))\n"
        "    };\n"
        "    let endpoint = eval_at_ood(z0);\n"
        "    let rec26 = encode_record_f5(26, &encode_f_slice(&endpoint))?;\n"
        "    let (z1, state2) = sample_ood_f_one(state1, 26, &rec26, hash).ok_or(Error::Rejected)?;\n"
        "    if z0 == z1 {\n"
        "        return Err(Error::Rejected);\n"
        "    }\n"
        "    sem_bytes.extend_from_slice(&rec26);\n"
        "    debug_assert_eq!(sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);\n"
        "\n"
        "    let y1 = eval_at_ood(z1);\n"
        "    let y1_bytes = encode_f_slice(&y1);\n"
        "\n"
        "    let mut t = TranscriptF5::new(hash, state2, Variant::S2);\n"
        "    let gamma = t.scalar_f(27, &y1_bytes, true);\n"
        "    let gp = powers_f::<COLS>(gamma);\n"
        "\n"
        "    let mut q = vec![F::ZERO; 1024];\n"
        "    for j in 0..1024 {\n"
        "        let mut acc = all_coeffs[0][j];\n"
        "        for l in 1..COLS {\n"
        "            acc = acc.add(gp[l].mul(all_coeffs[l][j]));\n"
        "        }\n"
        "        q[j] = acc;\n"
        "    }\n"
        "\n"
        "    let w = PointWeightsF5W24::new(alpha, &[z0, z1])?;\n"
        "    let mut inactive = F::ZERO;\n"
        "    for j in 0..1024 {\n"
        "        let w0 = w.raw(0, j);\n"
        "        if w0 != F::ZERO {\n"
        "            inactive = inactive.add(q[j]);\n"
        "        }\n"
        "    }\n"
        "    debug_assert_eq!(inactive, F::ZERO, \"all 27 base columns, H, and D must be inactive-balanced\");\n"
        "    let inactive_bytes = inactive.to_le_bytes();\n"
        "    let kappa = t.scalar_f(28, &inactive_bytes, false);\n"
        "    let weights = w.materialize(kappa);\n"
        "    let c0 = round_poly_f5(&q, &weights);\n"
        "    let c0_bytes = encode_f_slice(&c0);\n"
        "    let alpha0 = t.scalar_f(29, &c0_bytes, false);\n"
        "    let q1 = fold_f5(&q, alpha0, false);\n"
        "    let w1 = fold_f5(&weights, alpha0, true);\n"
        "\n"
        "    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salts)?;\n"
        "    let folded_root = folded_tree.root();\n"
        "    let c1 = round_poly_f5(&q1, &w1);\n"
        "    let c1_bytes = encode_f_slice(&c1);\n"
        "    let mut payload30 = Vec::with_capacity(32 + c1_bytes.len());\n"
        "    payload30.extend_from_slice(&folded_root);\n"
        "    payload30.extend_from_slice(&c1_bytes);\n"
        "    let alpha1 = t.scalar_f(30, &payload30, false);\n"
        "\n"
        "    let final_message = fold_f5(&q1, alpha1, false);\n"
        "    let final_bytes = encode_f_slice(&final_message);\n"
        "    let queries = t.queries(31, &final_bytes)?;\n"
        "    let _rho = t.scalar_f(32, &[], false);\n"
        "\n"
        "    // Active F-linear rank guard on (H, D) AND per-column M31 trace_guard on all 27 base columns!\n"
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);\n"
        "    if !hiding_rank_f5(rank_triple) {\n"
        "        return Err(Error::Rejected);\n"
        "    }\n"
        "    let _base_trace_ranks = trace_guard_w24(&w, &queries, 2)?;",
        "    let rec27 = encode_record_f5(27, &payload25)?;\n"
        "    let (z0, state1) = sample_ood_f_one(state, 27, &rec27, hash).ok_or(Error::Rejected)?;\n"
        "    sem_bytes.extend_from_slice(&rec27);\n"
        "\n"
        "    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {\n"
        "        let p = Point { x: pt.x, y: pt.y };\n"
        "        core::array::from_fn(|l| eval_message(&all_coeffs[l], p))\n"
        "    };\n"
        "    let ep0 = eval_at_ood(z0);\n"
        "    let rec28 = encode_record_f5(28, &encode_f_slice(&ep0))?;\n"
        "    let (z1, state2) = sample_ood_f_one(state1, 28, &rec28, hash).ok_or(Error::Rejected)?;\n"
        "    if z0 == z1 {\n"
        "        return Err(Error::Rejected);\n"
        "    }\n"
        "    sem_bytes.extend_from_slice(&rec28);\n"
        "\n"
        "    let ep1 = eval_at_ood(z1);\n"
        "    let rec29 = encode_record_f5(29, &encode_f_slice(&ep1))?;\n"
        "    let (z2, state3) = sample_ood_f_one(state2, 29, &rec29, hash).ok_or(Error::Rejected)?;\n"
        "    if z2 == z0 || z2 == z1 {\n"
        "        return Err(Error::Rejected);\n"
        "    }\n"
        "    sem_bytes.extend_from_slice(&rec29);\n"
        "    debug_assert_eq!(sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);\n"
        "\n"
        "    let y2 = eval_at_ood(z2);\n"
        "    let y1_bytes = encode_f_slice(&y2);\n"
        "\n"
        "    let mut t = TranscriptF5::new(hash, state3, Variant::S2);\n"
        "    let gamma = t.scalar_f(30, &y1_bytes, true);\n"
        "    let gp = powers_f::<COLS>(gamma);\n"
        "\n"
        "    let mut q = vec![F::ZERO; 1024];\n"
        "    for j in 0..1024 {\n"
        "        let mut acc = all_coeffs[0][j];\n"
        "        for l in 1..COLS {\n"
        "            acc = acc.add(gp[l].mul(all_coeffs[l][j]));\n"
        "        }\n"
        "        q[j] = acc;\n"
        "    }\n"
        "\n"
        "    let w = PointWeightsF5W24::new(alpha, &[z0, z1, z2])?;\n"
        "    let mut inactive = F::ZERO;\n"
        "    for j in 0..1024 {\n"
        "        let w0 = w.raw(0, j);\n"
        "        if w0 != F::ZERO {\n"
        "            inactive = inactive.add(q[j]);\n"
        "        }\n"
        "    }\n"
        "    debug_assert_eq!(inactive, F::ZERO, \"all 27 base columns, H1, H2, and D must be inactive-balanced\");\n"
        "    let inactive_bytes = inactive.to_le_bytes();\n"
        "    let kappa = t.scalar_f(31, &inactive_bytes, false);\n"
        "    let weights = w.materialize(kappa);\n"
        "    let c0 = round_poly_f5(&q, &weights);\n"
        "    let c0_bytes = encode_f_slice(&c0);\n"
        "    let alpha0 = t.scalar_f(32, &c0_bytes, false);\n"
        "    let q1 = fold_f5(&q, alpha0, false);\n"
        "    let w1 = fold_f5(&weights, alpha0, true);\n"
        "\n"
        "    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salts)?;\n"
        "    let folded_root = folded_tree.root();\n"
        "    let c1 = round_poly_f5(&q1, &w1);\n"
        "    let c1_bytes = encode_f_slice(&c1);\n"
        "    let mut payload33 = Vec::with_capacity(32 + c1_bytes.len());\n"
        "    payload33.extend_from_slice(&folded_root);\n"
        "    payload33.extend_from_slice(&c1_bytes);\n"
        "    let alpha1 = t.scalar_f(33, &payload33, false);\n"
        "\n"
        "    let final_message = fold_f5(&q1, alpha1, false);\n"
        "    let final_bytes = encode_f_slice(&final_message);\n"
        "    let queries = t.queries(34, &final_bytes)?;\n"
        "    let _rho = t.scalar_f(35, &[], false);\n"
        "\n"
        "    // Active F-linear rank guard on (H1, H2, D) AND per-column M31 trace_guard on all 27 base columns!\n"
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);\n"
        "    if !hiding_rank_f5(rank_triple) {\n"
        "        return Err(Error::Rejected);\n"
        "    }\n"
        "    let _base_trace_ranks = trace_guard_w24(&w, &queries, 3)?;",
    )
    s = rep_once(
        s,
        "        let (c1_leaf, c2_leaf) = open_fibre_f5(u, &base_coeffs, &h_coeffs, &d_coeffs);",
        "        let (c1_leaf, c2_leaf) = open_fibre_f5(u, &base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs);",
    )
    path.write_text(s)


def main() -> None:
    stmt_v1 = Path("crates/aspis-statement/src/pool_v1")
    probe_src = Path("crates/aspis-r1-cost-probe/src")

    patch_copy_rs(stmt_v1 / "f5w24_copy.rs")
    patch_terminal_rs(stmt_v1 / "f5w24_terminal.rs")
    patch_format_rs(probe_src / "f5w24_format.rs")
    patch_weights_rs(probe_src / "f5w24_weights.rs")
    patch_verify_rs(probe_src / "f5w24_verify.rs")
    patch_one_tx_rs(probe_src / "f5w24_one_tx.rs")
    patch_rank_rs(probe_src / "f5w24_rank.rs")
    patch_prover_rs(probe_src / "f5w24_prover.rs")
    print("Applied f5h_security.py cleanly (COLS=30, dual copy H1/H2, 3 OOD draws, PROOF_BYTES=98146).")


if __name__ == "__main__":
    main()
