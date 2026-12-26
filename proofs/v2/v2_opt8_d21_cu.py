#!/usr/bin/env python3
"""Protocol-preserving SBF v3 CU optimisation overlay (`opt8`) for 2^21, q=21.

Preserves every proof byte, transcript preimage, Merkle tag, delayed-reduction
bound, and verification/settlement check bit-for-bit while reducing SBF v3 CU
so even the worst-case binary multiproof ([347,347,307] siblings, 1,061 parents)
on the heaviest pool path (SPL-withdrawal-fee37 + rollover + prefunded marker)
retains comfortable headroom well above 5,000 CU.

Changes (all algebraically exact, zero protocol change):
  1. `f5w24_one_tx.rs`:
     - Transpose `ProjectedF5::circle` to `Box<[[F; QUERIES]; 4]>` so `lane_vals_f`
       reads contiguous `&[F; QUERIES]` with `chunks_exact(3)` (zero bounds checks
       and zero dead tail loop at QUERIES = 21) and `openings.chunks_exact(OPENING_BYTES)`.
     - Lazy-u64 4-point butterfly in `line_sums_half_g` (eliminates 252 intermediate
       `F::add`/`sub` calls across lo/hi halves; single `red1` per output limb).
     - Shell sort (gaps `[9, 4, 1]`) in `merged_keys_f5` (reduces worst-case swaps
       from 210 to < 60).
  2. `f5w24_poseidon.rs`:
     - Fuse Plonky3 8-add MDS-4 with column-sum accumulation in `external_linear_lazy_24_f`
       with a single `red1` pass (max input 49*(P-1) << P*2^31).
  3. `f5w24_copy.rs`:
     - Lazy-u64 accumulation for `scratch` (max 266*(P-1) << P*2^31) and `pat_sel`
       (`mul_raw` + single `red1` per active pattern) in `evaluate_pair_with_selectors_24`.
  4. `f5w24_terminal.rs`:
     - Reuse the 15 already-computed `val.square().sub(val)` entries (`z[3..10]` and
       `succ_z[2..10]`) between `range` and `partial` in `add_value_lanes_24`.
  5. `f5w24_verify.rs`:
     - Decode the 27 coefficients once into a stack array in `wide_round_f5` instead
       of re-decoding unaligned bytes during the Horner loop (saves 5,400 byte loads).
"""

from pathlib import Path
import sys


def rep_once(s: str, old: str, new: str, label: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def patch_one_tx(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    s = p.read_text()

    # 1a. Transpose circle in ProjectedF5 and projected_f5
    s = rep_once(
        s,
        "struct ProjectedF5 {\n"
        "    circle: Vec<[F; 4]>,\n"
        "    line: Vec<[F; 2]>,\n"
        "}\n\n"
        "#[inline(never)]\n"
        "fn projected_f5(w: &[F; QUERIES], geo: &QueryGeometryF5) -> Result<ProjectedF5, Error> {\n"
        "    let mut circle = Vec::with_capacity(QUERIES);\n"
        "    let mut line = Vec::with_capacity(QUERIES);\n"
        "    for i in 0..QUERIES {\n"
        "        let [ix, iy, _, _, lz] = geo.inverses[i];\n"
        "        let r = w[i].mul_m31(QUARTER);\n"
        "        let ixiy = ix.mul(iy);\n"
        "        circle.push([r, r.mul_m31(iy), r.mul_m31(ix), r.mul_m31(ixiy)]);\n"
        "        line.push([r, r.mul_m31(lz)]);\n"
        "    }\n"
        "    Ok(ProjectedF5 { circle, line })\n"
        "}",
        "struct ProjectedF5 {\n"
        "    circle: alloc::boxed::Box<[[F; QUERIES]; 4]>,\n"
        "    line: Vec<[F; 2]>,\n"
        "}\n\n"
        "#[inline(never)]\n"
        "fn projected_f5(w: &[F; QUERIES], geo: &QueryGeometryF5) -> Result<ProjectedF5, Error> {\n"
        "    let mut circle = alloc::boxed::Box::new([[F::ZERO; QUERIES]; 4]);\n"
        "    let mut line = Vec::with_capacity(QUERIES);\n"
        "    for i in 0..QUERIES {\n"
        "        let [ix, iy, _, _, lz] = geo.inverses[i];\n"
        "        let r = w[i].mul_m31(QUARTER);\n"
        "        let ixiy = ix.mul(iy);\n"
        "        circle[0][i] = r;\n"
        "        circle[1][i] = r.mul_m31(iy);\n"
        "        circle[2][i] = r.mul_m31(ix);\n"
        "        circle[3][i] = r.mul_m31(ixiy);\n"
        "        line.push([r, r.mul_m31(lz)]);\n"
        "    }\n"
        "    Ok(ProjectedF5 { circle, line })\n"
        "}",
        "one_tx projected_f5",
    )

    # 1b. Contiguous chunks_exact(3) lane_vals_f + ext_col_vals_f + joint_base_g signature
    s = rep_once(
        s,
        "#[inline(never)]\n"
        "fn lane_vals_f<const STRIDE: usize>(\n"
        "    openings: &[u8],\n"
        "    at: usize,\n"
        "    circle: &[[F; 4]; QUERIES],\n"
        ") -> [F; 4] {\n"
        "    let mut m0 = [0u32; QUERIES];\n"
        "    let mut m1 = [0u32; QUERIES];\n"
        "    let mut m2 = [0u32; QUERIES];\n"
        "    let mut m3 = [0u32; QUERIES];\n"
        "    let mut i = 0usize;\n"
        "    let mut base = at;\n"
        "    while i < QUERIES {\n"
        "        let q = &openings[base..base + 3 * STRIDE + 4];\n"
        "        let v0 = u32::from_le_bytes([q[0], q[1], q[2], q[3]]) as u64;\n"
        "        let v1 = u32::from_le_bytes([q[STRIDE], q[STRIDE + 1], q[STRIDE + 2], q[STRIDE + 3]]) as u64;\n"
        "        let v2 = u32::from_le_bytes([q[2 * STRIDE], q[2 * STRIDE + 1], q[2 * STRIDE + 2], q[2 * STRIDE + 3]]) as u64;\n"
        "        let v3 = u32::from_le_bytes([q[3 * STRIDE], q[3 * STRIDE + 1], q[3 * STRIDE + 2], q[3 * STRIDE + 3]]) as u64;\n"
        "        let u = v0 + v1;\n"
        "        let w = v2 + v3;\n"
        "        let x = v0 + P_U64 - v1;\n"
        "        let y = v3 + P_U64 - v2;\n"
        "        m0[i] = fold_m31(u + w) as u32;\n"
        "        m1[i] = fold_m31(x + y) as u32;\n"
        "        m2[i] = fold_m31(u + 2 * P_U64 - w) as u32;\n"
        "        m3[i] = fold_m31(x + 2 * P_U64 - y) as u32;\n"
        "        base += OPENING_BYTES;\n"
        "        i += 1;\n"
        "    }\n"
        "    let ms = [&m0, &m1, &m2, &m3];\n"
        "    let mut out = [F::ZERO; 4];\n"
        "    let mut k = 0usize;\n"
        "    while k < 4 {\n"
        "        let mk = ms[k];\n"
        "        let (mut s0, mut s1, mut s2, mut s3, mut s4) = (0u64, 0u64, 0u64, 0u64, 0u64);\n"
        "        let mut idx = 0usize;\n"
        "        while idx + 3 <= QUERIES {\n"
        "            let c = circle[idx][k].0;\n"
        "            let m = mk[idx] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n\n"
        "            let c = circle[idx + 1][k].0;\n"
        "            let m = mk[idx + 1] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n\n"
        "            let c = circle[idx + 2][k].0;\n"
        "            let m = mk[idx + 2] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n\n"
        "            s0 = fold_m31(s0);\n"
        "            s1 = fold_m31(s1);\n"
        "            s2 = fold_m31(s2);\n"
        "            s3 = fold_m31(s3);\n"
        "            s4 = fold_m31(s4);\n"
        "            idx += 3;\n"
        "        }\n"
        "        while idx < QUERIES {\n"
        "            let c = circle[idx][k].0;\n"
        "            let m = mk[idx] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n"
        "            idx += 1;\n"
        "        }\n\n"
        "        out[k] = F([\n"
        "            red_u64(s0),\n"
        "            red_u64(s1),\n"
        "            red_u64(s2),\n"
        "            red_u64(s3),\n"
        "            red_u64(s4),\n"
        "        ]);\n"
        "        k += 1;\n"
        "    }\n"
        "    out\n"
        "}\n\n"
        "#[inline(never)]\n"
        "fn ext_col_vals_f<const STRIDE: usize>(\n"
        "    openings: &[u8],\n"
        "    base_at: usize,\n"
        "    circle: &[[F; 4]; QUERIES],\n"
        ") -> [F; 4] {",
        "#[inline(never)]\n"
        "fn lane_vals_f<const STRIDE: usize>(\n"
        "    openings: &[u8],\n"
        "    at: usize,\n"
        "    circle: &[[F; QUERIES]; 4],\n"
        ") -> [F; 4] {\n"
        "    let mut m0 = [0u32; QUERIES];\n"
        "    let mut m1 = [0u32; QUERIES];\n"
        "    let mut m2 = [0u32; QUERIES];\n"
        "    let mut m3 = [0u32; QUERIES];\n"
        "    for (i, chunk) in openings.chunks_exact(OPENING_BYTES).take(QUERIES).enumerate() {\n"
        "        let q = &chunk[at..at + 3 * STRIDE + 4];\n"
        "        let v0 = u32::from_le_bytes([q[0], q[1], q[2], q[3]]) as u64;\n"
        "        let v1 = u32::from_le_bytes([q[STRIDE], q[STRIDE + 1], q[STRIDE + 2], q[STRIDE + 3]]) as u64;\n"
        "        let v2 = u32::from_le_bytes([q[2 * STRIDE], q[2 * STRIDE + 1], q[2 * STRIDE + 2], q[2 * STRIDE + 3]]) as u64;\n"
        "        let v3 = u32::from_le_bytes([q[3 * STRIDE], q[3 * STRIDE + 1], q[3 * STRIDE + 2], q[3 * STRIDE + 3]]) as u64;\n"
        "        let u = v0 + v1;\n"
        "        let w = v2 + v3;\n"
        "        let x = v0 + P_U64 - v1;\n"
        "        let y = v3 + P_U64 - v2;\n"
        "        m0[i] = fold_m31(u + w) as u32;\n"
        "        m1[i] = fold_m31(x + y) as u32;\n"
        "        m2[i] = fold_m31(u + 2 * P_U64 - w) as u32;\n"
        "        m3[i] = fold_m31(x + 2 * P_U64 - y) as u32;\n"
        "    }\n"
        "    let ms = [&m0, &m1, &m2, &m3];\n"
        "    let mut out = [F::ZERO; 4];\n"
        "    let mut k = 0usize;\n"
        "    while k < 4 {\n"
        "        let ck = &circle[k];\n"
        "        let mk = ms[k];\n"
        "        let (mut s0, mut s1, mut s2, mut s3, mut s4) = (0u64, 0u64, 0u64, 0u64, 0u64);\n"
        "        let mut c_chunks = ck.chunks_exact(3);\n"
        "        let mut m_chunks = mk.chunks_exact(3);\n"
        "        for (cc, mm) in (&mut c_chunks).zip(&mut m_chunks) {\n"
        "            let c = cc[0].0;\n"
        "            let m = mm[0] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n\n"
        "            let c = cc[1].0;\n"
        "            let m = mm[1] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n\n"
        "            let c = cc[2].0;\n"
        "            let m = mm[2] as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n\n"
        "            s0 = fold_m31(s0);\n"
        "            s1 = fold_m31(s1);\n"
        "            s2 = fold_m31(s2);\n"
        "            s3 = fold_m31(s3);\n"
        "            s4 = fold_m31(s4);\n"
        "        }\n"
        "        for (c_el, &m_el) in c_chunks.remainder().iter().zip(m_chunks.remainder()) {\n"
        "            let c = c_el.0;\n"
        "            let m = m_el as u64;\n"
        "            s0 += c[0] as u64 * m;\n"
        "            s1 += c[1] as u64 * m;\n"
        "            s2 += c[2] as u64 * m;\n"
        "            s3 += c[3] as u64 * m;\n"
        "            s4 += c[4] as u64 * m;\n"
        "        }\n\n"
        "        out[k] = F([\n"
        "            red_u64(s0),\n"
        "            red_u64(s1),\n"
        "            red_u64(s2),\n"
        "            red_u64(s3),\n"
        "            red_u64(s4),\n"
        "        ]);\n"
        "        k += 1;\n"
        "    }\n"
        "    out\n"
        "}\n\n"
        "#[inline(never)]\n"
        "fn ext_col_vals_f<const STRIDE: usize>(\n"
        "    openings: &[u8],\n"
        "    base_at: usize,\n"
        "    circle: &[[F; QUERIES]; 4],\n"
        ") -> [F; 4] {",
        "one_tx lane_vals_f",
    )

    s = rep_once(
        s,
        "pub fn joint_base_g(\n"
        "    openings: &[u8],\n"
        "    g: &[G; COLS],\n"
        "    circle: &[[F; 4]],\n"
        ") -> Result<[G; 4], Error> {\n"
        "    if openings.len() != crate::f5w24_format::OPENINGS_BYTES {\n"
        "        return Err(Error::Parse);\n"
        "    }\n"
        "    let circle_arr: &[[F; 4]; QUERIES] = circle.try_into().map_err(|_| Error::Parse)?;",
        "pub fn joint_base_g(\n"
        "    openings: &[u8],\n"
        "    g: &[G; COLS],\n"
        "    circle: &[[F; QUERIES]; 4],\n"
        ") -> Result<[G; 4], Error> {\n"
        "    if openings.len() != crate::f5w24_format::OPENINGS_BYTES {\n"
        "        return Err(Error::Parse);\n"
        "    }\n"
        "    let circle_arr = circle;",
        "one_tx joint_base_g sig",
    )

    # 1c. Lazy u64 butterfly in line_sums_half_g
    s = rep_once(
        s,
        "        let [_, _, lx, ly, _] = geo.inverses[i];\n"
        "        let u = v0.add(v1);\n"
        "        let t = v2.add(v3);\n"
        "        let a = v0.sub(v1).mul_m31(lx);\n"
        "        let b = v3.sub(v2).mul_m31(ly);\n"
        "        terms[0][i] = u.add(t);\n"
        "        terms[1][i] = a.add(b);\n"
        "        terms[2][i] = u.sub(t);\n"
        "        terms[3][i] = a.sub(b);",
        "        let [_, _, lx, ly, _] = geo.inverses[i];\n"
        "        let lxu = lx.0 as u64;\n"
        "        let lyu = ly.0 as u64;\n"
        "        let (mut o0, mut o1, mut o2, mut o3) = ([0u32; 5], [0u32; 5], [0u32; 5], [0u32; 5]);\n"
        "        let mut l = 0usize;\n"
        "        while l < 5 {\n"
        "            let a0 = v0.0[l] as u64;\n"
        "            let a1 = v1.0[l] as u64;\n"
        "            let a2 = v2.0[l] as u64;\n"
        "            let a3 = v3.0[l] as u64;\n"
        "            let u = a0 + a1;\n"
        "            let t = a2 + a3;\n"
        "            let a = fold_m31((a0 + P_U64 - a1) * lxu);\n"
        "            let b = fold_m31((a3 + P_U64 - a2) * lyu);\n"
        "            o0[l] = aspis_core::field::quintic::red1(u + t);\n"
        "            o1[l] = aspis_core::field::quintic::red1(a + b);\n"
        "            o2[l] = aspis_core::field::quintic::red1(u + 2 * P_U64 - t);\n"
        "            o3[l] = aspis_core::field::quintic::red1(a + 4 * P_U64 - b);\n"
        "            l += 1;\n"
        "        }\n"
        "        terms[0][i] = F(o0);\n"
        "        terms[1][i] = F(o1);\n"
        "        terms[2][i] = F(o2);\n"
        "        terms[3][i] = F(o3);",
        "one_tx line_sums_half_g butterfly",
    )

    # 1d. Shell sort (gaps [9, 4, 1]) in merged_keys_f5
    s = rep_once(
        s,
        "    for i in 1..QUERIES {\n"
        "        let mut j = i;\n"
        "        while j > 0 && keys[j - 1] > keys[j] {\n"
        "            keys.swap(j - 1, j);\n"
        "            j -= 1;\n"
        "        }\n"
        "    }",
        "    for &gap in &[9usize, 4, 1] {\n"
        "        let mut i = gap;\n"
        "        while i < QUERIES {\n"
        "            let tmp = keys[i];\n"
        "            let mut j = i;\n"
        "            while j >= gap && keys[j - gap] > tmp {\n"
        "                keys[j] = keys[j - gap];\n"
        "                j -= gap;\n"
        "            }\n"
        "            keys[j] = tmp;\n"
        "            i += 1;\n"
        "        }\n"
        "    }",
        "one_tx merged_keys_f5 shell sort",
    )

    p.write_text(s)


def patch_poseidon(root: Path) -> None:
    p = root / "crates/aspis-statement/src/pool_v1/f5w24_poseidon.rs"
    s = p.read_text()

    s = rep_once(
        s,
        "#[inline(never)]\n"
        "pub fn external_linear_lazy_24_f(state: &mut [F; 24]) {\n"
        "    let mut g = 0;\n"
        "    while g < 6 {\n"
        "        let s = 4 * g;\n"
        "        let inp = [state[s].0, state[s + 1].0, state[s + 2].0, state[s + 3].0];\n"
        "        state[s] = mat4_row_f(&inp, 0);\n"
        "        state[s + 1] = mat4_row_f(&inp, 1);\n"
        "        state[s + 2] = mat4_row_f(&inp, 2);\n"
        "        state[s + 3] = mat4_row_f(&inp, 3);\n"
        "        g += 1;\n"
        "    }\n"
        "    let mut sums = [[0u64; 5]; 4];\n"
        "    let mut col = 0;\n"
        "    while col < 4 {\n"
        "        let mut limb = 0;\n"
        "        while limb < 5 {\n"
        "            sums[col][limb] = state[col].0[limb] as u64\n"
        "                + state[4 + col].0[limb] as u64\n"
        "                + state[8 + col].0[limb] as u64\n"
        "                + state[12 + col].0[limb] as u64\n"
        "                + state[16 + col].0[limb] as u64\n"
        "                + state[20 + col].0[limb] as u64;\n"
        "            limb += 1;\n"
        "        }\n"
        "        col += 1;\n"
        "    }\n"
        "    let mut idx = 0;\n"
        "    while idx < 24 {\n"
        "        let c = idx & 3;\n"
        "        let cur = state[idx].0;\n"
        "        let mut out = [0u32; 5];\n"
        "        let mut limb = 0;\n"
        "        while limb < 5 {\n"
        "            out[limb] = red1(cur[limb] as u64 + sums[c][limb]);\n"
        "            limb += 1;\n"
        "        }\n"
        "        state[idx] = F(out);\n"
        "        idx += 1;\n"
        "    }\n"
        "}",
        "#[inline(never)]\n"
        "pub fn external_linear_lazy_24_f(state: &mut [F; 24]) {\n"
        "    // Fused Plonky3 8-add MDS-4 + column-sum pass with single final red1\n"
        "    // (each raw entry <= 7*(P-1), sums <= 42*(P-1), total <= 49*(P-1) << P*2^31).\n"
        "    let mut raw = [[0u64; 5]; 24];\n"
        "    let mut sums = [[0u64; 5]; 4];\n"
        "    let mut g = 0;\n"
        "    while g < 6 {\n"
        "        let s = 4 * g;\n"
        "        let i0 = state[s].0;\n"
        "        let i1 = state[s + 1].0;\n"
        "        let i2 = state[s + 2].0;\n"
        "        let i3 = state[s + 3].0;\n"
        "        let mut l = 0;\n"
        "        while l < 5 {\n"
        "            let a = i0[l] as u64;\n"
        "            let b = i1[l] as u64;\n"
        "            let c = i2[l] as u64;\n"
        "            let d = i3[l] as u64;\n"
        "            let t01 = a + b;\n"
        "            let t23 = c + d;\n"
        "            let t0123 = t01 + t23;\n"
        "            let t01123 = t0123 + b;\n"
        "            let t01233 = t0123 + d;\n"
        "            let r0 = t01123 + t01;\n"
        "            let r1 = t01123 + 2 * c;\n"
        "            let r2 = t01233 + t23;\n"
        "            let r3 = t01233 + 2 * a;\n"
        "            raw[s][l] = r0;\n"
        "            raw[s + 1][l] = r1;\n"
        "            raw[s + 2][l] = r2;\n"
        "            raw[s + 3][l] = r3;\n"
        "            sums[0][l] += r0;\n"
        "            sums[1][l] += r1;\n"
        "            sums[2][l] += r2;\n"
        "            sums[3][l] += r3;\n"
        "            l += 1;\n"
        "        }\n"
        "        g += 1;\n"
        "    }\n"
        "    let mut idx = 0;\n"
        "    while idx < 24 {\n"
        "        let c = idx & 3;\n"
        "        let r = raw[idx];\n"
        "        let sc = sums[c];\n"
        "        state[idx] = F([\n"
        "            red1(r[0] + sc[0]),\n"
        "            red1(r[1] + sc[1]),\n"
        "            red1(r[2] + sc[2]),\n"
        "            red1(r[3] + sc[3]),\n"
        "            red1(r[4] + sc[4]),\n"
        "        ]);\n"
        "        idx += 1;\n"
        "    }\n"
        "}",
        "poseidon external_linear_lazy_24_f",
    )

    p.write_text(s)


def patch_copy(root: Path) -> None:
    p = root / "crates/aspis-statement/src/pool_v1/f5w24_copy.rs"
    s = p.read_text()

    s = rep_once(
        s,
        "    let mut scratch = vec![QM31::ZERO; N_SCRATCH];\n\n"
        "    let mut idx = 0usize;\n"
        "    while idx < COPY_LINKS_24_COUNT {\n"
        "        let link = COPY_LINKS_24[idx];\n"
        "        let active = link_weight_24(link.wk, link.wl, append_index, variant);\n"
        "        let ph = selectors.high[usize::from(link.p_row >> 4)];\n"
        "        let ch = selectors.high[usize::from(link.c_row >> 4)];\n"
        "        if active {\n"
        "            let pg = usize::from(link.p_gl);\n"
        "            let cg = usize::from(link.c_gl);\n"
        "            scratch[pg] = scratch[pg].add(ph);\n"
        "            scratch[cg] = scratch[cg].add(ch);\n"
        "        }\n"
        "        let ppg = N_GL + usize::from(link.p_gpl);\n"
        "        let cpg = N_GL + usize::from(link.c_gpl);\n"
        "        scratch[ppg] = scratch[ppg].add(ph);\n"
        "        scratch[cpg] = scratch[cpg].add(ch);\n"
        "        idx += 1;\n"
        "    }\n\n"
        "    let pat1 = pattern_values_windowed_24(openings, lambda1);",
        "    let mut scratch_raw = vec![[0u64; 5]; N_SCRATCH];\n"
        "    let mut idx = 0usize;\n"
        "    while idx < COPY_LINKS_24_COUNT {\n"
        "        let link = COPY_LINKS_24[idx];\n"
        "        let active = link_weight_24(link.wk, link.wl, append_index, variant);\n"
        "        let ph = selectors.high[usize::from(link.p_row >> 4)].0;\n"
        "        let ch = selectors.high[usize::from(link.c_row >> 4)].0;\n"
        "        if active {\n"
        "            let dst = &mut scratch_raw[usize::from(link.p_gl)];\n"
        "            dst[0] += ph[0] as u64; dst[1] += ph[1] as u64; dst[2] += ph[2] as u64; dst[3] += ph[3] as u64; dst[4] += ph[4] as u64;\n"
        "            let dst = &mut scratch_raw[usize::from(link.c_gl)];\n"
        "            dst[0] += ch[0] as u64; dst[1] += ch[1] as u64; dst[2] += ch[2] as u64; dst[3] += ch[3] as u64; dst[4] += ch[4] as u64;\n"
        "        }\n"
        "        let dst = &mut scratch_raw[N_GL + usize::from(link.p_gpl)];\n"
        "        dst[0] += ph[0] as u64; dst[1] += ph[1] as u64; dst[2] += ph[2] as u64; dst[3] += ph[3] as u64; dst[4] += ph[4] as u64;\n"
        "        let dst = &mut scratch_raw[N_GL + usize::from(link.c_gpl)];\n"
        "        dst[0] += ch[0] as u64; dst[1] += ch[1] as u64; dst[2] += ch[2] as u64; dst[3] += ch[3] as u64; dst[4] += ch[4] as u64;\n"
        "        idx += 1;\n"
        "    }\n"
        "    let mut scratch = vec![QM31::ZERO; N_SCRATCH];\n"
        "    let mut k = 0usize;\n"
        "    while k < N_SCRATCH {\n"
        "        let r = scratch_raw[k];\n"
        "        scratch[k] = QM31([\n"
        "            aspis_core::field::quintic::red1(r[0]),\n"
        "            aspis_core::field::quintic::red1(r[1]),\n"
        "            aspis_core::field::quintic::red1(r[2]),\n"
        "            aspis_core::field::quintic::red1(r[3]),\n"
        "            aspis_core::field::quintic::red1(r[4]),\n"
        "        ]);\n"
        "        k += 1;\n"
        "    }\n"
        "    drop(scratch_raw);\n\n"
        "    let pat1 = pattern_values_windowed_24(openings, lambda1);",
        "copy scratch lazy u64",
    )

    s = rep_once(
        s,
        "        let mut pat_sel = [QM31::ZERO; COPY_PATTERNS_24_COUNT];\n"
        "        let mut pat_mask = 0u16;\n"
        "        let mut pc = GPL_OFFSETS[g];\n"
        "        let pc_end = GPL_OFFSETS[g + 1];\n"
        "        while pc < pc_end {\n"
        "            let hs = scratch[N_GL + pc];\n"
        "            let low = selectors.low[usize::from(GPL_LOCALS[pc])];\n"
        "            let p_idx = usize::from(GPL_PATS[pc]);\n"
        "            pat_sel[p_idx] = pat_sel[p_idx].add(hs.mul(low));\n"
        "            pat_mask |= 1u16 << p_idx;\n"
        "            pc += 1;\n"
        "        }\n"
        "        let mut d1 = DenseDot::new();\n"
        "        let mut d2 = DenseDot::new();\n"
        "        let mut p_idx = 0usize;\n"
        "        while p_idx < COPY_PATTERNS_24_COUNT {\n"
        "            if (pat_mask >> p_idx) & 1 != 0 {\n"
        "                let s = pat_sel[p_idx];\n"
        "                d1.push(s, pat1[p_idx]);\n"
        "                d2.push(s, pat2[p_idx]);\n"
        "            }\n"
        "            p_idx += 1;\n"
        "        }",
        "        let mut pat_sel = [[0u64; 5]; COPY_PATTERNS_24_COUNT];\n"
        "        let mut pat_mask = 0u16;\n"
        "        let mut pc = GPL_OFFSETS[g];\n"
        "        let pc_end = GPL_OFFSETS[g + 1];\n"
        "        while pc < pc_end {\n"
        "            let hs = scratch[N_GL + pc];\n"
        "            let low = selectors.low[usize::from(GPL_LOCALS[pc])];\n"
        "            let p_idx = usize::from(GPL_PATS[pc]);\n"
        "            let r = hs.mul_raw(low);\n"
        "            pat_sel[p_idx][0] += r[0];\n"
        "            pat_sel[p_idx][1] += r[1];\n"
        "            pat_sel[p_idx][2] += r[2];\n"
        "            pat_sel[p_idx][3] += r[3];\n"
        "            pat_sel[p_idx][4] += r[4];\n"
        "            pat_mask |= 1u16 << p_idx;\n"
        "            pc += 1;\n"
        "        }\n"
        "        let mut d1 = DenseDot::new();\n"
        "        let mut d2 = DenseDot::new();\n"
        "        let mut p_idx = 0usize;\n"
        "        while p_idx < COPY_PATTERNS_24_COUNT {\n"
        "            if (pat_mask >> p_idx) & 1 != 0 {\n"
        "                let r = pat_sel[p_idx];\n"
        "                let s = QM31([\n"
        "                    aspis_core::field::quintic::red1(r[0]),\n"
        "                    aspis_core::field::quintic::red1(r[1]),\n"
        "                    aspis_core::field::quintic::red1(r[2]),\n"
        "                    aspis_core::field::quintic::red1(r[3]),\n"
        "                    aspis_core::field::quintic::red1(r[4]),\n"
        "                ]);\n"
        "                d1.push(s, pat1[p_idx]);\n"
        "                d2.push(s, pat2[p_idx]);\n"
        "            }\n"
        "            p_idx += 1;\n"
        "        }",
        "copy pat_sel mul_raw",
    )

    p.write_text(s)


def patch_terminal(root: Path) -> None:
    p = root / "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs"
    s = p.read_text()

    s = rep_once(
        s,
        "    let mut bit = 0;\n"
        "    while bit < 30 {\n"
        "        let val = if bit < 16 {\n"
        "            openings.z[3 + bit]\n"
        "        } else {\n"
        "            openings.succ_z[2 + (bit - 16)]\n"
        "        };\n"
        "        partial[bit] = val.square().sub(val);\n"
        "        prec = prec.add(val.mul_m31(M31(1u32 << (bit as u32))));\n"
        "        bit += 1;\n"
        "    }",
        "    let mut bit = 0;\n"
        "    while bit < 30 {\n"
        "        let (val, sq_sub) = if bit < 7 {\n"
        "            (openings.z[3 + bit], range[3 + bit])\n"
        "        } else if bit < 16 {\n"
        "            let v = openings.z[3 + bit];\n"
        "            (v, v.square().sub(v))\n"
        "        } else if bit < 24 {\n"
        "            let k = bit - 16;\n"
        "            (openings.succ_z[2 + k], range[12 + k])\n"
        "        } else {\n"
        "            let v = openings.succ_z[2 + (bit - 16)];\n"
        "            (v, v.square().sub(v))\n"
        "        };\n"
        "        partial[bit] = sq_sub;\n"
        "        prec = prec.add(val.mul_m31(M31(1u32 << (bit as u32))));\n"
        "        bit += 1;\n"
        "    }",
        "terminal add_value_lanes_24 reuse sq_sub",
    )

    p.write_text(s)


def patch_verify(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_verify.rs"
    s = p.read_text()

    s = rep_once(
        s,
        "    let c0 = field_f(bytes, 0);\n"
        "    let mut bad = (c0.0[0] | c0.0[0].wrapping_add(1))\n"
        "        | (c0.0[1] | c0.0[1].wrapping_add(1))\n"
        "        | (c0.0[2] | c0.0[2].wrapping_add(1))\n"
        "        | (c0.0[3] | c0.0[3].wrapping_add(1))\n"
        "        | (c0.0[4] | c0.0[4].wrapping_add(1));\n"
        "    let mut s0 = 2 * c0.0[0] as u64;\n"
        "    let mut s1 = 2 * c0.0[1] as u64;\n"
        "    let mut s2 = 2 * c0.0[2] as u64;\n"
        "    let mut s3 = 2 * c0.0[3] as u64;\n"
        "    let mut s4 = 2 * c0.0[4] as u64;\n\n"
        "    let mut idx = 1usize;\n"
        "    while idx < 27 {\n"
        "        let v = field_f(bytes, idx);\n"
        "        let l0 = v.0[0];\n"
        "        let l1 = v.0[1];\n"
        "        let l2 = v.0[2];\n"
        "        let l3 = v.0[3];\n"
        "        let l4 = v.0[4];\n"
        "        bad |= (l0 | l0.wrapping_add(1))\n"
        "            | (l1 | l1.wrapping_add(1))\n"
        "            | (l2 | l2.wrapping_add(1))\n"
        "            | (l3 | l3.wrapping_add(1))\n"
        "            | (l4 | l4.wrapping_add(1));\n"
        "        s0 += l0 as u64;\n"
        "        s1 += l1 as u64;\n"
        "        s2 += l2 as u64;\n"
        "        s3 += l3 as u64;\n"
        "        s4 += l4 as u64;\n"
        "        idx += 1;\n"
        "    }\n"
        "    if bad & 0x8000_0000 != 0 {\n"
        "        return Err(Error::Semantic);\n"
        "    }\n"
        "    let sums = [red_u64(s0), red_u64(s1), red_u64(s2), red_u64(s3), red_u64(s4)];\n"
        "    let mut c1_limbs = [0u32; 5];\n"
        "    let mut k = 0;\n"
        "    while k < 5 {\n"
        "        c1_limbs[k] = if running.0[k] >= sums[k] {\n"
        "            running.0[k] - sums[k]\n"
        "        } else {\n"
        "            running.0[k] + P_U32 - sums[k]\n"
        "        };\n"
        "        k += 1;\n"
        "    }\n"
        "    let c1 = F(c1_limbs);\n"
        "    let p_alpha = Prepared::new(alpha);\n"
        "    let mut acc = field_f(bytes, 26);\n"
        "    let mut j = 26usize;\n"
        "    while j > 1 {\n"
        "        j -= 1;\n"
        "        acc = p_alpha.mul_add(acc, field_f(bytes, j));\n"
        "    }\n"
        "    acc = p_alpha.mul_add(acc, c1);\n"
        "    acc = p_alpha.mul_add(acc, c0);",
        "    let mut coeffs = [F::ZERO; 27];\n"
        "    let c0 = field_f(bytes, 0);\n"
        "    coeffs[0] = c0;\n"
        "    let mut bad = (c0.0[0] | c0.0[0].wrapping_add(1))\n"
        "        | (c0.0[1] | c0.0[1].wrapping_add(1))\n"
        "        | (c0.0[2] | c0.0[2].wrapping_add(1))\n"
        "        | (c0.0[3] | c0.0[3].wrapping_add(1))\n"
        "        | (c0.0[4] | c0.0[4].wrapping_add(1));\n"
        "    let mut s0 = 2 * c0.0[0] as u64;\n"
        "    let mut s1 = 2 * c0.0[1] as u64;\n"
        "    let mut s2 = 2 * c0.0[2] as u64;\n"
        "    let mut s3 = 2 * c0.0[3] as u64;\n"
        "    let mut s4 = 2 * c0.0[4] as u64;\n\n"
        "    let mut idx = 1usize;\n"
        "    while idx < 27 {\n"
        "        let v = field_f(bytes, idx);\n"
        "        coeffs[idx] = v;\n"
        "        let l0 = v.0[0];\n"
        "        let l1 = v.0[1];\n"
        "        let l2 = v.0[2];\n"
        "        let l3 = v.0[3];\n"
        "        let l4 = v.0[4];\n"
        "        bad |= (l0 | l0.wrapping_add(1))\n"
        "            | (l1 | l1.wrapping_add(1))\n"
        "            | (l2 | l2.wrapping_add(1))\n"
        "            | (l3 | l3.wrapping_add(1))\n"
        "            | (l4 | l4.wrapping_add(1));\n"
        "        s0 += l0 as u64;\n"
        "        s1 += l1 as u64;\n"
        "        s2 += l2 as u64;\n"
        "        s3 += l3 as u64;\n"
        "        s4 += l4 as u64;\n"
        "        idx += 1;\n"
        "    }\n"
        "    if bad & 0x8000_0000 != 0 {\n"
        "        return Err(Error::Semantic);\n"
        "    }\n"
        "    let sums = [red_u64(s0), red_u64(s1), red_u64(s2), red_u64(s3), red_u64(s4)];\n"
        "    let mut c1_limbs = [0u32; 5];\n"
        "    let mut k = 0;\n"
        "    while k < 5 {\n"
        "        c1_limbs[k] = if running.0[k] >= sums[k] {\n"
        "            running.0[k] - sums[k]\n"
        "        } else {\n"
        "            running.0[k] + P_U32 - sums[k]\n"
        "        };\n"
        "        k += 1;\n"
        "    }\n"
        "    let c1 = F(c1_limbs);\n"
        "    let p_alpha = Prepared::new(alpha);\n"
        "    let mut acc = coeffs[26];\n"
        "    let mut j = 26usize;\n"
        "    while j > 1 {\n"
        "        j -= 1;\n"
        "        acc = p_alpha.mul_add(acc, coeffs[j]);\n"
        "    }\n"
        "    acc = p_alpha.mul_add(acc, c1);\n"
        "    acc = p_alpha.mul_add(acc, c0);",
        "verify wide_round_f5 cache coeffs",
    )

    p.write_text(s)


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    patch_one_tx(root)
    patch_poseidon(root)
    patch_copy(root)
    patch_terminal(root)
    patch_verify(root)
    print("v2_opt8_d21_cu.py applied cleanly (5 files, zero protocol change)")


if __name__ == "__main__":
    main()
