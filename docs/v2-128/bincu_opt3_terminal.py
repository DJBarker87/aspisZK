#!/usr/bin/env python3
r"""Opt 3: Width-24 terminal CU reductions (copy, semantic schedule, Poseidon24).

1. `f5w24_copy.rs`:
   - `pattern_values_windowed_24`: recurrence w2 -> w1 -> w0_6 -> w0 + DenseDot
     (cuts 52 F::mul to 34 F::mul per call, 36 F::mul saved across lambda1/lambda2).
   - `evaluate_pair_with_selectors_24`: collapse 43 GPL selector entries into their 28
     distinct (group, pat) buckets before contracting against pat1 and pat2 (saves 30 F::mul),
     use DenseDot for weights/tags/patterns, and factor the common 0x4400_0000 tag base out
     of the 266-term tag sum so no intermediate folds are needed.
   - `Selectors24::active`: use DenseDot for the 6-term active mask sum.
2. `f5w24_terminal.rs`:
   - `add_schedule_lanes_24`: pack four-lane groups via `qm31_pack_base4` before multiplying
     by the shared selector (cuts 48 F::mul down to 16 F::mul).
3. `f5w24_poseidon.rs`:
   - `internal_linear_lazy_24_f`: replace `red_u64` with `red1` (max shift is 22, so
     sums + (cur << 22) <= (2^22 + 24) * (P - 1) << P * 2^31).
   - `eval_full_24_f`: inline unrolled 3-term M31 dot product (no loop or fold cadence).

Protocol-preserving: zero change to proof bytes, transcript, or verification equations.
Usage: python3 bincu_opt3_terminal.py [workspace_root]
"""
from pathlib import Path
import sys


def replace_once(path: Path, old: str, new: str, label: str) -> None:
    src = path.read_text()
    assert old in src, f"Target not found for {label} in {path}"
    assert src.count(old) == 1, f"Target matched multiple times for {label} in {path}"
    path.write_text(src.replace(old, new, 1))


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")

    # 1. f5w24_copy.rs
    copy_p = root / "crates/aspis-statement/src/pool_v1/f5w24_copy.rs"
    replace_once(
        copy_p,
        r'''    #[inline(never)]
    pub fn active(&self) -> QM31 {
        let mut acc = QM31::ZERO;
        acc = acc.add((self.high[63]).mul(self.low[0].add(self.low[2]).add(self.low[4]).add(self.low[6]).add(self.low[7]).add(self.low[9]).add(self.low[10])));
        acc = acc.add((self.high[27].add(self.high[30])).mul(self.low[11]));
        acc = acc.add((self.high[26].add(self.high[53]).add(self.high[56])).mul(self.low[0].add(self.low[12])));
        acc = acc.add((self.high[0].add(self.high[1]).add(self.high[25])).mul(self.low[11].add(self.low[12])));
        acc = acc.add((self.high[2].add(self.high[4]).add(self.high[5]).add(self.high[6]).add(self.high[7]).add(self.high[8]).add(self.high[9]).add(self.high[10]).add(self.high[11]).add(self.high[12]).add(self.high[13]).add(self.high[14]).add(self.high[15]).add(self.high[16]).add(self.high[17]).add(self.high[18]).add(self.high[19]).add(self.high[20]).add(self.high[21]).add(self.high[22]).add(self.high[23]).add(self.high[24]).add(self.high[28]).add(self.high[31]).add(self.high[33]).add(self.high[34]).add(self.high[35]).add(self.high[36]).add(self.high[37]).add(self.high[38]).add(self.high[39]).add(self.high[40]).add(self.high[41]).add(self.high[42]).add(self.high[43]).add(self.high[44]).add(self.high[45]).add(self.high[46]).add(self.high[47]).add(self.high[48]).add(self.high[49]).add(self.high[50]).add(self.high[51]).add(self.high[52]).add(self.high[54]).add(self.high[55])).mul(self.low[0].add(self.low[11]).add(self.low[12])));
        acc = acc.add((self.high[57].add(self.high[58]).add(self.high[59]).add(self.high[60]).add(self.high[61]).add(self.high[62])).mul(self.low[1].add(self.low[2]).add(self.low[5]).add(self.low[6]).add(self.low[9]).add(self.low[10]).add(self.low[13]).add(self.low[14])));
        acc
    }''',
        r'''    #[inline(never)]
    pub fn active(&self) -> QM31 {
        let mut dot = DenseDot::new();
        dot.push(
            self.high[63],
            self.low[0].add(self.low[2]).add(self.low[4]).add(self.low[6]).add(self.low[7]).add(self.low[9]).add(self.low[10]),
        );
        dot.push(self.high[27].add(self.high[30]), self.low[11]);
        dot.push(
            self.high[26].add(self.high[53]).add(self.high[56]),
            self.low[0].add(self.low[12]),
        );
        dot.push(
            self.high[0].add(self.high[1]).add(self.high[25]),
            self.low[11].add(self.low[12]),
        );
        let mut s_mid = self.high[2];
        let mut b = 4;
        while b <= 24 {
            s_mid = s_mid.add(self.high[b]);
            b += 1;
        }
        s_mid = s_mid.add(self.high[28]).add(self.high[31]);
        let mut b = 33;
        while b <= 52 {
            s_mid = s_mid.add(self.high[b]);
            b += 1;
        }
        s_mid = s_mid.add(self.high[54]).add(self.high[55]);
        dot.push(s_mid, self.low[0].add(self.low[11]).add(self.low[12]));
        let mut s_path = self.high[57];
        let mut b = 58;
        while b <= 62 {
            s_path = s_path.add(self.high[b]);
            b += 1;
        }
        dot.push(
            s_path,
            self.low[1].add(self.low[2]).add(self.low[5]).add(self.low[6]).add(self.low[9]).add(self.low[10]).add(self.low[13]).add(self.low[14]),
        );
        dot.finish()
    }''',
        "Selectors24::active",
    )

    replace_once(
        copy_p,
        r'''#[inline(never)]
fn pattern_values_windowed_24(
    z: &[QM31; POSEIDON24_WIDTH],
    lambda: QM31,
) -> [QM31; COPY_PATTERNS_24_COUNT] {
    let mut powers = [QM31::ZERO; 10];
    let mut p = lambda;
    let mut i = 0;
    while i < 10 {
        powers[i] = p;
        p = p.mul(lambda);
        i += 1;
    }
    let prep: [Prepared; 10] = core::array::from_fn(|k| Prepared::new(powers[k]));
    // Compute window_0 and its 6-limb prefix (pattern 6) together.
    let mut w0_6 = prep[0].mul(z[0]);
    let mut k = 1;
    while k < 6 {
        w0_6 = w0_6.add(prep[k].mul(z[k]));
        k += 1;
    }
    let mut w0 = w0_6;
    while k < 10 {
        w0 = w0.add(prep[k].mul(z[k]));
        k += 1;
    }
    let w1 = window_10(&prep, z, 1);
    let w2 = window_10(&prep, z, 2);
    // Compute window_10 and its 4-limb prefix (pattern 5) together.
    let mut w10_4 = prep[0].mul(z[10]);
    let mut k = 1;
    while k < 4 {
        w10_4 = w10_4.add(prep[k].mul(z[10 + k]));
        k += 1;
    }
    let mut w10 = w10_4;
    while k < 10 {
        w10 = w10.add(prep[k].mul(z[10 + k]));
        k += 1;
    }
    let tail4 = prep[0]
        .mul(z[20])
        .add(prep[1].mul(z[21]))
        .add(prep[2].mul(z[22]))
        .add(prep[3].mul(z[23]));
    let lam10 = prep[9];
    let lam20 = Prepared::new(powers[9].square());
    let full24 = w0.add(lam10.mul(w10)).add(lam20.mul(tail4));
    [
        full24,             // 0: 0..24
        w0,                 // 1: 0..10
        w1,                 // 2: 1..11
        w2,                 // 3: 2..12
        w10,                // 4: 10..20
        w10_4,              // 5: 10..14
        w0_6,               // 6: 0..6
        prep[0].mul(z[0]),  // 7: [0]
        prep[0].mul(z[1]),  // 8: [1]
        prep[0].mul(z[2]),  // 9: [2]
        prep[0].mul(z[6]),  // 10: [6]
        prep[0].mul(z[10]), // 11: [10]
        prep[0].mul(z[12]), // 12: [12]
    ]
}''',
        r'''#[inline(never)]
fn pattern_values_windowed_24(
    z: &[QM31; POSEIDON24_WIDTH],
    lambda: QM31,
) -> [QM31; COPY_PATTERNS_24_COUNT] {
    let p_lam = Prepared::new(lambda);
    let mut powers = [QM31::ZERO; 10];
    powers[0] = lambda;
    let mut i = 1;
    while i < 10 {
        powers[i] = p_lam.mul(powers[i - 1]);
        i += 1;
    }
    let lz0 = p_lam.mul(z[0]);
    let lz1 = p_lam.mul(z[1]);
    let lz2 = p_lam.mul(z[2]);
    let lz6 = p_lam.mul(z[6]);
    let lz10 = p_lam.mul(z[10]);
    let lz12 = p_lam.mul(z[12]);

    // w2_4 = sum_{k=0..4} lam^{k+1} z[2+k]
    let mut d = DenseDot::new();
    d.push(powers[1], z[3]);
    d.push(powers[2], z[4]);
    d.push(powers[3], z[5]);
    let w2_4 = lz2.add(d.finish());

    // w2_tail = sum_{k=4..8} lam^{k+1} z[2+k] = lam^5 z[6] + lam^6 z[7] + lam^7 z[8] + lam^8 z[9]
    let mut d = DenseDot::new();
    d.push(powers[4], z[6]);
    d.push(powers[5], z[7]);
    d.push(powers[6], z[8]);
    d.push(powers[7], z[9]);
    let w2_tail = d.finish();

    let t9 = powers[8].mul(z[10]);
    let t10 = powers[9].mul(z[11]);
    let w2_prefix = w2_4.add(w2_tail).add(t9);
    let w2 = w2_prefix.add(t10);
    // w1 = lam * (z[1] + w2_prefix)
    let w1 = p_lam.mul(z[1].add(w2_prefix));
    // w0_6 = lam * (z[0] + lam * (z[1] + w2_4))
    let w0_6 = p_lam.mul(z[0].add(p_lam.mul(z[1].add(w2_4))));
    // w0 = w0_6 + lam^2 * w2_tail
    let w0 = w0_6.add(powers[1].mul(w2_tail));

    // w10_4 = sum_{k=0..4} lam^{k+1} z[10+k]
    let mut d = DenseDot::new();
    d.push(powers[1], z[11]);
    d.push(powers[2], z[12]);
    d.push(powers[3], z[13]);
    let w10_4 = lz10.add(d.finish());

    let mut d = DenseDot::new();
    d.push(powers[4], z[14]);
    d.push(powers[5], z[15]);
    d.push(powers[6], z[16]);
    d.push(powers[7], z[17]);
    d.push(powers[8], z[18]);
    d.push(powers[9], z[19]);
    let w10 = w10_4.add(d.finish());

    let mut d = DenseDot::new();
    d.push(powers[0], z[20]);
    d.push(powers[1], z[21]);
    d.push(powers[2], z[22]);
    d.push(powers[3], z[23]);
    let tail4 = d.finish();

    let lam20 = powers[9].square();
    let mut d = DenseDot::new();
    d.push(powers[9], w10);
    d.push(lam20, tail4);
    let full24 = w0.add(d.finish());
    [
        full24, // 0: 0..24
        w0,     // 1: 0..10
        w1,     // 2: 1..11
        w2,     // 3: 2..12
        w10,    // 4: 10..20
        w10_4,  // 5: 10..14
        w0_6,   // 6: 0..6
        lz0,    // 7: [0]
        lz1,    // 8: [1]
        lz2,    // 9: [2]
        lz6,    // 10: [6]
        lz10,   // 11: [10]
        lz12,   // 12: [12]
    ]
}''',
        "pattern_values_windowed_24",
    )

    replace_once(
        copy_p,
        r'''    let mut weights = [QM31::ZERO; 4];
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
    }''',
        r'''    let pat1 = pattern_values_windowed_24(openings, lambda1);
    let pat2 = pattern_values_windowed_24(openings, lambda2);
    let mut weights = [QM31::ZERO; 4];
    let mut values1 = [QM31::ZERO; 4];
    let mut values2 = [QM31::ZERO; 4];

    const TAG_BASE: u64 = 0x4400_0000;
    let mut g = 0usize;
    while g < 4 {
        let mut wt_dot = DenseDot::new();
        let mut tag_dot = DenseDot::new();
        let mut c = GL_OFFSETS[g];
        let c_end = GL_OFFSETS[g + 1];
        while c < c_end {
            let low = selectors.low[usize::from(GL_LOCALS[c])];
            wt_dot.push(low, scratch[c]);
            let t0 = usize::from(TAG_OFFSETS[c]);
            let t1 = usize::from(TAG_OFFSETS[c + 1]);
            let (mut sh0, mut sh1, mut sh2, mut sh3, mut sh4) = (0u64, 0u64, 0u64, 0u64, 0u64);
            let (mut sd0, mut sd1, mut sd2, mut sd3, mut sd4) = (0u64, 0u64, 0u64, 0u64, 0u64);
            let mut t = t0;
            while t < t1 {
                let h = selectors.high[usize::from(TAG_BLOCKS[t])].0;
                let d = (TAG_VALS[t] - 0x4400_0000) as u64;
                let h0 = h[0] as u64; sh0 += h0; sd0 += h0 * d;
                let h1 = h[1] as u64; sh1 += h1; sd1 += h1 * d;
                let h2 = h[2] as u64; sh2 += h2; sd2 += h2 * d;
                let h3 = h[3] as u64; sh3 += h3; sd3 += h3 * d;
                let h4 = h[4] as u64; sh4 += h4; sd4 += h4 * d;
                t += 1;
            }
            let tag_sum = QM31([
                red_u64(fold_m31(sh0) * TAG_BASE + sd0),
                red_u64(fold_m31(sh1) * TAG_BASE + sd1),
                red_u64(fold_m31(sh2) * TAG_BASE + sd2),
                red_u64(fold_m31(sh3) * TAG_BASE + sd3),
                red_u64(fold_m31(sh4) * TAG_BASE + sd4),
            ]);
            tag_dot.push(low, tag_sum);
            c += 1;
        }
        weights[g] = wt_dot.finish();
        let tag_acc = tag_dot.finish();

        // Collapse multiple GPL entries sharing the same pattern inside group g
        // before contracting against pat1 and pat2 (43 entries -> 28 distinct (g, pat) pairs).
        let mut pat_sel = [QM31::ZERO; COPY_PATTERNS_24_COUNT];
        let mut pat_mask = 0u16;
        let mut pc = GPL_OFFSETS[g];
        let pc_end = GPL_OFFSETS[g + 1];
        while pc < pc_end {
            let hs = scratch[N_GL + pc];
            let low = selectors.low[usize::from(GPL_LOCALS[pc])];
            let p_idx = usize::from(GPL_PATS[pc]);
            pat_sel[p_idx] = pat_sel[p_idx].add(hs.mul(low));
            pat_mask |= 1u16 << p_idx;
            pc += 1;
        }
        let mut d1 = DenseDot::new();
        let mut d2 = DenseDot::new();
        let mut p_idx = 0usize;
        while p_idx < COPY_PATTERNS_24_COUNT {
            if (pat_mask >> p_idx) & 1 != 0 {
                let s = pat_sel[p_idx];
                d1.push(s, pat1[p_idx]);
                d2.push(s, pat2[p_idx]);
            }
            p_idx += 1;
        }
        values1[g] = tag_acc.add(d1.finish());
        values2[g] = tag_acc.add(d2.finish());
        g += 1;
    }''',
        "evaluate_pair_with_selectors_24",
    )

    # 2. f5w24_terminal.rs: pack-before-mul in add_schedule_lanes_24
    term_p = root / "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs"
    replace_once(
        term_p,
        r'''    // Pack 24 initial lanes directly into packed[0..6]
    let mut g = 0;
    while g < 6 {
        let mut grp = [QM31::ZERO; 4];
        let mut s = 0;
        while s < 4 {
            let lane = 4 * g + s;
            let mut v = if lane < 10 || lane >= 20 {
                p_full_node.mul(z[lane])
            } else {
                p_full.mul(z[lane])
            };
            if lane == POSEIDON24_RATE {
                v = v.sub(low0_dom);
            } else if lane == POSEIDON24_RATE + 1 {
                v = v.sub(low0_len);
            } else if lane == 23 {
                v = v.sub(node_tweak);
            }
            grp[s] = v;
            s += 1;
        }
        packed[g] = packed[g].add(qm31_pack_base4(&grp));
        g += 1;
    }

    // Absorption row (low[12]): 5 lane thresholds (0, 6, 8, 10, 14)
    let chunk_six = sel.high[26];
    let chunk_eight = sel.high[2].add(sel.high[31]).add(chunk_eight_transfer);
    let chunk_ten = sel.high[0].add(nodes);
    let chunk_fourteen = sel.high[1]
        .add(sel.high[25])
        .add(sel.high[30])
        .add(chunk_fourteen_transfer);

    let b0 = fixed;
    let b6 = b0.add(chunk_six);
    let b8 = b6.add(chunk_eight);
    let b10 = b8.add(chunk_ten);
    let b14 = b10.add(chunk_fourteen);

    let scales = [
        Prepared::new(sel.low[12].mul(b0)),
        Prepared::new(sel.low[12].mul(b6)),
        Prepared::new(sel.low[12].mul(b8)),
        Prepared::new(sel.low[12].mul(b10)),
        Prepared::new(sel.low[12].mul(b14)),
    ];
    let mut g = 0;
    while g < 6 {
        let mut grp = [QM31::ZERO; 4];
        let mut s = 0;
        while s < 4 {
            let lane = 4 * g + s;
            let sc = if lane < 6 {
                scales[0]
            } else if lane < 8 {
                scales[1]
            } else if lane < 10 {
                scales[2]
            } else if lane < POSEIDON24_RATE {
                scales[3]
            } else {
                scales[4]
            };
            grp[s] = sc.mul(z[lane]);
            s += 1;
        }
        packed[6 + g] = packed[6 + g].add(qm31_pack_base4(&grp));
        g += 1;
    }''',
        r'''    // Pack 24 initial lanes into packed[0..6] before multiplying (7 muls instead of 24).
    // Linearity of base-4 packing: s * pack([x0, x1, x2, x3]) = pack([s*x0, s*x1, s*x2, s*x3]).
    packed[0] = packed[0].add(p_full_node.mul(qm31_pack_base4(&z[0..4])));
    packed[1] = packed[1].add(p_full_node.mul(qm31_pack_base4(&z[4..8])));
    packed[2] = packed[2]
        .add(p_full_node.mul(qm31_pack_base4(&[z[8], z[9], QM31::ZERO, QM31::ZERO])))
        .add(p_full.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[10], z[11]])));
    packed[3] = packed[3]
        .add(p_full.mul(qm31_pack_base4(&z[12..16])))
        .sub(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, low0_dom, low0_len]));
    packed[4] = packed[4].add(p_full.mul(qm31_pack_base4(&z[16..20])));
    packed[5] = packed[5]
        .add(p_full_node.mul(qm31_pack_base4(&z[20..24])))
        .sub(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, QM31::ZERO, node_tweak]));

    // Absorption row (low[12]): 5 lane thresholds (0, 6, 8, 10, 14) -> 9 muls instead of 24.
    let chunk_six = sel.high[26];
    let chunk_eight = sel.high[2].add(sel.high[31]).add(chunk_eight_transfer);
    let chunk_ten = sel.high[0].add(nodes);
    let chunk_fourteen = sel.high[1]
        .add(sel.high[25])
        .add(sel.high[30])
        .add(chunk_fourteen_transfer);

    let b0 = fixed;
    let b6 = b0.add(chunk_six);
    let b8 = b6.add(chunk_eight);
    let b10 = b8.add(chunk_ten);
    let b14 = b10.add(chunk_fourteen);

    let p_low12 = Prepared::new(sel.low[12]);
    let s0 = p_low12.mul(b0);
    let s1 = p_low12.mul(b6);
    let s2 = p_low12.mul(b8);
    let s3 = p_low12.mul(b10);
    let s4 = Prepared::new(p_low12.mul(b14));

    packed[6] = packed[6].add(s0.mul(qm31_pack_base4(&z[0..4])));
    packed[7] = packed[7]
        .add(s0.mul(qm31_pack_base4(&[z[4], z[5], QM31::ZERO, QM31::ZERO])))
        .add(s1.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[6], z[7]])));
    packed[8] = packed[8]
        .add(s2.mul(qm31_pack_base4(&[z[8], z[9], QM31::ZERO, QM31::ZERO])))
        .add(s3.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[10], z[11]])));
    packed[9] = packed[9]
        .add(s3.mul(qm31_pack_base4(&[z[12], z[13], QM31::ZERO, QM31::ZERO])))
        .add(s4.mul(qm31_pack_base4(&[QM31::ZERO, QM31::ZERO, z[14], z[15]])));
    packed[10] = packed[10].add(s4.mul(qm31_pack_base4(&z[16..20])));
    packed[11] = packed[11].add(s4.mul(qm31_pack_base4(&z[20..24])));''',
        "add_schedule_lanes_24",
    )

    # 3. f5w24_poseidon.rs: red1 in internal_linear_lazy_24_f + unrolled 3-term M31 dot in eval_full_24_f
    pos_p = root / "crates/aspis-statement/src/pool_v1/f5w24_poseidon.rs"
    replace_once(
        pos_p,
        r'''    let mut limb = 0;
    while limb < 5 {
        out0[limb] = red_u64(sums[limb] + 2 * P_U64 - 2 * (s0[limb] as u64));
        limb += 1;
    }
    state[0] = F(out0);
    let mut lane = 1;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        let cur = state[lane].0;
        let mut out = [0u32; 5];
        let mut limb = 0;
        while limb < 5 {
            out[limb] = red_u64(sums[limb] + ((cur[limb] as u64) << sh));
            limb += 1;
        }
        state[lane] = F(out);
        lane += 1;
    }''',
        r'''    // Max shift in INTERNAL_SHIFTS_24 is 22, so sums[l] + (cur[l] << sh) <= (2^22 + 24)*(P - 1) << P * 2^31.
    out0[0] = red1(sums[0] + 2 * P_U64 - 2 * (s0[0] as u64));
    out0[1] = red1(sums[1] + 2 * P_U64 - 2 * (s0[1] as u64));
    out0[2] = red1(sums[2] + 2 * P_U64 - 2 * (s0[2] as u64));
    out0[3] = red1(sums[3] + 2 * P_U64 - 2 * (s0[3] as u64));
    out0[4] = red1(sums[4] + 2 * P_U64 - 2 * (s0[4] as u64));
    state[0] = F(out0);
    let mut lane = 1;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        let cur = state[lane].0;
        state[lane] = F([
            red1(sums[0] + ((cur[0] as u64) << sh)),
            red1(sums[1] + ((cur[1] as u64) << sh)),
            red1(sums[2] + ((cur[2] as u64) << sh)),
            red1(sums[3] + ((cur[3] as u64) << sh)),
            red1(sums[4] + ((cur[4] as u64) << sh)),
        ]);
        lane += 1;
    }''',
        "internal_linear_lazy_24_f",
    )

    replace_once(
        pos_p,
        r'''#[inline(never)]
fn eval_full_24_f(z: &[F; 24], full_w: [F; 3]) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0;
    while lane < 24 {
        let c_even = qm31_m31_dot(
            &full_w,
            &[
                M31(EXTERNAL_INITIAL_24[2][lane]),
                M31(EXTERNAL_FINAL_24[0][lane]),
                M31(EXTERNAL_FINAL_24[2][lane]),
            ],
        );
        st[lane] = st[lane].add(c_even).pow5();
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        let c_odd = qm31_m31_dot(
            &full_w,
            &[
                M31(EXTERNAL_INITIAL_24[3][lane]),
                M31(EXTERNAL_FINAL_24[1][lane]),
                M31(EXTERNAL_FINAL_24[3][lane]),
            ],
        );
        st[lane] = st[lane].add(c_odd).pow5();
        lane += 1;
    }
    external_linear_packed_24_f(&mut st)
}''',
        r'''#[inline(always)]
fn add_dot3_m31(base: F, w: &[F; 3], c0: u32, c1: u32, c2: u32) -> F {
    let (m0, m1, m2) = (c0 as u64, c1 as u64, c2 as u64);
    F([
        red_u64(base.0[0] as u64 + w[0].0[0] as u64 * m0 + w[1].0[0] as u64 * m1 + w[2].0[0] as u64 * m2),
        red_u64(base.0[1] as u64 + w[0].0[1] as u64 * m0 + w[1].0[1] as u64 * m1 + w[2].0[1] as u64 * m2),
        red_u64(base.0[2] as u64 + w[0].0[2] as u64 * m0 + w[1].0[2] as u64 * m1 + w[2].0[2] as u64 * m2),
        red_u64(base.0[3] as u64 + w[0].0[3] as u64 * m0 + w[1].0[3] as u64 * m1 + w[2].0[3] as u64 * m2),
        red_u64(base.0[4] as u64 + w[0].0[4] as u64 * m0 + w[1].0[4] as u64 * m1 + w[2].0[4] as u64 * m2),
    ])
}

#[inline(never)]
fn eval_full_24_f(z: &[F; 24], full_w: [F; 3]) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0;
    while lane < 24 {
        st[lane] = add_dot3_m31(
            st[lane],
            &full_w,
            EXTERNAL_INITIAL_24[2][lane],
            EXTERNAL_FINAL_24[0][lane],
            EXTERNAL_FINAL_24[2][lane],
        )
        .pow5();
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        st[lane] = add_dot3_m31(
            st[lane],
            &full_w,
            EXTERNAL_INITIAL_24[3][lane],
            EXTERNAL_FINAL_24[1][lane],
            EXTERNAL_FINAL_24[3][lane],
        )
        .pow5();
        lane += 1;
    }
    external_linear_packed_24_f(&mut st)
}''',
        "eval_full_24_f",
    )
    print("Applied bincu_opt3_terminal.py cleanly.")


if __name__ == "__main__":
    main()
