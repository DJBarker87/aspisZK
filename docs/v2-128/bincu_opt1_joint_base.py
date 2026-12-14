#!/usr/bin/env python3
r"""Opt 1: Register-resident, zero-heap `joint_base_g` with lane-outer loop and 3-unrolled in-register folding.

Replaces the 6,720-byte heap accumulator (`acc: [u64; 840]`), 714 x 20 heap loads/stores,
4,200 periodic heap folds, and `if lane < 32` branch with a lane-outer helper `lane_vals_f`
that keeps the 5 limb accumulators in SBF registers across all 17 queries (folding in-register
every 3 queries) and feeds directly into `DenseDot` accumulators.

Protocol-preserving: zero change to proof bytes, transcript, or verification equations.
Usage: python3 bincu_opt1_joint_base.py [workspace_root]
"""
from pathlib import Path
import sys


OLD_JOINT_BASE = r'''#[inline(never)]
fn joint_base_slot_g(acc: &[u64], g: &[G; COLS], k: usize) -> G {
    let a0 = 5 * k;
    let col0 = F([
        red_u64(acc[a0]),
        red_u64(acc[a0 + 1]),
        red_u64(acc[a0 + 2]),
        red_u64(acc[a0 + 3]),
        red_u64(acc[a0 + 4]),
    ]);
    let mut vals = [F::ZERO; COLS];
    let mut j = 1usize;
    while j < BASE_COLS {
        let a = 20 * j + 5 * k;
        vals[j] = F([
            red_u64(acc[a]),
            red_u64(acc[a + 1]),
            red_u64(acc[a + 2]),
            red_u64(acc[a + 3]),
            red_u64(acc[a + 4]),
        ]);
        j += 1;
    }
    for (col_idx, base_lane) in [(29usize, BASE_COLS), (27usize, BASE_COLS + 5), (28usize, BASE_COLS + 10)] {
        let mut c = [0u64; 9];
        for m in 0..5 {
            let a = 20 * (base_lane + m) + 5 * k;
            for d in 0..5 {
                c[m + d] += fold_m31(acc[a + d]);
            }
        }
        vals[col_idx] = F([
            red_u64(c[0] + 6 * c[5]),
            red_u64(c[1] + c[5] + 6 * c[6]),
            red_u64(c[2] + c[6] + 6 * c[7]),
            red_u64(c[3] + c[7] + 6 * c[8]),
            red_u64(c[4] + c[8]),
        ]);
    }
    let mut dot_lo = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_lo.push(g[j].lo, vals[j]);
        j += 1;
    }
    let lo = dot_lo.finish().add(col0);
    let mut dot_hi = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_hi.push(g[j].hi, vals[j]);
        j += 1;
    }
    G::new(lo, dot_hi.finish())
}

#[inline(never)]
pub fn joint_base_g(
    openings: &[u8],
    g: &[G; COLS],
    circle: &[[F; 4]],
) -> Result<[G; 4], Error> {
    const LANES: usize = BASE_COLS + 15; // 42 M31 lanes: 0..27 base, 27..32 D, 32..37 H1, 37..42 H2
    let mut raw = aspis_core::r0::heap::filled(20 * LANES, 0u64).map_err(|_| Error::Allocation)?;
    let acc: &mut [u64] = raw.as_mut_slice();
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        let mut l = [0u64; 20];
        for k in 0..4 {
            let c = circle[i][k].0;
            l[5 * k] = c[0] as u64;
            l[5 * k + 1] = c[1] as u64;
            l[5 * k + 2] = c[2] as u64;
            l[5 * k + 3] = c[3] as u64;
            l[5 * k + 4] = c[4] as u64;
        }
        for lane in 0..LANES {
            let (at, stride) = if lane < BASE_COLS + 5 {
                (4 * lane, C1_POINT_BYTES)
            } else {
                (C1_LEAF_BYTES + 4 * (lane - (BASE_COLS + 5)), C2_POINT_BYTES)
            };
            let read = |o: usize| u64::from(u32::from_le_bytes([q[o], q[o + 1], q[o + 2], q[o + 3]]));
            let v0 = read(at);
            let v1 = read(stride + at);
            let v2 = read(2 * stride + at);
            let v3 = read(3 * stride + at);
            let u = v0 + v1;
            let w = v2 + v3;
            let x = v0 + P_U64 - v1;
            let y = v3 + P_U64 - v2;
            let m0 = fold_m31(u + w);
            let m1 = fold_m31(x + y);
            let m2 = fold_m31(u + 2 * P_U64 - w);
            let m3 = fold_m31(x + 2 * P_U64 - y);
            let row = &mut acc[20 * lane..20 * lane + 20];
            row[0] += l[0] * m0;
            row[1] += l[1] * m0;
            row[2] += l[2] * m0;
            row[3] += l[3] * m0;
            row[4] += l[4] * m0;
            row[5] += l[5] * m1;
            row[6] += l[6] * m1;
            row[7] += l[7] * m1;
            row[8] += l[8] * m1;
            row[9] += l[9] * m1;
            row[10] += l[10] * m2;
            row[11] += l[11] * m2;
            row[12] += l[12] * m2;
            row[13] += l[13] * m2;
            row[14] += l[14] * m2;
            row[15] += l[15] * m3;
            row[16] += l[16] * m3;
            row[17] += l[17] * m3;
            row[18] += l[18] * m3;
            row[19] += l[19] * m3;
        }
        if i % 3 == 2 {
            for v in acc.iter_mut() {
                *v = fold_m31(*v);
            }
        }
    }
    let mut out = [G::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        out[k] = joint_base_slot_g(acc, g, k);
        k += 1;
    }
    Ok(out)
}'''

NEW_JOINT_BASE = r'''/// Register-resident per-lane query-fold accumulation across all 17 queries.
/// Each butterfly scalar `m_k[i] = fold_m31(...) <= P + 3 < 2^31 + 3` fits in `u32`,
/// and summing 3 products plus a previously folded carry stays below `0.76 * 2^64`.
#[inline(never)]
fn lane_vals_f<const STRIDE: usize>(
    openings: &[u8],
    at: usize,
    circle: &[[F; 4]; QUERIES],
) -> [F; 4] {
    let mut m0 = [0u32; QUERIES];
    let mut m1 = [0u32; QUERIES];
    let mut m2 = [0u32; QUERIES];
    let mut m3 = [0u32; QUERIES];
    let mut i = 0usize;
    let mut base = at;
    while i < QUERIES {
        let q = &openings[base..base + 3 * STRIDE + 4];
        let v0 = u32::from_le_bytes([q[0], q[1], q[2], q[3]]) as u64;
        let v1 = u32::from_le_bytes([q[STRIDE], q[STRIDE + 1], q[STRIDE + 2], q[STRIDE + 3]]) as u64;
        let v2 = u32::from_le_bytes([q[2 * STRIDE], q[2 * STRIDE + 1], q[2 * STRIDE + 2], q[2 * STRIDE + 3]]) as u64;
        let v3 = u32::from_le_bytes([q[3 * STRIDE], q[3 * STRIDE + 1], q[3 * STRIDE + 2], q[3 * STRIDE + 3]]) as u64;
        let u = v0 + v1;
        let w = v2 + v3;
        let x = v0 + P_U64 - v1;
        let y = v3 + P_U64 - v2;
        m0[i] = fold_m31(u + w) as u32;
        m1[i] = fold_m31(x + y) as u32;
        m2[i] = fold_m31(u + 2 * P_U64 - w) as u32;
        m3[i] = fold_m31(x + 2 * P_U64 - y) as u32;
        base += OPENING_BYTES;
        i += 1;
    }
    let ms = [&m0, &m1, &m2, &m3];
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let mk = ms[k];
        let (mut s0, mut s1, mut s2, mut s3, mut s4) = (0u64, 0u64, 0u64, 0u64, 0u64);
        let mut idx = 0usize;
        while idx < 15 {
            let c = circle[idx][k].0;
            let m = mk[idx] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;

            let c = circle[idx + 1][k].0;
            let m = mk[idx + 1] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;

            let c = circle[idx + 2][k].0;
            let m = mk[idx + 2] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;

            s0 = fold_m31(s0);
            s1 = fold_m31(s1);
            s2 = fold_m31(s2);
            s3 = fold_m31(s3);
            s4 = fold_m31(s4);
            idx += 3;
        }
        let c = circle[15][k].0;
        let m = mk[15] as u64;
        s0 += c[0] as u64 * m;
        s1 += c[1] as u64 * m;
        s2 += c[2] as u64 * m;
        s3 += c[3] as u64 * m;
        s4 += c[4] as u64 * m;

        let c = circle[16][k].0;
        let m = mk[16] as u64;
        s0 += c[0] as u64 * m;
        s1 += c[1] as u64 * m;
        s2 += c[2] as u64 * m;
        s3 += c[3] as u64 * m;
        s4 += c[4] as u64 * m;

        out[k] = F([
            red_u64(s0),
            red_u64(s1),
            red_u64(s2),
            red_u64(s3),
            red_u64(s4),
        ]);
        k += 1;
    }
    out
}

#[inline(never)]
fn ext_col_vals_f<const STRIDE: usize>(
    openings: &[u8],
    base_at: usize,
    circle: &[[F; 4]; QUERIES],
) -> [F; 4] {
    let mut c = [[0u64; 9]; 4];
    let mut m = 0usize;
    while m < 5 {
        let v = lane_vals_f::<STRIDE>(openings, base_at + 4 * m, circle);
        let mut k = 0usize;
        while k < 4 {
            let limbs = v[k].0;
            c[k][m] += limbs[0] as u64;
            c[k][m + 1] += limbs[1] as u64;
            c[k][m + 2] += limbs[2] as u64;
            c[k][m + 3] += limbs[3] as u64;
            c[k][m + 4] += limbs[4] as u64;
            k += 1;
        }
        m += 1;
    }
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let ck = &c[k];
        out[k] = F([
            aspis_core::field::quintic::red1(ck[0] + 6 * ck[5]),
            aspis_core::field::quintic::red1(ck[1] + ck[5] + 6 * ck[6]),
            aspis_core::field::quintic::red1(ck[2] + ck[6] + 6 * ck[7]),
            aspis_core::field::quintic::red1(ck[3] + ck[7] + 6 * ck[8]),
            aspis_core::field::quintic::red1(ck[4] + ck[8]),
        ]);
        k += 1;
    }
    out
}

#[inline(never)]
pub fn joint_base_g(
    openings: &[u8],
    g: &[G; COLS],
    circle: &[[F; 4]],
) -> Result<[G; 4], Error> {
    if openings.len() != crate::f5w24_format::OPENINGS_BYTES {
        return Err(Error::Parse);
    }
    let circle_arr: &[[F; 4]; QUERIES] = circle.try_into().map_err(|_| Error::Parse)?;
    let col0 = lane_vals_f::<C1_POINT_BYTES>(openings, 0, circle_arr);
    let mut dots_lo: [DenseDot; 4] = core::array::from_fn(|_| DenseDot::new());
    let mut dots_hi: [DenseDot; 4] = core::array::from_fn(|_| DenseDot::new());

    let mut j = 1usize;
    while j < BASE_COLS {
        let v = lane_vals_f::<C1_POINT_BYTES>(openings, 4 * j, circle_arr);
        let gj = g[j];
        let mut k = 0usize;
        while k < 4 {
            dots_lo[k].push(gj.lo, v[k]);
            dots_hi[k].push(gj.hi, v[k]);
            k += 1;
        }
        j += 1;
    }

    // Column 29: D (lanes 27..32 of C1)
    let v_d = ext_col_vals_f::<C1_POINT_BYTES>(openings, 4 * BASE_COLS, circle_arr);
    // Column 27: H1 (lanes 0..5 of C2)
    let v_h1 = ext_col_vals_f::<C2_POINT_BYTES>(openings, C1_LEAF_BYTES, circle_arr);
    // Column 28: H2 (lanes 5..10 of C2)
    let v_h2 = ext_col_vals_f::<C2_POINT_BYTES>(openings, C1_LEAF_BYTES + 20, circle_arr);

    let mut k = 0usize;
    while k < 4 {
        dots_lo[k].push(g[29].lo, v_d[k]);
        dots_hi[k].push(g[29].hi, v_d[k]);
        dots_lo[k].push(g[27].lo, v_h1[k]);
        dots_hi[k].push(g[27].hi, v_h1[k]);
        dots_lo[k].push(g[28].lo, v_h2[k]);
        dots_hi[k].push(g[28].hi, v_h2[k]);
        k += 1;
    }

    let [dl0, dl1, dl2, dl3] = dots_lo;
    let [dh0, dh1, dh2, dh3] = dots_hi;
    Ok([
        G::new(dl0.finish().add(col0[0]), dh0.finish()),
        G::new(dl1.finish().add(col0[1]), dh1.finish()),
        G::new(dl2.finish().add(col0[2]), dh2.finish()),
        G::new(dl3.finish().add(col0[3]), dh3.finish()),
    ])
}'''


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    src = p.read_text()
    assert OLD_JOINT_BASE in src, "OLD_JOINT_BASE not found in f5w24_one_tx.rs"
    p.write_text(src.replace(OLD_JOINT_BASE, NEW_JOINT_BASE, 1))
    print("Applied bincu_opt1_joint_base.py cleanly.")


if __name__ == "__main__":
    main()
