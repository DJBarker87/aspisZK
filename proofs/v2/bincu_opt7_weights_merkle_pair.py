#!/usr/bin/env python3
r"""Opt 7: Shared C1/C2 Merkle index walk and clean direct-G semantic weights.

1. `f5w24_one_tx.rs`: `C1` and `C2` open the exact same 17 query positions at depth 24.
   Walking `ix` once in `verify_parents_pair_prefixed_f5` computes both `C1` and `C2`
   parent levels in lockstep, halving index shifts, pair checks, bounds checks, and
   `ix[w] = parent` writes across 24 levels.
2. `f5w24_weights.rs`: direct `G` semantic contraction (`scale_g`: 17 F::mul_raw per k
   instead of 22 F::mul via 4x4 outer product), `s32`/`s33` CSE, and single-live-accumulator
   `DenseDot`/`DenseDotGF` for OOD `digits` and `r_row[v]` (without per-iteration `Prepared::new`).

Protocol-preserving: zero change to proof bytes, transcript, or verification equations.
Usage: python3 bincu_opt7_weights_merkle_pair.py [workspace_root]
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

    # 1. f5w24_one_tx.rs: shared C1/C2 Merkle index walk
    one_tx_p = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    replace_once(
        one_tx_p,
        r'''#[inline(never)]
fn merged_merkle_f5<H: Digest32>(
    proof: &[u8],
    p: &PreparedF5W24,
    folded_root: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut keys = merged_keys_f5(&p.queries);
    merged_tree_f5(proof, &keys, &p.roots[0], 0, hash)?;
    merged_tree_f5(proof, &keys, &p.roots[1], 1, hash)?;
    for k in &mut keys {
        *k = ((*k >> 10) << 8) | (*k & 255);
    }
    merged_tree_f5(proof, &keys, folded_root, 2, hash)
}''',
        r'''#[inline(never)]
fn verify_parents_pair_prefixed_f5<H: Digest32>(
    hash: H,
    root0: &[u8; 32],
    root1: &[u8; 32],
    ix: &mut [u32; QUERIES],
    buf_a0: &mut [PrefixedNode; QUERIES],
    buf_a1: &mut [PrefixedNode; QUERIES],
    mut n: usize,
    nodes0: &[u8],
    nodes1: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << 24) || nodes0.len() != nodes1.len() {
        return Err(Error::Parse);
    }
    let mut chk = 1usize;
    while chk < n {
        if ix[chk - 1] >= ix[chk] {
            return Err(Error::Parse);
        }
        chk += 1;
    }
    let mut buf_b0 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut buf_b1 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut sib_buf = PrefixedNode::new_parent_prefixed();
    let mut at = 0usize;
    let nodes_len = nodes0.len();

    let mut level = 0usize;
    while level < 24 {
        let (src0, dst0, src1, dst1): (
            &[PrefixedNode; QUERIES],
            &mut [PrefixedNode; QUERIES],
            &[PrefixedNode; QUERIES],
            &mut [PrefixedNode; QUERIES],
        ) = if (level & 1) == 0 {
            (buf_a0, &mut buf_b0, buf_a1, &mut buf_b1)
        } else {
            (&buf_b0, buf_a0, &buf_b1, buf_a1)
        };
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let cur = ix[i];
            let parent = cur >> 1;
            let out0 = dst0[w].digest_mut();
            let out1 = dst1[w].digest_mut();
            if i + 1 < n && (ix[i + 1] >> 1) == parent {
                hash.digest_into(&[&src0[i].0[6..40], &src0[i + 1].0[8..40]], out0);
                hash.digest_into(&[&src1[i].0[6..40], &src1[i + 1].0[8..40]], out1);
                ix[w] = parent;
                w += 1;
                i += 2;
            } else {
                let next_at = at + 32;
                if next_at > nodes_len {
                    return Err(Error::Parse);
                }
                let sib0 = &nodes0[at..next_at];
                let sib1 = &nodes1[at..next_at];
                if (cur & 1) == 0 {
                    hash.digest_into(&[&src0[i].0[6..40], sib0], out0);
                    hash.digest_into(&[&src1[i].0[6..40], sib1], out1);
                } else {
                    sib_buf.0[8..40].copy_from_slice(sib0);
                    hash.digest_into(&[&sib_buf.0[6..40], &src0[i].0[8..40]], out0);
                    sib_buf.0[8..40].copy_from_slice(sib1);
                    hash.digest_into(&[&sib_buf.0[6..40], &src1[i].0[8..40]], out1);
                }
                at = next_at;
                ix[w] = parent;
                w += 1;
                i += 1;
            }
        }
        n = w;
        level += 1;
    }
    if n != 1 || ix[0] != 0 || &buf_a0[0].0[8..40] != root0 || &buf_a1[0].0[8..40] != root1 {
        return Err(Error::Merkle);
    }
    let mut rem0 = &nodes0[at..];
    let mut rem1 = &nodes1[at..];
    while rem0.len() >= 8 {
        let w0 = u64::from_le_bytes([rem0[0], rem0[1], rem0[2], rem0[3], rem0[4], rem0[5], rem0[6], rem0[7]]);
        let w1 = u64::from_le_bytes([rem1[0], rem1[1], rem1[2], rem1[3], rem1[4], rem1[5], rem1[6], rem1[7]]);
        if (w0 | w1) != 0 {
            return Err(Error::Parse);
        }
        rem0 = &rem0[8..];
        rem1 = &rem1[8..];
    }
    Ok(())
}

#[inline(never)]
fn merged_tree_pair_f5<H: Digest32>(
    proof: &[u8],
    keys: &[u64; QUERIES],
    root0: &[u8; 32],
    root1: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut idx = [0u32; multiproof::MAX_MERGED];
    let mut buf_a0 = [PrefixedNode::new_parent_prefixed(); multiproof::MAX_MERGED];
    let mut buf_a1 = [PrefixedNode::new_parent_prefixed(); multiproof::MAX_MERGED];
    let mut dup = [0u8; 32];
    let mut d = 0usize;
    for &key in keys {
        let index = (key >> 8) as u32;
        let qi = (key & 0xff) as usize;
        let q = &proof[OFF_OPENINGS + qi * OPENING_BYTES..OFF_OPENINGS + (qi + 1) * OPENING_BYTES];
        if d > 0 && idx[d - 1] == index {
            batch_leaf_into_f5(hash, 0, q, &mut dup);
            if &buf_a0[d - 1].0[8..40] != &dup {
                return Err(Error::Merkle);
            }
            batch_leaf_into_f5(hash, 1, q, &mut dup);
            if &buf_a1[d - 1].0[8..40] != &dup {
                return Err(Error::Merkle);
            }
            continue;
        }
        batch_leaf_into_f5(hash, 0, q, buf_a0[d].digest_mut());
        batch_leaf_into_f5(hash, 1, q, buf_a1[d].digest_mut());
        idx[d] = index;
        d += 1;
    }
    let nodes0 = &proof[slot_offset(0)..slot_offset(1)];
    let nodes1 = &proof[slot_offset(1)..slot_offset(2)];
    verify_parents_pair_prefixed_f5(hash, root0, root1, &mut idx, &mut buf_a0, &mut buf_a1, d, nodes0, nodes1)
}

#[inline(never)]
fn merged_merkle_f5<H: Digest32>(
    proof: &[u8],
    p: &PreparedF5W24,
    folded_root: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut keys = merged_keys_f5(&p.queries);
    merged_tree_pair_f5(proof, &keys, &p.roots[0], &p.roots[1], hash)?;
    for k in &mut keys {
        *k = ((*k >> 10) << 8) | (*k & 255);
    }
    merged_tree_f5(proof, &keys, folded_root, 2, hash)
}''',
        "merged_merkle_f5 pair",
    )

    # 2. f5w24_weights.rs: clean scale_g + s32/s33 CSE + single-DenseDot OOD & DenseDotGF r_row
    weights_p = root / "crates/aspis-r1-cost-probe/src/f5w24_weights.rs"
    replace_once(
        weights_p,
        r'''use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{double_x_f, Quintic as F, QuinticCirclePoint};''',
        r'''use aspis_core::field::decic::{Decic as G, DenseDotGF};
use aspis_core::field::quintic::{double_x_f, DenseDot, Quintic as F, QuinticCirclePoint};''',
        "weights imports",
    )

    replace_once(
        weights_p,
        r'''    let s32 = groups[1]
        .add(groups[2])
        .add(groups[3])
        .add(groups[4])
        .add(groups[7])
        .add(groups[8])
        .add(groups[9])
        .add(groups[10])
        .add(groups[11])
        .add(groups[13]);
    let s33 = groups[0]
        .add(groups[1])
        .add(groups[2])
        .add(groups[6])
        .add(groups[7])
        .add(groups[8])
        .add(groups[9])
        .add(groups[10])
        .add(groups[11])
        .add(groups[12])
        .add(groups[13]);''',
        r'''    let g_common = groups[1]
        .add(groups[2])
        .add(groups[7])
        .add(groups[8])
        .add(groups[9])
        .add(groups[10])
        .add(groups[11])
        .add(groups[13]);
    let s32 = g_common.add(groups[3]).add(groups[4]);
    let s33 = g_common.add(groups[0]).add(groups[6]).add(groups[12]);''',
        "s32/s33 CSE",
    )

    replace_once(
        weights_p,
        r'''        let mut k = 0;
        while k < 3 {
            let base = 20 * k;
            let mut prod_f = F::ONE;
            let mut d = 0;
            while d < 3 {
                let off = base + 4 * (d + 2);
                let dot = digits[d][0]
                    .add(digits[d][1].mul(self.wide_factors[off + 1]))
                    .add(digits[d][2].mul(self.wide_factors[off + 2]))
                    .add(digits[d][3].mul(self.wide_factors[off + 3]));
                prod_f = if d == 0 { dot } else { prod_f.mul(dot) };
                d += 1;
            }
            let sc = prod_f.mul(kpow[5 + k]);
            let u1 = self.wide_factors[base + 1];
            let u2 = self.wide_factors[base + 2];
            let u3 = self.wide_factors[base + 3];
            let sv = [
                sc,
                sc.mul(self.wide_factors[base + 5]),
                sc.mul(self.wide_factors[base + 6]),
                sc.mul(self.wide_factors[base + 7]),
            ];
            let mut v = 0;
            while v < 4 {
                let t = sv[v];
                m[0][v] = m[0][v].add(t);
                m[1][v] = m[1][v].add(u1.mul(t));
                m[2][v] = m[2][v].add(u2.mul(t));
                m[3][v] = m[3][v].add(u3.mul(t));
                v += 1;
            }
            k += 1;
        }

        let scale_vec_f = |q: &[F; 10], d: usize| -> [F; 4] {
            let x = q[9 - 2 * TAU[d]];
            let y = q[8 - 2 * TAU[d]];
            let xy = x.mul(y);
            let c2 = y.sub(xy);
            [F::ONE.sub(x).sub(c2), x.sub(xy), c2, xy]
        };
        let factors = r.map(|t| t.add(t).sub(F::ONE));
        let mut k = 0;
        while k < 2 {
            let q = &self.points[k];
            let mut product_f = F::ONE;
            let mut flipped_f = F::ZERO;
            let mut i = 0;
            while i < 6 {
                let x = q[9 - 2 * TAU[2 + i / 2] - i % 2];
                let weight = F::ONE.sub(r[i]).add(x.mul(factors[i]));
                if k == 0 && i >= 4 {
                    if i == 4 {
                        flipped_f = product_f;
                    }
                    flipped_f = flipped_f.mul(F::ONE.sub(weight));
                }
                product_f = if i == 0 { weight } else { product_f.mul(weight) };
                i += 1;
            }
            let sc = if k == 0 {
                product_f.mul(kpow[1]).add(flipped_f.mul(kpow[3]))
            } else {
                product_f.mul(kpow[2])
            };
            let uu = scale_vec_f(q, 0);
            let vv = scale_vec_f(q, 1);
            let sv = [sc.mul(vv[0]), sc.mul(vv[1]), sc.mul(vv[2]), sc.mul(vv[3])];
            let mut v = 0;
            while v < 4 {
                let t = sv[v];
                m[0][v] = m[0][v].add(uu[0].mul(t));
                m[1][v] = m[1][v].add(uu[1].mul(t));
                m[2][v] = m[2][v].add(uu[2].mul(t));
                m[3][v] = m[3][v].add(uu[3].mul(t));
                v += 1;
            }
            k += 1;
        }

        let a = powers_g::<4>(fold[0]);
        let b = powers_g::<4>(fold[1]);
        let a1 = a[PERM[1]];
        let a2 = a[PERM[2]];
        let a3 = a[PERM[3]];
        let mut r_row = [G::ZERO; 4];
        let mut v = 0;
        while v < 4 {
            r_row[v] = a1
                .mul_f(m[1][v])
                .add(a2.mul_f(m[2][v]))
                .add(a3.mul_f(m[3][v]))
                .add_f(m[0][v]);
            v += 1;
        }
        let total = r_row[0]
            .add(r_row[1].mul(b[PERM[1]]))
            .add(r_row[2].mul(b[PERM[2]]))
            .add(r_row[3].mul(b[PERM[3]]));
        total.mul_m31(QUARTER.mul(QUARTER))''',
        r'''        let mut k = 0;
        while k < 3 {
            let base = 20 * k;
            let mut prod_f = F::ONE;
            let mut d = 0;
            while d < 3 {
                let off = base + 4 * (d + 2);
                let mut dd = DenseDot::new();
                dd.push(digits[d][1], self.wide_factors[off + 1]);
                dd.push(digits[d][2], self.wide_factors[off + 2]);
                dd.push(digits[d][3], self.wide_factors[off + 3]);
                let dot = digits[d][0].add(dd.finish());
                prod_f = if d == 0 { dot } else { prod_f.mul(dot) };
                d += 1;
            }
            let sc = prod_f.mul(kpow[5 + k]);
            let u1 = self.wide_factors[base + 1];
            let u2 = self.wide_factors[base + 2];
            let u3 = self.wide_factors[base + 3];
            let sv = [
                sc,
                sc.mul(self.wide_factors[base + 5]),
                sc.mul(self.wide_factors[base + 6]),
                sc.mul(self.wide_factors[base + 7]),
            ];
            let mut v = 0;
            while v < 4 {
                let t = sv[v];
                m[0][v] = m[0][v].add(t);
                m[1][v] = m[1][v].add(u1.mul(t));
                m[2][v] = m[2][v].add(u2.mul(t));
                m[3][v] = m[3][v].add(u3.mul(t));
                v += 1;
            }
            k += 1;
        }

        let a = powers_g::<4>(fold[0]);
        let b = powers_g::<4>(fold[1]);
        let a1 = a[PERM[1]];
        let a2 = a[PERM[2]];
        let a3 = a[PERM[3]];
        let mut r_row = [G::ZERO; 4];
        let mut v = 0;
        while v < 4 {
            let mut dg = DenseDotGF::new();
            dg.push(a1, m[1][v]);
            dg.push(a2, m[2][v]);
            dg.push(a3, m[3][v]);
            r_row[v] = dg.finish().add_f(m[0][v]);
            v += 1;
        }
        let mut total = r_row[0]
            .add(r_row[1].mul(b[PERM[1]]))
            .add(r_row[2].mul(b[PERM[2]]))
            .add(r_row[3].mul(b[PERM[3]]));

        let scale_g = |q: &[F; 10], d: usize, p: &[G; 4]| -> G {
            let x = q[9 - 2 * TAU[d]];
            let y = q[8 - 2 * TAU[d]];
            let lo = p[3].sub_f(F::ONE).mul_f_add(x, G::ONE);
            let hi = p[1].sub(p[2]).mul_f_add(x, p[2]);
            hi.sub(lo).mul_f_add(y, lo)
        };
        let factors = r.map(|t| t.add(t).sub(F::ONE));
        let mut k = 0;
        while k < 2 {
            let q = &self.points[k];
            let mut product_f = F::ONE;
            let mut flipped_f = F::ZERO;
            let mut i = 0;
            while i < 6 {
                let x = q[9 - 2 * TAU[2 + i / 2] - i % 2];
                let weight = F::ONE.sub(r[i]).add(x.mul(factors[i]));
                if k == 0 && i >= 4 {
                    if i == 4 {
                        flipped_f = product_f;
                    }
                    flipped_f = flipped_f.mul(F::ONE.sub(weight));
                }
                product_f = if i == 0 { weight } else { product_f.mul(weight) };
                i += 1;
            }
            let sc = if k == 0 {
                product_f.mul(kpow[1]).add(flipped_f.mul(kpow[3]))
            } else {
                product_f.mul(kpow[2])
            };
            let s0 = scale_g(q, 0, &a);
            let s1 = scale_g(q, 1, &b);
            total = total.add(s0.mul(s1).mul_f(sc));
            k += 1;
        }
        total.mul_m31(QUARTER.mul(QUARTER))''',
        "at_table_g",
    )
    print("Applied bincu_opt7_weights_merkle_pair.py cleanly.")


if __name__ == "__main__":
    main()
