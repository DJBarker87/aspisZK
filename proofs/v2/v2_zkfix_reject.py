#!/usr/bin/env python3
"""Prover-only rejection-sampling overlay for private F masks (ZK128.md change 2).

Applies on top of the design-of-record workspace (before or after
`v2_zkfix_seed.py`). Touches ONLY `crates/aspis-r1-cost-probe/src/f5w24_prover.rs`
(compiled exclusively under `#[cfg(feature = "prover")]`), leaving the verifier,
public transcript sampling, wire format, and SBF programs byte-identical.

Specification (`ZK128.md`, Field sampling and composition):
- Let U = 2^256, p = 2^31 - 1, f = p^5, and R = U mod f = 381116250383543610507298442165971595567872.
- Accept the little-endian 256-bit block iff its integer value is strictly below U - R,
  then reduce modulo f via `ordinary_sample_f`.
- On rejection, hash the 37-byte input `col_seed || LE32(row) || 0x01` and apply the
  same threshold test.
- On two rejections, return `Err(Error::Semantic)`.
"""

from pathlib import Path
import sys


def replace_once(path: Path, old: str, new: str, label: str) -> None:
    text = path.read_text()
    count = text.count(old)
    assert count == 1, f"{label}: expected 1 match in {path}, found {count}"
    path.write_text(text.replace(old, new, 1))


def patch_prover_rs(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"

    old_derive = '''fn derive_f5_column<H: Digest32>(
    hash: H,
    domain_sep: &[u8],
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
) -> [F; 1024] {
    let seed = hash.digest(&[domain_sep, nonce, ctx_bytes]);
    let mut out = [F::ZERO; 1024];
    for row in 0..1024 {
        let block = hash.digest(&[&seed, &(row as u32).to_le_bytes()]);
        out[row] = ordinary_sample_f(&block);
    }
    out
}

fn derive_balanced_d<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> [F; 1024] {
    let mut d = derive_f5_column(hash, b"UNPROVED:V2:F5W24:MASK-D", nonce, ctx_bytes);
    // Find an inactive row whose S2 coefficient index is NOT in the 280 selected mask indices.
    let mut fix_row = None;
    for j in 0..1024 {
        if !selected(j) {
            let r = Variant::S2.row(j);
            if masks[r >> 4] & (1u16 << (r & 15)) == 0 {
                fix_row = Some(r);
                break;
            }
        }
    }
    let fix = fix_row.expect("inactive spare row for D");
    let sum = inactive_sum_f(&d, masks);
    d[fix] = d[fix].sub(sum);
    debug_assert_eq!(inactive_sum_f(&d, masks), F::ZERO);
    d
}

fn derive_balanced_h_padding<H: Digest32>(
    hash: H,
    domain_sep: &[u8],
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> [F; 1024] {
    let mut pad = derive_f5_column(hash, domain_sep, nonce, ctx_bytes);
    let mut last_inactive = 0usize;
    for row in 0..1024 {
        if masks[row >> 4] & (1u16 << (row & 15)) != 0 {
            pad[row] = F::ZERO;
        } else {
            last_inactive = row;
        }
    }
    let sum = inactive_sum_f(&pad, masks);
    pad[last_inactive] = pad[last_inactive].sub(sum);
    debug_assert_eq!(inactive_sum_f(&pad, masks), F::ZERO);
    pad
}'''

    new_derive = '''/// Exact threshold `U - (U mod p^5)` where `U = 2^256` and `p = 2^31 - 1`,
/// stored as little-endian 64-bit limbs `[w0, w1, w2, w3]`.
/// Because `U - R = floor(U / p^5) * p^5` is an exact multiple of `|F| = p^5`,
/// accepting a uniform 256-bit little-endian block iff `x < U - R` and reducing
/// modulo `p^5` produces an exact uniform element of `F` with zero modular bias.
pub const UNIFORM_F_LIMIT_LE_U64: [u64; 4] = [
    0x0000_4fff_ffff_dd00,
    0x0000_1bff_ffff_ba00,
    0xffff_ffff_ffff_fba0,
    0xffff_ffff_ffff_ffff,
];

/// Return `Some(ordinary_sample_f(block))` iff the little-endian 256-bit
/// integer encoded by `block` is strictly less than `U - (U mod p^5)`.
#[inline(always)]
pub fn try_sample_f_uniform(block: &[u8; 32]) -> Option<F> {
    let x3 = u64::from_le_bytes(block[24..32].try_into().unwrap());
    let x2 = u64::from_le_bytes(block[16..24].try_into().unwrap());
    let x1 = u64::from_le_bytes(block[8..16].try_into().unwrap());
    let x0 = u64::from_le_bytes(block[0..8].try_into().unwrap());
    if [x3, x2, x1, x0]
        < [
            UNIFORM_F_LIMIT_LE_U64[3],
            UNIFORM_F_LIMIT_LE_U64[2],
            UNIFORM_F_LIMIT_LE_U64[1],
            UNIFORM_F_LIMIT_LE_U64[0],
        ]
    {
        Some(ordinary_sample_f(block))
    } else {
        None
    }
}

/// Sample one uniform private `F` mask entry for `(col_seed, row)` using the
/// two-try rejection sampler specified in `ZK128.md`:
/// - Try 0 hashes the 36-byte input `col_seed || LE32(row)`.
/// - On rejection (`>= U - R`), try 1 hashes the 37-byte input
///   `col_seed || LE32(row) || 0x01`.
/// - On two rejections, returns `Err(Error::Semantic)`.
#[inline]
pub fn sample_f_uniform_row<H: Digest32>(
    hash: H,
    col_seed: &[u8; 32],
    row: u32,
) -> Result<F, Error> {
    let row_le = row.to_le_bytes();
    let block0 = hash.digest(&[col_seed, &row_le]);
    if let Some(v) = try_sample_f_uniform(&block0) {
        return Ok(v);
    }
    let block1 = hash.digest(&[col_seed, &row_le, &[1u8]]);
    try_sample_f_uniform(&block1).ok_or(Error::Semantic)
}

fn derive_f5_column<H: Digest32>(
    hash: H,
    domain_sep: &[u8],
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
) -> Result<[F; 1024], Error> {
    let seed = hash.digest(&[domain_sep, nonce, ctx_bytes]);
    let mut out = [F::ZERO; 1024];
    for row in 0..1024 {
        out[row] = sample_f_uniform_row(hash, &seed, row as u32)?;
    }
    Ok(out)
}

fn derive_balanced_d<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> Result<[F; 1024], Error> {
    let mut d = derive_f5_column(hash, b"UNPROVED:V2:F5W24:MASK-D", nonce, ctx_bytes)?;
    // Find an inactive row whose S2 coefficient index is NOT in the 280 selected mask indices.
    let mut fix_row = None;
    for j in 0..1024 {
        if !selected(j) {
            let r = Variant::S2.row(j);
            if masks[r >> 4] & (1u16 << (r & 15)) == 0 {
                fix_row = Some(r);
                break;
            }
        }
    }
    let fix = fix_row.expect("inactive spare row for D");
    let sum = inactive_sum_f(&d, masks);
    d[fix] = d[fix].sub(sum);
    debug_assert_eq!(inactive_sum_f(&d, masks), F::ZERO);
    Ok(d)
}

fn derive_balanced_h_padding<H: Digest32>(
    hash: H,
    domain_sep: &[u8],
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> Result<[F; 1024], Error> {
    let mut pad = derive_f5_column(hash, domain_sep, nonce, ctx_bytes)?;
    let mut last_inactive = 0usize;
    for row in 0..1024 {
        if masks[row >> 4] & (1u16 << (row & 15)) != 0 {
            pad[row] = F::ZERO;
        } else {
            last_inactive = row;
        }
    }
    let sum = inactive_sum_f(&pad, masks);
    pad[last_inactive] = pad[last_inactive].sub(sum);
    debug_assert_eq!(inactive_sum_f(&pad, masks), F::ZERO);
    Ok(pad)
}'''

    replace_once(p, old_derive, new_derive, "f5w24_prover.rs rejection sampler")

    old_calls = '''    let d_rows = Box::new(derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks));
    let h1_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H1-PAD", &private_col_seed, &ctx_bytes, &masks));
    let h2_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H2-PAD", &private_col_seed, &ctx_bytes, &masks));'''

    new_calls = '''    let d_rows = Box::new(derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks)?);
    let h1_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H1-PAD", &private_col_seed, &ctx_bytes, &masks)?);
    let h2_pad_rows = Box::new(derive_balanced_h_padding(hash, b"UNPROVED:V2:F5H:H2-PAD", &private_col_seed, &ctx_bytes, &masks)?);'''

    replace_once(p, old_calls, new_calls, "f5w24_prover.rs propagate sampling error")


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    patch_prover_rs(root)
    print("v2_zkfix_reject.py applied cleanly")


if __name__ == "__main__":
    main()
