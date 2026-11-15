# Trust-map changelog (every class change against the previous map version)

## 2026-11-15, v2 maps from aspis_trust_classify.py (full-path rules)

Cause: the 2026-11-15 regenerations (ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv and the first r2f Pool map) matched rows on crate + last path segment, which collided (solana_sysvar Rent::get with Clock::get; core::option eq with core::array eq). Found by zk-73's Y1 diff of the Pool map. Replaced by aspis_trust_classify.py, which classifies every externals.tsv row by explicit rules on the full Rust path (0 unmapped: verifier 50/50 at 4dceeaab48e, Pool 72/72 at r2f-17ac974ab2e). ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv (std + SDK + runtime in one file) supersedes the verifier STD-20261115 and SDK-20261114 maps; the r2f Pool map is overwritten in place with the v2 output.

| program | item | old class | new class | why |
|---|---|---|---|---|
| Pool | solana_sysvar Rent::get | RuntimeClockSlotBinding | RuntimeRent | collision fix (the slip Y1 found) |
| Pool, verifier | core::option PartialEq<Option<T>>::eq | CoreArraySliceOps (HM-D) | CoreOptionResultCombinators (HM-C) | collision fix (Option eq belongs to HM-C, as in the original r2 intent) |
| verifier | core::result Clone for Result::clone | TrustedStd | HM-C | collision fix (HM-C member) |
| verifier | alloc::collections::TryReserveError | TrustedStd / HM-B types | allocator + TrustedStd | consistency with the Pool map |
| verifier | core::array::iter::IntoIter (type) | TrustedStd / HM-B types | HM-B | label made exact |
| verifier | core::str::error::Utf8Error | TrustedStd / HM-B types | TrustedStd | label made exact |
| Pool | core::mem::MaybeUninit | FLAG | none (type referenced by no emitted definition) | as decided 2026-11-14 |
| Pool | core::str::from_utf8 | TrustedStd member str::from_utf8 | TrustedStd | label only |
| Pool | solana_rent::Rent (type) | RuntimeRent | TrustedStd | planted: no such change in the maps |

Rule from now on: maps are produced by aspis_trust_classify.py from each program's externals.tsv, and every class change against the previous version is listed here (Y1 checks it).
