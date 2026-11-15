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

Rule from now on: maps are produced by aspis_trust_classify.py from each program's externals.tsv, and every class change against the previous version is listed here (Y1 checks it).

## Backfill: pre-v2 transitions (from zk-73's C3 run over d5be496dbdf -> 0ab843154e4 -> a1c9c03137c -> dc146b86e44)

C3 counts a row appearing or disappearing as a change; so does this changelog from now on.

| # | program | transition | item | old | new | cause |
|---|---|---|---|---|---|---|
| 1 | verifier | r2 (d5be) -> STD rebuild (0ab8) | Option PartialEq::eq | no row | HM-D | added (missed by the caller-list map); HM-D was the crate+last-segment collision, reverted to HM-C in v2 |
| 2 | verifier | same | Option FromResidual::from_residual | no row | HM-C | added (found by zk-73) |
| 3 | verifier | same | Result Clone::clone | HM-C | TrustedStd | collision slip; reverted to HM-C in v2 |
| 4 | verifier | same | Box TryFrom::try_from | no row | allocator + TrustedStd | added (found by the lead's full check) |
| 5 | Pool | 20261114 map (0ab8) -> first r2f map (a1c9) | Option PartialEq::eq | HM-C | HM-D | collision slip; reverted in v2 |
| 6 | Pool | same | Rent Sysvar::get | RuntimeRent | RuntimeClockSlotBinding | collision slip (found by zk-73's Y1); reverted in v2 |
| 7-9 | Pool | same (also appended to the 20261114 file at 5e7c87609b8) | invoke_copy_v1, invoke_copy_two_v1, invoke_signed_copy_two_v1 | no row | RuntimeCpi + S2TrustedSdkBorrow | round 2f CPI read-back boundaries |

Superseded files, kept for history: ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv, ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv, ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv (superseded by ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv); ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv (superseded by the r2f Pool map; it still says FLAG for MaybeUninit, which v2 records as none). Current maps: ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv and ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv, both produced by aspis_trust_classify.py. C3 output is attached to each research commit that changes a map.

## Round 2h (shared code), landed on aspis-next cf9838a697c (2026-11-15)

Five verifier rows are removed and none are added. No row changes class. The source is x7-c2 externals-verifier.tsv (future-version b1b9036bb7c). aspis_trust_classify.py gives 45 rows with 0 unmapped. Against the v2 map, exactly these five rows are gone, matching zk-73's externals-removed-for-trust-map.tsv row for row.

| # | program | change | row | class | removed by | callers at the head |
|---|---|---|---|---|---|---|
| 1 | verifier | removed | core::option Try for Option::branch | HM-C | part 1, 6d17913cc58 | field.rs:415, 420, 1126, 1127; r0/scalar.rs:63, 80, 99 |
| 2 | verifier | removed | core::option FromResidual<Option<!>>::from_residual | HM-C | part 1, 6d17913cc58 | same (row added at 0ab843154e4) |
| 3 | verifier | removed | core::array::iter IntoIterator for [T; N]::into_iter | HM-B | part 2, cf9838a697c | r0_transcript.rs:203 |
| 4 | verifier | removed | core::array::iter Iterator for IntoIter::next | HM-B | part 2, cf9838a697c | r0_transcript.rs:203 |
| 5 | verifier | removed | core::array::iter::IntoIter (type) | HM-B | part 2, cf9838a697c | r0_transcript.rs:203 |

The maps of record are not regenerated here, at zk-73's request: the pin emission must also contain round 2f's fix and round 2g. The current maps stay ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv and ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv until the combined head. The Pool externals at 2h are unchanged against its base 2fb55442b62. That base lacks round 2f, so its table (69 rows) is not compared with the 72-row map of record.

The refinement work list re-keys CM31::from_le_bytes, QM31::from_le_bytes and QueryScan::scan to the 2h text when the combined emission exists. Verifier ELF at cf9838a697c: 02ce4424722f7232966d19cc5080a3c1908542b153cfb6723c78e2d7cb4d5a17, the measurement build with the PIN2 Pool id. It is not the pin ELF.

Recorded in advance for the combined head:
- Round 2f's final fix, 43f80fd9d67, adds two CPI read-back boundaries: invoke_signed_copy_v1 (account_write.rs:111) and invoke_signed_copy_owner_and_account_v1 (:133).
- The lead checked both bodies. Each makes one invoke_signed. On error it returns the error unchanged and copies nothing. Otherwise it copies the owner, lamports and data of the indexed account by value; the second also returns the payer's owner and nothing else of the payer.
- Both are form 4, class RuntimeCpi + S2TrustedSdkBorrow.
- A dry run on r2f-43f80fd9d67 pool/externals.tsv gives 74 rows, 0 unmapped: the r2f map plus these two rows.
- They enter the changelog as rows when the combined map is committed.

## Combined head 80a44547ef4 (aspis-next: 2h + 2f final + 2g), maps regenerated (2026-11-15)

Emission: lane F3's X7 run W/f3/r2g/x7c/runs/r2g-80a44547ef4, MANIFEST commit 80a44547ef4d5dfbd64f563be2a316db0502f61b. externals.tsv sha256:
- verifier e4c64b37d9ecb19fb75f6144117ff394b8751cf6da2e185723d24cd238316b07;
- Pool ababce9f044466af9e324f92676f2e95cf97d1c6d54d3ec87675a48519b62fcf.
Copies are in maps-80a44547ef4/. aspis_trust_classify.py gives verifier 45 rows and Pool 74 rows, both with 0 unmapped.

New maps of record:
- ASPIS-VERIFIER-TRUST-MAP-80a44547ef4.tsv supersedes ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv;
- ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv supersedes ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv.

The verifier map is identical, row for row, to the 2h dry run. The Pool map is identical, row for row and including the caller lists, to the dry run on r2f-43f80fd9d67. So round 2g changes no external and no class.

| program | item | old | new | transition | cause |
|---|---|---|---|---|---|
| verifier | Try for Option branch | HM-C | NONE | v2 -> 80a44547ef4 | round 2h part 1 (6d17913cc58) |
| verifier | FromResidual Option from_residual | HM-C | NONE | same | round 2h part 1 |
| verifier | IntoIterator into_iter | HM-B | NONE | same | round 2h part 2 (cf9838a697c) |
| verifier | IntoIter next | HM-B | NONE | same | round 2h part 2 |
| verifier | IntoIter (type) | HM-B | NONE | same | round 2h part 2 |
| pool | invoke_signed_copy_v1 | no row | RuntimeCpi + S2TrustedSdkBorrow | r2f 17ac974ab2e -> 80a44547ef4 | round 2f final fix (43f80fd9d67), body checked by the lead |
| pool | invoke_signed_copy_owner_and_account_v1 | no row | RuntimeCpi + S2TrustedSdkBorrow | same | same |

Cross-map check with the client map (asked by zk-73 for zk-72's lane r3d). The rows shared with client-externals-p2rb3/classify-out.tsv are 9 verifier rows and 5 Pool rows.
- core::array::{[T; N]}::map is HM-D on both sides. Range::clone is TrustedStd on both sides.
- The Pool rows match 5 of 5.
- Of the 9 verifier rows, 2 differ only by an annotation (`CoreIteratorAny (new, HM-B class)` against `CoreIteratorAny`; same class, by C3's own rule).
- alloc::collections::TryReserveError differs: the client file has TrustedStd / HM-B types, from the pre-v2 r2 map, and the maps of record have AllocatorABICompilerSourceToELF + TrustedStd, a change logged under v2. The client file is stale. The client classification is re-run with the current classes on zk-72's final emission path.

## Round 2i return data (lane inventory, 21257e92f27)

Status: target not yet established

Lane copies only. Contracts and classes are the lead's decision B at research
82900be03b2, not a new classification or a discharged runtime contract.

| program | item | old | new | transition | cause |
|---|---|---|---|---|---|
| verifier | solana_program program set_return_data | RuntimeReturnData | no row | 80a44547ef4 -> round 2i | SDK body opaque behind output boundary |
| verifier | aspis_r1_cost_probe_program set_return_data_v1 | no row | RuntimeReturnData | same | form 5 output boundary, decision B |
| pool | solana_program program get_return_data | RuntimeReturnData | no row | same | SDK body opaque behind combined boundary |
| pool | aspis_pool account_write invoke_for_return_data_v1 | no row | RuntimeCpi + RuntimeReturnData | same | form 6 clear/invoke/get boundary, decision B |
