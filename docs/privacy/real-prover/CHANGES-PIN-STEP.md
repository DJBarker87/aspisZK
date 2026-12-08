# What the prover pin step changed in the two page privacy theorems

Status: closed pending the release rebuild. The numbers below were read from `docs/privacy/PINSTEP-HEADLINE-DIFF.tsv` (made by script from the statements before and after the step; `docs/privacy/PINREP-RESULT.md` explains the method). The theorems are `PTOP.R2L.Rel2.privacy_browser_page_release` (`proofs/privacy/real-prover/release/Rel2RelBrowser.lean`) and its Rust twin `PTOP.R2L.Rel2.privacy_rust_page_release` (`Rel2RelRust.lean`). Both have the same hypotheses.

## In plain words

The prover Rust was rewritten in a few small places so that nine Rust standard-library behaviours no longer have to be assumed (a plain `match` or comparison replaced a call into the standard library). Each of those behaviours had been a hypothesis of the theorem. They are gone. One other hypothesis, the one that says a 72-element reservation succeeds, stayed, with a changed type, because the Rust now reserves with `try_reserve_exact` instead of `reserve`. The conclusion of the theorems is the same proposition (the check on all 40 headlines found 0 changed conclusions; some helper definitions inside the statements changed). The theorems are not yet rebuilt in one clean replay; compiled objects for them exist as focused results on the build host.

## Counts

| | before the pin step | after the pin step |
|---|---:|---:|
| explicit binders (hypotheses and data) | 75 | 66 |
| of these, hypotheses of sort `Prop` | 42 | 33 |
| plus the structure hypothesis `wc` | 1 | 1 |
| explicit hypotheses in all | 43 | 34 |

## Hypotheses that no longer bind (9)

| Hypothesis | Rust standard-library behaviour it assumed | Class in `OWNER-APPROVAL-LIST.md` |
|---|---|---|
| `rangeRow` | `RangeInclusive::contains` on `usize` | adopted 7 Dec 2026 |
| `contents` | `Vec::reserve` leaves the elements unchanged | adopted before 7 Dec 2026 |
| `hopt32` | equality on `Option<u32>` | adopted before 7 Dec 2026 |
| `andT` | `Option::and_then` in the transfer fee computation | adopted before 7 Dec 2026 |
| `andW` | `Option::and_then` in the withdrawal fee computation | adopted before 7 Dec 2026 |
| `has_slice` | `Vec::as_slice` | adopted before 7 Dec 2026 |
| `tfRow` | `TryFrom<Vec<QM31>>` for an array | adopted 7 Dec 2026 |
| `optEq` | equality on `Option<QM31>` | adopted 7 Dec 2026 |
| `hopt_as_ref` | `Option::as_ref` on a commitment | adopted 7 Dec 2026 |

The Rust rewrite that removed each one is listed in section 8 of `OWNER-APPROVAL-LIST.md`.

## Hypothesis whose type changed (1)

| Hypothesis | Before | After |
|---|---|---|
| `reserve72` | `I2.StdVecReserveRows72Success` (a `Vec::reserve` call succeeds) | `I2.StdVecTryReserveExactRows72Success` (one specific `try_reserve_exact` of 72 elements on a 64-element vector of `PoolV1PairCopyRowLinkV1` returns `Ok`); defined in `proofs/prover-rust/merkle-and-storage/lean/StdReserveSuccess10.lean` |

`reserve72` is an allocation-success hypothesis. It is not a library row and was not put to the owner as one.

## Hypotheses added (0)

None. The only new name in the statement is the changed type above.

## What has not been changed by this step

The other 32 `Prop` hypotheses keep their names and types. The owner's record of adoption is unchanged; no row was adopted or withdrawn by this step. The exhibit theorem `PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release` went from 34 to 27 `Prop` hypotheses by the same rewrites (see `PINSTEP-HEADLINE-DIFF.tsv`), and its bundle `StdRowsNoPlatform` no longer has the field `rangeUsize`.
