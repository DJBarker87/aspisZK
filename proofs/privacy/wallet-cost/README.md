# Wallet-cost / one-extraction redirect-resistance modules (AspisWX*)

Status: closed pending the release rebuild. Eight Lean modules carried into the release tree on 7 December 2026 from the archive
branch `wip/privacy/pv-wcost` at `db325890153`, directory `evidence/wx-pin3-20261203/lean/`. Tool record; the mathematics is unchanged.

## What the modules are

They restate the redirect-resistance theorem for a table of compiled payments with a weaker extraction budget: the simulated
adversary asks the extractor at most once, at the first position where an honest statement is shared, and the extractor can be any
fixed function that does at least as well as the model's own (the `Dominates` condition). The result is then averaged over the
random schedule of payments in the same way as `RrFixAvgPublic`.

| Module | Role | Edited for the repaired pin |
|---|---|---|
| `AspisWXFirstSplit` | first-contact position, at-most-one extraction, scrub invariance | no |
| `AspisWXDominates` | the `Dominates` condition and non-vacuity witnesses | no |
| `AspisWXChain` | restatement of the redirect chain for the first-position adversary | no |
| `AspisWXTableIndep` | independence of the table from the public face | no |
| `AspisWXRrFinalM2Core` | table theorems of the final M2 form | no |
| `AspisWXRrFinalM2Avg` | averaged form | no |
| `AspisWXRrFinalM2AllPay` | compiled-payment form (uses `finite_compiled_schedule_side`) | yes |
| `AspisWXAvgPublic` | public-data averaged form (uses `compiledAvgRows_side`) | yes |

## The edit (conclusions unchanged)

In `AspisWXRrFinalM2AllPay` (4 binder lists, 10 argument lists) and `AspisWXAvgPublic` (2 binder lists, 14 argument lists):

* removed the hypotheses `range : I2.StdRangeInclusiveContains`, `mapRow : I2.StdArrayMapIdentityM31`, `optionEq : I1.StdOptionEqU32`,
  `andT : I1.StdFeeAndThenTransfer22`, `andW : I1.StdFeeAndThenWithdrawal22` (all in `docs/privacy/PREMISES-TO-DROP.tsv`) from every binder list
  and every call of `finite_compiled_schedule_side` and `compiledAvgRows_side`;
* retyped `reserve : I2.StdVecReserveContents` to `reserve : I2.StdVecTryReserveExactContents`, the same retype the tree's repaired
  `RrFixAvgPublic` carries (the repaired side lemmas take that row).

Nothing was added. The other six modules mention none of these hypotheses and are byte-identical to the originals.
The two edited files are byte-identical to the copies the redirect lane made at `aspis/rr-rehome-20261207` (`5ffc1d021e7`), which was checked by `diff`.
`AspisWXAvgSat` and `AspisWXFixedSat` from the same directory are not carried: nothing the redirect chain imports needs them.

Compiled in the quick environment into `OFFLOADS/codex-pv-pinrep-quickext-20261207/objects`; see `docs/privacy/QUICKEXT-RESULT.md`.
