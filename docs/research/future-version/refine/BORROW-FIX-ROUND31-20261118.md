Consumer: Layer 2, through `deposit_layer2_plug11` for the deposit as before; for the rollover mode with the System-created next page the tail is `layer2_of_local26` through the new `deposit_layer2_plug31` (AspisRolloverStatement31.lean), whose Layer 1 input is the proved `deposit_layer1_31`.

Answer (3): **`ReadBack30`, `SysMetas30` and `SystemMetas30` are no longer premises of the rollover deposit statement, but none of them is derivable from the adopted rows alone.** `ReadBack30` follows (`readback_of31`) from an instance of the adopted copy-out row at the last System call plus one candidate source-occurrence fact, `HelperLink31`. `SysMetas30` follows (`sysmetas_of31`) from `HelperLink31` plus one candidate SDK row, `SystemBuilderAccounts31`; `SystemMetas30` on the witness builder instruction follows (`systemMetas_of_builder31`) from `SystemBuilderAccounts31`. The round 30 finding is compiled: a trace that satisfies `Antecedent26`, `CpiFrames26`, candidate row S, `PageSystemOwned30` and `SysMetas30` after a System call, with `ReadBack30` false and `Frames4` false (`readback_finding31`). `deposit_layer1_31` restates `deposit_layer1_30` without the three candidates. The change is one of class, not of count: the remaining candidates are row S, `HelperLink31` and `SystemBuilderAccounts31`.

# Round 31 -- the three round 30 candidate premises of the FreshRollover deposit

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND31-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND31-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND31-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND31-20261118-evidence/AXIOMS.md).

## Item 1: derivations

| Round 30 candidate | Result | Theorem (file:line) | What it uses |
|---|---|---|---|
| `ReadBack30` | derivable only with a named extra fact | `readback_of31` (AspisRolloverLink31.lean:83) | `LastSystemCopyRow31`, an instance of the adopted copy-out row `copyOneStateAt` at the last System call (execution function = the emitted `invoke_signed_copy_v1`); the adopted clone row; `HelperLink31` (candidate); `helper_shape31` |
| `SysMetas30` | derivable only with named extra facts | `sysmetas_of31` (AspisRolloverPremises31.lean:49), `instr_metas31` (:29) | `HelperLink31`; `SystemBuilderAccounts31` (candidate SDK row); a helper run obtained from the handler success (`helper_run31`, :82) |
| `SystemMetas30` on the witness builder instruction | derivable only with a named extra fact | `systemMetas_of_builder31` (AspisRolloverPremises31.lean:24) | `SystemBuilderAccounts31` |

Computed from the emitted definition (`helper_shape31`, AspisRolloverHelper31.lean:80): if `create_or_allocate_pda_copy_v1` returns `Ok copy`, it built a list of instructions determined by the rent sysvar value, the amounts of `fresh_account_creation_amounts_v1` and the arguments (`HelperInstrs31`: one `create_account` when the page holds no lamports, otherwise `transfer` when the deficit is nonzero, then `allocate`, `assign`), and its last runtime call is `invoke_signed_copy_v1` on the three cloned infos with index 1, whose returned copy is `copy`. The clone row turns the cloned infos into the entry infos.

The candidate facts, in plain wording:

* `HelperLink31` (AspisRolloverLink31.lean:39): the instructions of the System calls of the entry body, in order, are the instructions `create_or_allocate_pda_copy_v1` builds from its arguments. It is the System analogue of the Token site, where `AtSuccessfulSites26` states that the call carries `plan.instruction`. `PrefixShape26` only says that each System call was built by some System builder at the page, not by which one or with which amounts; without the identification the copy the helper read back is not tied to any tree node (this is the content of the finding below).
* `SystemBuilderAccounts31` (AspisRolloverLink31.lean:60): the account lists of the four unseeded System builders (solana-system-interface 1.0.0): `create_account payer target ..` and `transfer payer target ..` list exactly payer and target; `allocate target ..` and `assign target ..` list exactly target.

Why no derivation from less. The four builders are opaque external declarations of the pinned emission, so their output cannot be computed from a definition ("argument-determined" gives the program id and the writable set through adopted rows, not the full list). `adopted_rows_leave_metas_open31` (AspisRolloverMetasGap31.lean:19) compiles: an instruction with one extra read-only meta on a third key satisfies the adopted program-id row and the adopted writable bound and violates the metas bound. Without `HelperLink31` the SDK row would not suffice either: `systemCall5`, used by `PrefixShape26`, also admits the seeded builder forms, whose metas include a base key (argued from the definition, not compiled).

## Item 2: the finding, compiled

`readback_finding31` (AspisRolloverFinding31.lean:27), on `RolloverRoot31` (AspisRolloverBad31.lean:57), the round 30 witness trace with the page left by the System call replaced by an empty page and the vault data emptied in the final state. It proves, from the hypotheses of the round 30 satisfier `rollover_antecedent30` and the four helper-run observations of `extras30`: `Antecedent26 .rollover` (22 conjuncts), `CpiFrames26`, `SystemBodies26` (candidate row S), `PageSystemOwned30`, `SysMetas30`, and `¬ ReadBack30` and `¬ Frames4 pool token vault [] root`. The page-prefix write guard is vacuous because the page is shorter than the prefix, so the final write is unconstrained. `Antecedent26` links the physical post-state of the System call to the helper's copy nowhere; `ReadBack30`, or a premise that implies it, cannot be dropped. The trace is built from `sites31`, `rollover_antecedent31` and `sys_eq31` (AspisRolloverBad31.lean), copies of the round 30 proofs with the changed page state.

## Item 3: the restated theorem

`deposit_layer1_31 : Statement31` (AspisRolloverStatement31.lean:49): every clause of the conclusion of `Statement26 .rollover` for the System-created next page, from `poolSystemTokenDistinct`, `SystemBuilderAccounts31`, `Antecedent31`, `CpiFrames26 root` and `SystemBodies26 system root`. It is `deposit_layer1_30` applied to `antecedent30_of31` (AspisRolloverPremises31.lean:116), which derives `Antecedent30` from `Antecedent31` and `SystemBuilderAccounts31`. `deposit_layer2_plug31` (:57) consumes it. `Antecedent31` (AspisRolloverPremises31.lean:72) is `Antecedent26 .rollover` with `pool ≠ system`, `PageSystemOwned30`, `HelperLink31` and `LastSystemCopyRow31`.

What remains, by class (full table in PREMISES.md):

* adopted rows and their instances: `Fixed10`, borrow and clone rows, entry data, lamports, owner and metadata rows, the copy-two and amount instances of the Token site, `CpiFrames26`, `poolSystemTokenDistinct`, and the new instance `LastSystemCopyRow31`;
* source-supplied occurrence and argument-determined facts: `AtSuccessfulSites26`, handler equation, mode entry, key distinctness, depth equations; and the new candidate `HelperLink31`;
* candidate rows: row S (`SystemBodies26`, unchanged), `SystemBuilderAccounts31` (new SDK row);
* domain and restriction: `pool ≠ system`, `PageSystemOwned30`.

## Witness against the new premises

* `helper_link_witness31` (AspisRolloverWitness31.lean:53): `HelperLink31` holds of the round 30 witness trace; the helper's instruction list is `[c.ix]` from the same observations (the amounts are `max m 1` and `0`, `amounts31`).
* `copy_row_consequent31` (:92): the consequent of the copy-row instance at the observed occurrence holds.
* Not built: one theorem showing `Antecedent31` and `SystemBuilderAccounts31` together on the tuple. `rollover_whole_and_consistent30` takes the metas premise before the observation list and the SDK row gives it from an observation, so the proof would have to be restated. `LastSystemCopyRow31` quantifies over every seed list and index of the opaque `invoke_signed_copy_v1`; its truth on the witness is not proved from the observations. The joint satisfiability of the new premise conjunction is shown piecewise only.

## What this round does not establish

The program-owned zeroed rollover preparation; transactions with several roots; other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; the corrected failed-transaction relation; adoption of row S, `HelperLink31` or `SystemBuilderAccounts31`. The result is conditional on the adopted rows, the candidates above and the observation list of the round 30 witness; the witness is not a model of the opaque externals. No suspension is lifted.

## Validation

Merged `origin/future-version` (no new commits). Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`, the list of round 30). Eight new Lean modules were compiled, each once in its final form against the objects of its final dependencies; every final attempt exit 0, capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and 7000 MiB). Peak RSS at most 4,796,900 KiB, cgroup peak at most 437,743,616 bytes, swap 0, wall time at most 2.18 s. No memory kill, no raised limit. Earlier focused attempts (corrections of tactic shapes and statements; the helper module took eleven attempts) are superseded. Reused unchanged: all round 13 to 30 objects. No byte list, tree or hash was evaluated; no package-wide build or adversarial suite was run.

## Handoff

Established: `readback_of31`, `sysmetas_of31`, `systemMetas_of_builder31` from the named facts above; the finding compiled (`readback_finding31`); `deposit_layer1_31` and `deposit_layer2_plug31`; `HelperLink31` on the witness trace. Added candidates: `HelperLink31`, `SystemBuilderAccounts31`; added adopted-row instance: `LastSystemCopyRow31`. Removed as premises: `ReadBack30`, `SysMetas30`, `SystemMetas30`. Remaining: adoption decisions on row S, `HelperLink31`, `SystemBuilderAccounts31`; one theorem for the joint witness of the new conjunction; the program-owned rollover preparation.

landing check exits 0.

Status: target not yet established.
