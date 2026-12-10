# HVZK landing branch: merge decisions (10 December 2026)

Branch `codex/landing-hvzk-20261210`, started from archive `codex/hvzk-pin-20261209` (e92735473bb, HVZK step 3).
Tool record. Nothing proved by this file.

## Merges, in order

1. `codex/e2e-f13-hvzk-20261210` (82dde2e4b29): clean.
2. `codex/e2e-f16-hvzk-20261210` (688ef13f86f): add/add conflicts in five modules that both lines carry
   (`E2EAudit`, `E2ENativeDebitsJoin`, `E2ERequestCodecBridge`, `E2ESplCustodyBridge`, `E2EVerifierSoundness`).
   Common ancestor of the two lines for those files: `be0bf30502f` (round 3). The f13 line adds the carried-cell
   lamports contract (`PoolLamportsCarried`, extra arguments `cellLamports hLamportsCarried`) and the SPL chain; the f16
   line differs from the round-3 text only in doc comments and in the older signatures without those arguments.
   Decision: the f13 versions are kept in full (they are the later statement of the same theorems). The f16 comment
   wording ("3 standard axioms only" removed, "all six contract hypotheses") was not carried over where it conflicts.
   Risk recorded: f16 modules that import these five (`E2EExtractionCampaign` via `E2ENativeDebitsJoin`,
   `E2ETerminalAppendBridge`, `E2ETerminalAppendRun`) were last compiled against the older versions. They are
   re-compiled in the focused prep check and in the replay.
3. `wip/e2e-exh-hvzk` (533eab40bec): add/add in the same five modules, `docs/end-to-end/E2E-RESULT.md` and
   `PoolNativeLamportBounds32`. exh and f16 carry byte-identical code in the five modules (comment differences only), so
   the f13 versions are kept again. `E2E-RESULT.md`: three-way merge (base `be0bf30502f`), no conflict.
   `PoolNativeLamportBounds32`: the exh version (docstring "ADOPTED ROW (owner, 9 Dec 2026)") is kept.
4. `codex/ds-inv-20261208` (a22eef0959e): add/add in `PoolCombinedNative32`, `PoolDispatchAndInit6`,
   `PoolInvocationEnv7`, `PoolNativeLamportBounds32`. The f16 line holds retargeted copies (the Pool magic-number check
   written as `Array.index` + `PartialEqSlice.eq`, matching the emitted Pool; the ds-inv text uses
   `Slice.Insts.CoreCmpPartialEqArray.eq`). A three-way merge against the ds-inv commits that precede f16's copy
   (`0343e1a8613`, `3bdde0cb3e4`) gives exactly the f16 text, so the f16 retargeted copies are kept. The other 14 ds-inv
   modules (PoolDoubleSpend*, DoubleSpendInduction*, PoolCarriedBorrow) came through unchanged and are compiled against
   those four modules in the prep check.
5. `codex/e2e-f17-20261209` (cce59c60e49): add/add in `E2ELeafProvenanceInvariant` (f17 adds the `hDrv` conjunct to the
   deposit-event existential; three-way merge against the second-pass f16 text applied, 13 lines differ from f16's third
   pass) and `PoolNativeLamportBounds32` (docstring only, the "ADOPTED ROW" text kept). Dependents in f16 that destructure
   the changed existential are checked by compilation.

## Focused compile of the 71 added modules (before the replay)

Run on the build host in one serial pass, one capped scope per module, against the HVZK cone root plus the hvzk3 overlay
(records: `prep-compile-receipts.tsv` and `prep-compile-fixes.md` in this directory). 61 of 71 passed unchanged. The
other ten, and what was done (each a source change, listed here so nothing is attributed to an older text):

- `E2ENativeFaithfulJoin`, `E2ENativeDepositNonVacuity` (and `E2EExhAudit`, blocked by them): `PoolLamportsCarried`
  was ambiguous because the f13 line defines its own `AspisE2E.NativeJoin.PoolLamportsCarried` (body identical to the
  adopted `AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried`). The four binders `(lamportsCarried : ...)` in
  the two exh modules are now written with the adopted row's full name. No statement changes: the two definitions
  unfold to the same proposition. All three compile.
- `PoolDoubleSpendSeq58`, `PoolDoubleSpendSeq58V2`, `PoolDoubleSpendPreserve58`, `PoolDoubleSpendSeq58V3`,
  `PoolDoubleSpendSeq4`, `PoolDoubleSpendNonVacuity5` (the ds-inv double-spend line): these were written and compiled on
  the release of 8 December (main `61abe449c8f`), and they do not compile on the pin line. Two reasons, both found by the
  compile: (1) the pin of 9 December removed the `rowE : poolThenSomeUsize24` field from `Tx49.withdrawal` /
  `TxFee49.withdrawalFee` (`AspisTx49.lean`), so constructor patterns lose one name and every `rowE` argument and
  binder of the helper lemmas (V2, V3, Preserve58) is gone; (2) the emitted Pool decode functions
  (`decode_deposit_instruction_with_magic_v1`, the terminal request decoder) now bind the expected-magic slice
  (`Array.index`) before the comparison, so three `obtain` chains in V3 gain one `bind_ok_inv` step. Also the f16
  retargeted `PoolDispatchAndInit6` no longer imports `PoolDoubleSpendSeq58V3`, so `PoolDoubleSpendSeq4` imports it
  directly. Net effect on statements: only the removal of the retired `rowE` hypothesis from helper lemmas of V2, V3 and
  Preserve58 (a hypothesis that no longer exists in the structure); the headline theorems
  (`pool_sequence_no_double_spend`, `same_tx_double_spend_aborts`, the `_single_master` forms) are textually unchanged.
  All six compile after these edits. Statement-level review of these lemma changes is owed (AGENTS section 3:
  before/after of each premise removal); the diff is `git diff e92735473bb..HEAD -- proofs/sequence-invariants`.
- `E2EPoolCostT2`: unimported scratch file of the f17 line that redeclares three theorems of `E2EPoolCostProofs`;
  left out of the selection (not in the M-F1-7 receipt list).

## Modules left out of the selection

- `PoolMultiMasterFrame9` (ds-inv gm-dsinv9, "supplementary"): imports
  `contracts.CoreOptionResultCombinators_poolIsOkAnd`, a contract module the pin of 9 December 2026 removed from the
  selection. No module imports it. Not adding a retired contract row without the owner's word; the module stays in the
  source tree, outside the selection. DS-RESULT.md lists it as supplementary only.
- `proofs/end-to-end/DoubleSpendInductionMulti.lean` is byte-identical to
  `proofs/sequence-invariants/DoubleSpendInductionMulti.lean` (two branches, same module name). The
  sequence-invariants copy is the selected source.

## Carried with the merges, outside the selection

- Wallet page files from the e2e branches' merge of main f8885630f3c (`demo-solflare-browser/web/dupnf.js`,
  `flow-worker.js`, `page.js`, `test/dupnf-check.test.mjs`) and `tools/pinrep/lane_run.py`. Main already has them.
- `tools/e2e/*` (Pool cost generators), `tools/dsinv/check_log_completeness.sh`, docs of the e2e and sequence-invariant
  lines. No README or main-only docs merged.

## Selection

`build/proofs/selection/SELECTION-HVZK-20261210.tsv`, produced by `scripts/make_selection_hvzk.py`: the 10,212 rows of
`SELECTION-PIN-NEXT.tsv` as updated on the hvzk branch (hashes re-verified against the tree) plus the end-to-end and
sequence-invariant modules.

## Statement review of the ds-inv repairs (job hvzk-gates, 10 December 2026)

Scope: `git diff a22eef0959e HEAD -- proofs/sequence-invariants` (a22eef0959e is the ds-inv tip that was merged), read
statement by statement, plus the upstream definitions those statements use, compared between the ds-inv base (main
`61abe449c8f`) and this branch. Verdict: no headline or helper statement got weaker; the only statement changes are
removals of the retired hypothesis `rowE`, which strengthen the lemmas that had it.

Upstream definitions used by the repaired lemmas (`git diff 61abe449c8f HEAD`):
- `AspisRefine.BorrowFix24.WithdrawAntecedent18w`, `FeeAntecedent19w`, `TxFacts41`: definition bodies unchanged.
- `Tx49.withdrawal` / `TxFee49.withdrawalFee` (`AspisTx49.lean`), `Tx41.withdrawal` (`AspisAllKinds41.lean`): the field
  `rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24` is gone (one constructor argument fewer); no
  other field changed. The pin of 9 December removed the row because the rewritten Pool no longer calls
  `Option::then_some` on that path (`layout_same_page24` no longer takes it); `source24w`, `source_values24w`,
  `full_of_weak24` lost the same argument with conclusions unchanged.

Changed statements (before = a22eef0959e, after = this branch):

| Module | Declaration | Before | After | Effect |
|---|---|---|---|---|
| `PoolDoubleSpendSeq58V2` | `withdrawal_txPaymentNullifier_eq` | hypotheses `rowE`, `ant`, `facts`, ... | same without `rowE` | stronger (one hypothesis fewer), conclusion identical |
| `PoolDoubleSpendSeq58V2` | `withdrawalFee_txPaymentNullifier_eq` | with `rowE` | without `rowE` | stronger, conclusion identical |
| `PoolDoubleSpendSeq58V2` | `withdrawal_marker_post_discharged` | with `rowE` | without `rowE` | stronger, conclusion identical |
| `PoolDoubleSpendSeq58V2` | `withdrawalFee_marker_post_discharged` | with `rowE` | without `rowE` | stronger, conclusion identical |
| `PoolDoubleSpendSeq58V3` | `withdrawal_marker_key_eq` | with `rowE` | without `rowE` | stronger, conclusion identical |
| `PoolDoubleSpendSeq58V3` | `withdrawalFee_marker_key_eq` | with `rowE` | without `rowE` | stronger, conclusion identical |
| `PoolDoubleSpendSeq58V3` | `pool_sequence_no_double_spend_fee58_v3` (V3 namespace) | premise group 6 begins with `(rowE : ...poolThenSomeUsize24)` | that premise deleted; every other premise and the conclusion identical | stronger |

Proof-only changes (statements byte-identical): the constructor patterns `| withdrawal ... sys _ ant f` / `sys rowE ant f`
lose one binder in `PoolDoubleSpendSeq58` (`txClassFee58_failed_preserves_occupied`, `pool_sequence_no_double_spend_fee58`),
`PoolDoubleSpendSeq58V2` (`pool_sequence_no_double_spend_fee58_v2`), `PoolDoubleSpendPreserve58`
(`hPoolPreserve_discharged`, `pool_sequence_no_double_spend_fee58_v3` of that namespace, which never had `rowE` as a
premise); `PoolDoubleSpendSeq58V3` (`deposit_instruction_byte5_zero`, `terminal_decode_byte5_ne_zero`,
`load_terminal_inputs_ne_of_byte5_zero`) gains one `bind_ok_inv` step each for the `Array.index` bind that the emitted
decoders now perform before the magic comparison; `deposit49_txPaymentNullifier_none` loses one pattern binder.
`PoolDoubleSpendSeq4`: one added `import PoolDoubleSpendSeq58V3` (the f16 copy of `PoolDispatchAndInit6` no longer imports
it); no statement change. `PoolDoubleSpendNonVacuity5`: no source change.

Headlines (`pool_sequence_no_double_spend`, `same_tx_double_spend_aborts`, `pool_sequence_no_double_spend_single_master`,
`same_tx_double_spend_aborts_single_master`, `two_master_sequence_nonvacuous`, `two_master_sequence_instantiated`): text
unchanged; premises still include `hProc` (top-level Pool outcome agreement, open) and, for
`pool_sequence_no_double_spend`, `hCodecBridge : PoolVerifierCodecBridge`, whose statement is exactly the conclusion of
`AspisE2E.CodecBridge.pool_encode_verifier_decode_eq` (same constants, zero contract hypotheses) in this build. The
meaning of the headlines moved with the Pool translation of the 9 December pin (they now speak about the Pool code that
runs on devnet, `31ad377c…`), not with these repairs.

The four f16-retargeted modules (`PoolCombinedNative32`, `PoolDispatchAndInit6`, `PoolInvocationEnv7`,
`PoolNativeLamportBounds32`) differ from the ds-inv text in the hand-written trace definitions (`dispatchTrace32` and
the decoders' magic check written as `Array.index` + `PartialEqSlice.eq`, `match result` for `is_err`), matching the
emitted Pool; their simulation theorems against the emitted Pool compile, so the traces describe the emitted code.
`PoolNativeLamportBounds32`: docstring only ("ADOPTED ROW (owner, 9 Dec 2026)").
