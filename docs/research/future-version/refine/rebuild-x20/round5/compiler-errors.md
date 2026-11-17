# Round 5 exact non-zero compiler diagnostics

Failed elaboration and failed diagnostic output are not accepted proof evidence.

## contracts.CoreArraySliceOps_sliceArrayEq

Attempt: `REBUILD-X20-R5-bound-contracts_CoreArraySliceOps_sliceArrayEq-1794874700870278167`. Exit: 1.

Source revision: `3b29d43dbc4f9ad740c2c9969735258caa3cc6bf`; source SHA-256: `5bfdb2099f893a989372e82aa5a3e44f8a0db54f8a07c7e851b42db91a9674af`.

```sh
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean FV_CAP_G=8 bash /home/dombarker/project-offloads/future-version-20261111/fv_slot.sh REBUILD-X20-R5-bound-contracts_CoreArraySliceOps_sliceArrayEq-1794874700870278167 600 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out/contracts/CoreArraySliceOps_sliceArrayEq.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/contracts/CoreArraySliceOps_sliceArrayEq.lean
```

stdout, verbatim:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/contracts/CoreArraySliceOps_sliceArrayEq.lean:21:4: error(lean.unknownIdentifier): Unknown constant `Aeneas.Std.Slice.Insts.CoreCmpPartialEqArray.eq`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/contracts/CoreArraySliceOps_sliceArrayEq.lean:22:6: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.ok` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Except.ok`
  [apply] `EST.Out.ok`
  [apply] `EStateM.Result.ok`
  [apply] `MatchResult.ok`
  [apply] `Result.ok`
  [apply] `Lean.Meta.DefEqArgsFirstPassResult.ok`
  [apply] `Std.Http.Response.ok`
  [apply] `Std.Http.Status.ok`
  [apply] `Result.match.ok`
  [apply] `Lean.Grind.CommRing.InvAtoms.ok`
  [apply] `Lean.Grind.CommRing.InvVars.ok`
  [apply] `Lean.Meta.Grind.CheckCoverageResult.ok`
'AspisContracts.CoreArraySliceOps.sliceArrayEq' depends on axioms: [sorryAx]

```

stderr, verbatim:

```text

```

## P0EnvAudit

Attempt: `REBUILD-X20-R5-bound-P0EnvAudit-1794880355395146628`. Exit: 1.

Source revision: `3b29d43dbc4f9ad740c2c9969735258caa3cc6bf`; source SHA-256: `13186834110a82aa03b5d8cee34255e96c929fd9bf07901fe612630f127056bf`.

```sh
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean FV_CAP_G=8 bash /home/dombarker/project-offloads/future-version-20261111/fv_slot.sh REBUILD-X20-R5-bound-P0EnvAudit-1794880355395146628 600 python3 -I /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/confine-writes.py /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out/P0EnvAudit.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/P0EnvAudit.lean
```

stdout, verbatim:

```text
'AspisR33.FailureBoundModel.failure_bound40P_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBoundModel.failure_le_per_query_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.effectiveProof_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.claims_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.execution_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verifier_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.derived_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.finalPart_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.typed_row33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.decision_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.old_accepts_new' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.new_accepts_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.prover_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/P0EnvAudit.lean:22:0: error: permission denied (error code: 13)
  file: /home/dombarker/project-offloads/future-version-20261111/p0/env/r33-import-graph.tsv

```

stderr, verbatim:

```text

```

## AspisR33ConstantWalk

Attempt: `REBUILD-X20-R5-bound-AspisR33ConstantWalk-1794880505340632564`. Exit: 1.

Source revision: `3b29d43dbc4f9ad740c2c9969735258caa3cc6bf`; source SHA-256: `ad6e7b256b15e355b2598ac4d4221526cf430df8b19f7ef68783fb9bb3fbde25`.

```sh
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean FV_CAP_G=8 bash /home/dombarker/project-offloads/future-version-20261111/fv_slot.sh REBUILD-X20-R5-bound-AspisR33ConstantWalk-1794880505340632564 600 python3 -I /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/confine-writes.py /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out/AspisR33ConstantWalk.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/AspisR33ConstantWalk.lean
```

stdout, verbatim:

```text
model_bound: 1035 project modules, 12344 project constants, 4062 library constants at the boundary, class iii modules reached: 0 []
model_bound: uses AspisFuture.StageD.perKind_margin: false
model_per_query: 1039 project modules, 12478 project constants, 4072 library constants at the boundary, class iii modules reached: 0 []
model_per_query: uses AspisFuture.StageD.perKind_margin: false
final_decoding40: 438 project modules, 3716 project constants, 1208 library constants at the boundary, class iii modules reached: 0 []
final_decoding40: uses AspisFuture.StageD.perKind_margin: false
both: 1039 project modules, 12479 project constants, 4072 library constants at the boundary, class iii modules reached: 0 []
both: uses AspisFuture.StageD.perKind_margin: false
import closure: 7450 modules, 1689 project modules, class iii imported: 21 [QvStage1Count, QvStage2Count, R1FinalSoundnessNumeric, WireBindingRecordCodec, SharedBinaryRecordGrammar, R1VerifierCallBudget, R19BudgetOriginalReads, R16DecisionCheckpoint, R16DecisionQueryModel, OraclePortSixSlotBudgetC3, R9PoolCheckpointCodec, R9PoolSavedTenModel, OraclePortCheckpoint, OraclePortCheckpointStateC3, OraclePortCheckpointAbiC5, OraclePortCheckpointSlicesC5, OraclePortCheckpointResumeC5, OraclePortCheckpointPreparedC5, OraclePortCheckpointOracleC5, OraclePortAcceptedContextC6, OraclePortFrozen2Checkpoint]
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/AspisR33ConstantWalk.lean:16:0: error: permission denied (error code: 13)
  file: /home/dombarker/project-offloads/future-version-20261111/p0/env/r33-final-model-measure.tsv

```

stderr, verbatim:

```text

```

## AxiomsBatch0

Attempt: `REBUILD-X20-R5-axioms-0-1794883879287134072`. Exit: 1.

Source revision: `76a8dc55cac1cf2ff32f9ce2b85995c0428d4ed7`; source SHA-256: `75cd795f2b381ed4380532a9ca9a247b7469c5a1bbc50237e0e4610a9e4d09cb`.

```sh
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/axioms/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean FV_CAP_G=8 bash /home/dombarker/project-offloads/future-version-20261111/fv_slot.sh REBUILD-X20-R5-axioms-0-1794883879287134072 600 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/axioms/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/axioms/out/AxiomsBatch0.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/axioms/src/AxiomsBatch0.lean
```

stdout, verbatim:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/axioms/src/AxiomsBatch0.lean:1:0: error: cannot import non-`module` contracts.TrustedStd_rangeClone from `module`

```

stderr, verbatim:

```text

```

Tooling/setup/comparison non-zero exits and their exact diagnostics are retained in [operational-nonzero.json](operational-nonzero.json).
