# Round 6 non-zero Lean exits

## P0EnvAudit — exit 1 (unchanged round 5 receipt reused)

stdout.log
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

stderr.log
```text
```

time.log
```text
Command exited with non-zero status 1
	Command being timed: "timeout 600 python3 -I /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/confine-writes.py /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out/P0EnvAudit.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/P0EnvAudit.lean"
	User time (seconds): 2.45
	System time (seconds): 1.10
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.58
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 4404332
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 6
	Minor (reclaiming a frame) page faults: 103038
	Voluntary context switches: 135
	Involuntary context switches: 126
	Swaps: 0
	File system inputs: 696
	File system outputs: 8
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1
```

exit
```text
1
```

## AspisR33ConstantWalk — exit 1 (unchanged round 5 receipt reused)

stdout.log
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

stderr.log
```text
```

time.log
```text
Command exited with non-zero status 1
	Command being timed: "timeout 600 python3 -I /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/confine-writes.py /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/out/AspisR33ConstantWalk.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round5/bound/src/AspisR33ConstantWalk.lean"
	User time (seconds): 16.54
	System time (seconds): 1.54
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:18.10
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 4456416
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 28
	Minor (reclaiming a frame) page faults: 107581
	Voluntary context switches: 129
	Involuntary context switches: 239
	Swaps: 0
	File system inputs: 5728
	File system outputs: 8
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1
```

exit
```text
1
```

## Inspect0 — exit 1

stdout.log
```text
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisPoolSeedCreationTrace.0.Aeneas.Std.core.result.Result.is_ok.match_1.splitter","owner":"AspisPoolSeedCreationTrace","type":"{T : Type u_1} → {E : Type u_2} → (motive : Aeneas.Std.core.result.Result.{u_1, u_2} T E → Sort u_3) → (x : Aeneas.Std.core.result.Result.{u_1, u_2} T E) → ((a : T) → motive (Aeneas.Std.core.result.Result.Ok.{u_1, u_2} a)) → ((a : E) → motive (Aeneas.Std.core.result.Result.Err.{u_1, u_2} a)) → motive x"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed","AspisX2.solana_system_interface.instruction.transfer"],"kind":"inductive","name":"AspisRefine.Pool.SeedCreationCalls","owner":"AspisPoolSeedCreationTrace","type":"{R : Type} → AspisX2.processor.PoolCpiRuntimeV1.{0} R → AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → Aeneas.Std.Str → Aeneas.Std.Usize → solana_pubkey.Pubkey → Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8) → R → AspisX2.account_write.AccountCopyV1 → R → Prop"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell"],"kind":"def","name":"AspisRefine.Pool.seedCreationInfos","owner":"AspisPoolSeedCreationTrace","type":"AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisPoolSeedCreationTrace.0.AspisX2.processor.create_or_allocate_pda_copy_v1.match_2.splitter","owner":"AspisPoolSeedCreationTrace","type":"(motive : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) (Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64) → Sort u_1) → (cf1 : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) (Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64)) → ((val1 : Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} val1)) → ((residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual)) → motive cf1"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Pool.seedCreationInfos._proof_1","owner":"AspisPoolSeedCreationTrace","type":"LE.le.{0} 4 (Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual.match_1.eq_2","owner":"AspisPoolSeedCreationTrace","type":"∀ {E : Type u_1} (motive : Aeneas.Std.core.result.Result.{0, u_1} Aeneas.Std.Never E → Sort u_2) (e : E) (h_1 : (x : Aeneas.Std.Never) → motive (Aeneas.Std.core.result.Result.Ok.{0, u_1} x)) (h_2 : (e : E) → motive (Aeneas.Std.core.result.Result.Err.{0, u_1} e)),\n  Eq.{u_2}\n    (match Aeneas.Std.core.result.Result.Err.{0, u_1} e with\n    | Aeneas.Std.core.result.Result.Ok.{0, u_1} x => h_1 x\n    | Aeneas.Std.core.result.Result.Err.{0, u_1} e => h_2 e)\n    (h_2 e)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell"],"kind":"theorem","name":"AspisRefine.Pool.seedCreationInfos._proof_2","owner":"AspisPoolSeedCreationTrace","type":"∀ (payer account base system : AspisX2.solana_account_info.AccountInfo), Eq.{1} (List.length.{0} (List.cons.{0} payer (List.cons.{0} account (List.cons.{0} base (List.cons.{0} system List.nil.{0}))))) ↑4#usize"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.Aeneas.Std.core.result.Result.is_ok.match_1.eq_2","owner":"AspisPoolSeedCreationTrace","type":"∀ {T : Type u_1} {E : Type u_2} (motive : Aeneas.Std.core.result.Result.{u_1, u_2} T E → Sort u_3) (a : E) (h_1 : (a : T) → motive (Aeneas.Std.core.result.Result.Ok.{u_1, u_2} a)) (h_2 : (a : E) → motive (Aeneas.Std.core.result.Result.Err.{u_1, u_2} a)),\n  Eq.{u_3}\n    (match Aeneas.Std.core.result.Result.Err.{u_1, u_2} a with\n    | Aeneas.Std.core.result.Result.Ok.{u_1, u_2} a => h_1 a\n    | Aeneas.Std.core.result.Result.Err.{u_1, u_2} a => h_2 a)\n    (h_2 a)"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisPoolSeedCreationTrace.0.AspisX2.vault.parse_coption_pubkey.match_3.splitter","owner":"AspisPoolSeedCreationTrace","type":"(motive : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) Unit → Sort u_1) → (cf1 : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) Unit) → ((a : Unit) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a)) → ((residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual)) → motive cf1"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed","AspisX2.solana_system_interface.instruction.create_account_with_seed","AspisX2.solana_system_interface.instruction.transfer"],"kind":"def","name":"AspisRefine.Pool.SeedCreationCalls.casesOn","owner":"AspisPoolSeedCreationTrace","type":"∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R} {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str} {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey} {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} {a : R} {motive : (a_1 : AspisX2.account_write.AccountCopyV1) → (a_2 : R) → AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds a a_1 a_2 → Prop} {a_1 : AspisX2.account_write.AccountCopyV1} {a_2 : R} (t : AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds a a_1 a_2), (∀ (out : R) (copy : AspisX2.account_write.AccountCopyV1) (amount : Aeneas.Std.U64) (instruction : AspisX2.solana_instruction.Instruction) (builder : Eq.{1} (AspisX2.solana_system_interface.instruction.create_account_with_seed payer.key account.key base.key seed amount (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} instruction)) (call : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst a instruction (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → (∀ (middle out : R) (copy : AspisX2.account_write.AccountCopyV1) (allocate assign : AspisX2.solana_instruction.Instruction) (allocateBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate)) (assignBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign)) (allocateCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst a allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) middle))) (assignCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst middle assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → (∀ (funded allocated out : R) (copy : AspisX2.account_write.AccountCopyV1) (deficit : Aeneas.Std.U64) (transfer allocate assign : AspisX2.solana_instruction.Instruction) (transferBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.transfer payer.key account.key deficit) (Aeneas.Std.Result.ok.{0} transfer)) (allocateBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate)) (assignBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign)) (transferCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke.{0} inst a transfer (AspisRefine.Pool.seedCreationInfos payer account base system)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) funded))) (allocateCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst funded allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) allocated))) (assignCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst allocated assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → motive a_1 a_2 t"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.AspisX2.processor.create_or_allocate_pda_copy_v1.match_2.eq_2","owner":"AspisPoolSeedCreationTrace","type":"∀ (motive : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) (Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64) → Sort u_1) (residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) (h_1 : (val1 : Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} val1)) (h_2 : (residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual)),\n  Eq.{u_1}\n    (match Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual with\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} val1 => h_1 val1\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual => h_2 residual)\n    (h_2 residual)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed","AspisX2.solana_system_interface.instruction.create_account_with_seed","AspisX2.solana_system_interface.instruction.transfer"],"kind":"other","name":"AspisRefine.Pool.SeedCreationCalls.rec","owner":"AspisPoolSeedCreationTrace","type":"∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R} {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str} {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey} {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} {a : R} {motive : (a_1 : AspisX2.account_write.AccountCopyV1) → (a_2 : R) → AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds a a_1 a_2 → Prop}, (∀ (out : R) (copy : AspisX2.account_write.AccountCopyV1) (amount : Aeneas.Std.U64) (instruction : AspisX2.solana_instruction.Instruction) (builder : Eq.{1} (AspisX2.solana_system_interface.instruction.create_account_with_seed payer.key account.key base.key seed amount (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} instruction)) (call : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst a instruction (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → (∀ (middle out : R) (copy : AspisX2.account_write.AccountCopyV1) (allocate assign : AspisX2.solana_instruction.Instruction) (allocateBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate)) (assignBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign)) (allocateCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst a allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) middle))) (assignCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst middle assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → (∀ (funded allocated out : R) (copy : AspisX2.account_write.AccountCopyV1) (deficit : Aeneas.Std.U64) (transfer allocate assign : AspisX2.solana_instruction.Instruction) (transferBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.transfer payer.key account.key deficit) (Aeneas.Std.Result.ok.{0} transfer)) (allocateBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate)) (assignBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign)) (transferCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke.{0} inst a transfer (AspisRefine.Pool.seedCreationInfos payer account base system)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) funded))) (allocateCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst funded allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) allocated))) (assignCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst allocated assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → ∀ {a_1 : AspisX2.account_write.AccountCopyV1} {a_2 : R} (t : AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds a a_1 a_2), motive a_1 a_2 t"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.AspisX2.vault.parse_coption_pubkey.match_3.eq_1","owner":"AspisPoolSeedCreationTrace","type":"∀ (motive : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) Unit → Sort u_1) (a : Unit) (h_1 : (a : Unit) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a)) (h_2 : (residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual)),\n  Eq.{u_1}\n    (match Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a with\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a => h_1 ()\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual => h_2 residual)\n    (h_1 a)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisRefine.Pool.seedCreationSeeds","owner":"AspisPoolSeedCreationTrace","type":"Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8) → Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8))"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.AspisX2.vault.parse_coption_pubkey.match_3.eq_2","owner":"AspisPoolSeedCreationTrace","type":"∀ (motive : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) Unit → Sort u_1) (residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) (h_1 : (a : Unit) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a)) (h_2 : (residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual)),\n  Eq.{u_1}\n    (match Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual with\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} a => h_1 ()\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual => h_2 residual)\n    (h_2 residual)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Pool.seedCreationSeeds._proof_1","owner":"AspisPoolSeedCreationTrace","type":"LE.le.{0} 1 (Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.solana_rent.Rent","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_account_info.AccountInfo.data_is_empty","AspisX2.solana_rent.Rent.minimum_balance","AspisX2.solana_sdk_ids.native_loader.id","AspisX2.solana_sdk_ids.system_program.id","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed","AspisX2.solana_system_interface.instruction.create_account_with_seed","AspisX2.solana_system_interface.instruction.transfer","AspisX2.solana_account_info.AccountInfo.impl.lamports","solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq","AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone"],"kind":"theorem","name":"AspisRefine.Pool.seed_creation_calls","owner":"AspisPoolSeedCreationTrace","type":"∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R), AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone → ∀ (runtime out : R) (payer account base system : AspisX2.solana_account_info.AccountInfo) (seed : Aeneas.Std.Str) (size : Aeneas.Std.Usize) (owner : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)) (rent : AspisX2.solana_rent.Rent) (copy : AspisX2.account_write.AccountCopyV1), Eq.{1} (AspisX2.processor.create_or_allocate_with_seed_copy_with_rent_v1.{0} inst runtime payer account base seed system size owner seeds rent) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) → AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed","AspisX2.solana_system_interface.instruction.create_account_with_seed","AspisX2.solana_system_interface.instruction.transfer"],"kind":"def","name":"AspisRefine.Pool.SeedCreationCalls.recOn","owner":"AspisPoolSeedCreationTrace","type":"∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R} {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str} {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey} {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} {a : R} {motive : (a_1 : AspisX2.account_write.AccountCopyV1) → (a_2 : R) → AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds a a_1 a_2 → Prop} {a_1 : AspisX2.account_write.AccountCopyV1} {a_2 : R} (t : AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds a a_1 a_2), (∀ (out : R) (copy : AspisX2.account_write.AccountCopyV1) (amount : Aeneas.Std.U64) (instruction : AspisX2.solana_instruction.Instruction) (builder : Eq.{1} (AspisX2.solana_system_interface.instruction.create_account_with_seed payer.key account.key base.key seed amount (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} instruction)) (call : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst a instruction (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → (∀ (middle out : R) (copy : AspisX2.account_write.AccountCopyV1) (allocate assign : AspisX2.solana_instruction.Instruction) (allocateBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate)) (assignBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign)) (allocateCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst a allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) middle))) (assignCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst middle assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → (∀ (funded allocated out : R) (copy : AspisX2.account_write.AccountCopyV1) (deficit : Aeneas.Std.U64) (transfer allocate assign : AspisX2.solana_instruction.Instruction) (transferBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.transfer payer.key account.key deficit) (Aeneas.Std.Result.ok.{0} transfer)) (allocateBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate)) (assignBuilder : Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign)) (transferCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke.{0} inst a transfer (AspisRefine.Pool.seedCreationInfos payer account base system)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) funded))) (allocateCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst funded allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) allocated))) (assignCall : Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst allocated assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out))), motive copy out ⋯) → motive a_1 a_2 t"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Pool.seedCreationSeeds._proof_2","owner":"AspisPoolSeedCreationTrace","type":"∀ (seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)), Eq.{1} (List.length.{0} (List.cons.{0} seeds List.nil.{0})) ↑1#usize"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.Aeneas.Std.core.result.Result.is_ok.match_1.eq_1","owner":"AspisPoolSeedCreationTrace","type":"∀ {T : Type u_1} {E : Type u_2} (motive : Aeneas.Std.core.result.Result.{u_1, u_2} T E → Sort u_3) (a : T) (h_1 : (a : T) → motive (Aeneas.Std.core.result.Result.Ok.{u_1, u_2} a)) (h_2 : (a : E) → motive (Aeneas.Std.core.result.Result.Err.{u_1, u_2} a)),\n  Eq.{u_3}\n    (match Aeneas.Std.core.result.Result.Ok.{u_1, u_2} a with\n    | Aeneas.Std.core.result.Result.Ok.{u_1, u_2} a => h_1 a\n    | Aeneas.Std.core.result.Result.Err.{u_1, u_2} a => h_2 a)\n    (h_1 a)"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisPoolSeedCreationTrace.0.Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual.match_1.splitter","owner":"AspisPoolSeedCreationTrace","type":"{E : Type u_1} → (motive : Aeneas.Std.core.result.Result.{0, u_1} Aeneas.Std.Never E → Sort u_2) → (r : Aeneas.Std.core.result.Result.{0, u_1} Aeneas.Std.Never E) → ((x : Aeneas.Std.Never) → motive (Aeneas.Std.core.result.Result.Ok.{0, u_1} x)) → ((e : E) → motive (Aeneas.Std.core.result.Result.Err.{0, u_1} e)) → motive r"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual.match_1.eq_1","owner":"AspisPoolSeedCreationTrace","type":"∀ {E : Type u_1} (motive : Aeneas.Std.core.result.Result.{0, u_1} Aeneas.Std.Never E → Sort u_2) (x : Aeneas.Std.Never) (h_1 : (x : Aeneas.Std.Never) → motive (Aeneas.Std.core.result.Result.Ok.{0, u_1} x)) (h_2 : (e : E) → motive (Aeneas.Std.core.result.Result.Err.{0, u_1} e)),\n  Eq.{u_2}\n    (match Aeneas.Std.core.result.Result.Ok.{0, u_1} x with\n    | Aeneas.Std.core.result.Result.Ok.{0, u_1} x => h_1 x\n    | Aeneas.Std.core.result.Result.Err.{0, u_1} e => h_2 e)\n    (h_1 x)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed","AspisX2.solana_system_interface.instruction.create_account_with_seed","AspisX2.solana_system_interface.instruction.transfer"],"kind":"constructor","name":"AspisRefine.Pool.SeedCreationCalls.create","owner":"AspisPoolSeedCreationTrace","type":"∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R} {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str} {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey} {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} (runtime out : R) (copy : AspisX2.account_write.AccountCopyV1) (amount : Aeneas.Std.U64) (instruction : AspisX2.solana_instruction.Instruction), Eq.{1} (AspisX2.solana_system_interface.instruction.create_account_with_seed payer.key account.key base.key seed amount (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} instruction) → Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst runtime instruction (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) → AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed","AspisX2.solana_system_interface.instruction.transfer"],"kind":"constructor","name":"AspisRefine.Pool.SeedCreationCalls.fundAllocate","owner":"AspisPoolSeedCreationTrace","type":"∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R} {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str} {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey} {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} (runtime funded allocated out : R) (copy : AspisX2.account_write.AccountCopyV1) (deficit : Aeneas.Std.U64) (transfer allocate assign : AspisX2.solana_instruction.Instruction), Eq.{1} (AspisX2.solana_system_interface.instruction.transfer payer.key account.key deficit) (Aeneas.Std.Result.ok.{0} transfer) → Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate) → Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign) → Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke.{0} inst runtime transfer (AspisRefine.Pool.seedCreationInfos payer account base system)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) funded)) → Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst funded allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) allocated)) → Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst allocated assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) → AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisPoolSeedCreationTrace.0.AspisX2.processor.create_or_allocate_pda_copy_v1.match_2.eq_1","owner":"AspisPoolSeedCreationTrace","type":"∀ (motive : Aeneas.Std.core.ops.control_flow.ControlFlow.{0, 0} (Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) (Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64) → Sort u_1) (val1 : Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64) (h_1 : (val1 : Prod.{0, 0} Aeneas.Std.U64 Aeneas.Std.U64) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} val1)) (h_2 : (residual : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.Never AspisX2.solana_program_error.ProgramError) → motive (Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual)),\n  Eq.{u_1}\n    (match Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} val1 with\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Continue.{0, 0} val1 => h_1 val1\n    | Aeneas.Std.core.ops.control_flow.ControlFlow.Break.{0, 0} residual => h_2 residual)\n    (h_1 val1)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","solana_pubkey.Pubkey","AspisX2.alloc.rc.Rc","AspisX2.core.cell.RefCell","AspisX2.solana_system_interface.instruction.allocate_with_seed","AspisX2.solana_system_interface.instruction.assign_with_seed"],"kind":"constructor","name":"AspisRefine.Pool.SeedCreationCalls.allocate","owner":"AspisPoolSeedCreationTrace","type":"∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R} {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str} {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey} {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} (runtime middle out : R) (copy : AspisX2.account_write.AccountCopyV1) (allocate assign : AspisX2.solana_instruction.Instruction), Eq.{1} (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner) (Aeneas.Std.Result.ok.{0} allocate) → Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner) (Aeneas.Std.Result.ok.{0} assign) → Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst runtime allocate (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) middle)) → Eq.{1} (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst middle assign (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) → AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out"}
axiom AspisX2.solana_system_interface.instruction.create_account_with_seed : solana_pubkey.Pubkey →
  solana_pubkey.Pubkey →
    solana_pubkey.Pubkey →
      Aeneas.Std.Str →
        Aeneas.Std.U64 →
          Aeneas.Std.U64 → solana_pubkey.Pubkey → Aeneas.Std.Result.{0} AspisX2.solana_instruction.Instruction
inductive AspisRefine.Pool.SeedCreationCalls : {R : Type} →
  AspisX2.processor.PoolCpiRuntimeV1.{0} R →
    AspisX2.solana_account_info.AccountInfo →
      AspisX2.solana_account_info.AccountInfo →
        AspisX2.solana_account_info.AccountInfo →
          AspisX2.solana_account_info.AccountInfo →
            Aeneas.Std.Str →
              Aeneas.Std.Usize →
                solana_pubkey.Pubkey →
                  Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8) →
                    R → AspisX2.account_write.AccountCopyV1 → R → Prop
number of parameters: 11
constructors:
AspisRefine.Pool.SeedCreationCalls.create : ∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R}
  {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str}
  {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey}
  {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} (runtime out : R)
  (copy : AspisX2.account_write.AccountCopyV1) (amount : Aeneas.Std.U64)
  (instruction : AspisX2.solana_instruction.Instruction),
  Eq.{1}
      (AspisX2.solana_system_interface.instruction.create_account_with_seed payer.key account.key base.key seed amount
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner)
      (Aeneas.Std.Result.ok.{0} instruction) →
    Eq.{1}
        (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst runtime instruction
          (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)
          1#usize)
        (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) →
      AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out
AspisRefine.Pool.SeedCreationCalls.allocate : ∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R}
  {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str}
  {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey}
  {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} (runtime middle out : R)
  (copy : AspisX2.account_write.AccountCopyV1) (allocate assign : AspisX2.solana_instruction.Instruction),
  Eq.{1}
      (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner)
      (Aeneas.Std.Result.ok.{0} allocate) →
    Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner)
        (Aeneas.Std.Result.ok.{0} assign) →
      Eq.{1}
          (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst runtime allocate
            (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds))
          (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) middle)) →
        Eq.{1}
            (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst middle assign
              (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)
              1#usize)
            (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) →
          AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out
AspisRefine.Pool.SeedCreationCalls.fundAllocate : ∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R}
  {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str}
  {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey}
  {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} (runtime funded allocated out : R)
  (copy : AspisX2.account_write.AccountCopyV1) (deficit : Aeneas.Std.U64)
  (transfer allocate assign : AspisX2.solana_instruction.Instruction),
  Eq.{1} (AspisX2.solana_system_interface.instruction.transfer payer.key account.key deficit)
      (Aeneas.Std.Result.ok.{0} transfer) →
    Eq.{1}
        (AspisX2.solana_system_interface.instruction.allocate_with_seed account.key base.key seed
          (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner)
        (Aeneas.Std.Result.ok.{0} allocate) →
      Eq.{1} (AspisX2.solana_system_interface.instruction.assign_with_seed account.key base.key seed owner)
          (Aeneas.Std.Result.ok.{0} assign) →
        Eq.{1}
            (AspisX2.processor.PoolCpiRuntimeV1.invoke.{0} inst runtime transfer
              (AspisRefine.Pool.seedCreationInfos payer account base system))
            (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) funded)) →
          Eq.{1}
              (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed.{0} inst funded allocate
                (AspisRefine.Pool.seedCreationInfos payer account base system)
                (AspisRefine.Pool.seedCreationSeeds seeds))
              (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) allocated)) →
            Eq.{1}
                (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst allocated assign
                  (AspisRefine.Pool.seedCreationInfos payer account base system)
                  (AspisRefine.Pool.seedCreationSeeds seeds) 1#usize)
                (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) →
              AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out
constructor AspisRefine.Pool.SeedCreationCalls.create : ∀ {R : Type} {inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R}
  {payer account base system : AspisX2.solana_account_info.AccountInfo} {seed : Aeneas.Std.Str}
  {size : Aeneas.Std.Usize} {owner : solana_pubkey.Pubkey}
  {seeds : Aeneas.Std.Slice.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)} (runtime out : R)
  (copy : AspisX2.account_write.AccountCopyV1) (amount : Aeneas.Std.U64)
  (instruction : AspisX2.solana_instruction.Instruction),
  Eq.{1}
      (AspisX2.solana_system_interface.instruction.create_account_with_seed payer.key account.key base.key seed amount
        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U64 size) owner)
      (Aeneas.Std.Result.ok.{0} instruction) →
    Eq.{1}
        (AspisX2.processor.PoolCpiRuntimeV1.invoke_signed_copy_v1.{0} inst runtime instruction
          (AspisRefine.Pool.seedCreationInfos payer account base system) (AspisRefine.Pool.seedCreationSeeds seeds)
          1#usize)
        (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} copy) out)) →
      AspisRefine.Pool.SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out
'AspisRefine.Pool.SeedCreationCalls' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
'AspisRefine.Pool.SeedCreationCalls.create' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect0.lean:36:17: error(lean.unknownIdentifier): Unknown identifier `CollectAxioms.runM`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect0.lean:37:83: error(lean.invalidField): Invalid field notation: Type of
  fresh
is not known; cannot resolve field `toList`

Hint: Consider replacing the field projection with a call to one of the following:
  • `Array.toList.{u}`
  • `ByteArray.toList`
  • `Finset.toList.{u_1}`
  • `FloatArray.toList`
  • `ForIn.toList.{u, u_1}`
  • `FreeAddMonoid.toList.{u_1}`
  • `FreeMonoid.toList.{u_1}`
  • `Multiset.toList.{u_1}`
  • `Nondet.toList`
  • `Option.toList.{u_1}`
  • `RelSeries.toList.{u_1}`
  • `String.toList`
  • `Vector.toList.{u_1}`
  • `Aesop.PersistentHashSet.toList.{u_1}`
  • `Array.Perm.toList.{u_1}`
  • `Batteries.BinomialHeap.toList.{u}`
  • `Lean.AssocList.toList.{u, v}`
  • `Lean.MessageLog.toList`
  • `Lean.PHashSet.toList.{u}`
  • `Lean.PersistentArray.toList.{u}`
  • `Lean.PersistentHashMap.toList.{u_1, u_2}`
  • `Lean.PersistentHashSet.toList.{u_1}`
  • `Lean.RBMap.toList.{u, v}`
  • `Lean.RBTree.toList.{u}`
  • `Lean.SMap.toList.{u, v}`
  • `Lean.SSet.toList.{u}`
  • `List.Vector.toList.{u_1}`
  • `Std.DHashMap.toList.{u, v}`
  • `Std.DTreeMap.toList.{u, v}`
  • `Std.ExtDTreeMap.toList.{u, v}`
  • `Std.ExtTreeMap.toList.{u, v}`
  • `Std.ExtTreeSet.toList.{u}`
  • `Std.HashMap.toList.{u, v}`
  • `Std.HashSet.toList.{u}`
  • `Std.Iter.toList.{w}`
  • `Std.IterM.toList.{w, w'}`
  • `Std.Rcc.toList.{u}`
  • `Std.Rci.toList.{u}`
  • `Std.Rco.toList.{u}`
  • `Std.Ric.toList.{u}`
  • `Std.Rii.toList.{u}`
  • `Std.Rio.toList.{u}`
  • `Std.Roc.toList.{u}`
  • `Std.Roi.toList.{u}`
  • `Std.Roo.toList.{u}`
  • `Std.Slice.toList.{u_1, u_2}`
  • `Std.TreeMap.toList.{u, v}`
  • `Std.TreeSet.toList.{u}`
  • `Vector.Perm.toList.{u_1}`
  • `Lean.Omega.Coeffs.toList`
  • `Std.DHashMap.Const.toList.{u, v}`
  • `Std.DHashMap.Raw.toList.{u, v}`
  • `Std.DTreeMap.Const.toList.{u, v}`
  • `Std.DTreeMap.Raw.toList.{u, v}`
  • `Std.ExtDTreeMap.Const.toList.{u, v}`
  • `Std.HashMap.Raw.toList.{u, v}`
  • `Std.HashSet.Raw.toList.{u}`
  • `Std.Http.Headers.toList`
  • `Std.Http.Trailer.toList`
  • `Std.Internal.IndexMultiMap.toList.{u, v}`
  • `Std.Iter.Total.toList.{w}`
  • `Std.IterM.Total.toList.{w, w'}`
  • `Std.Legacy.Range.toList`
  • `Std.TreeMap.Raw.toList.{u, v}`
  • `Std.TreeSet.Raw.toList.{u}`
  • `Aeneas.Data.ListN.ListN.toList.{u_1}`
  • `Batteries.BinomialHeap.Imp.Heap.toList.{u_1}`
  • `Lean.Data.AC.Expr.toList`
  • `Lean.Meta.RefinedDiscrTree.LazyEntry.toList`
  • `Std.DHashMap.Internal.AssocList.toList.{v, u}`
  • `Std.DHashMap.Raw.Const.toList.{u, v}`
  • `Std.DTreeMap.Internal.Impl.toList.{u, v}`
  • `Std.DTreeMap.Internal.Zipper.toList.{u, v}`
  • `Std.DTreeMap.Raw.Const.toList.{u, v}`
  • `Std.DTreeMap.Internal.Impl.Const.toList.{u, v}`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect0.lean:41:16: error(lean.unknownIdentifier): Unknown identifier `CollectAxioms.runM`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect0.lean:44:113: error(lean.invalidField): Invalid field notation: Type of
  cached
is not known; cannot resolve field `toList`

Hint: Consider replacing the field projection with a call to one of the following:
  • `Array.toList.{u}`
  • `ByteArray.toList`
  • `Finset.toList.{u_1}`
  • `FloatArray.toList`
  • `ForIn.toList.{u, u_1}`
  • `FreeAddMonoid.toList.{u_1}`
  • `FreeMonoid.toList.{u_1}`
  • `Multiset.toList.{u_1}`
  • `Nondet.toList`
  • `Option.toList.{u_1}`
  • `RelSeries.toList.{u_1}`
  • `String.toList`
  • `Vector.toList.{u_1}`
  • `Aesop.PersistentHashSet.toList.{u_1}`
  • `Array.Perm.toList.{u_1}`
  • `Batteries.BinomialHeap.toList.{u}`
  • `Lean.AssocList.toList.{u, v}`
  • `Lean.MessageLog.toList`
  • `Lean.PHashSet.toList.{u}`
  • `Lean.PersistentArray.toList.{u}`
  • `Lean.PersistentHashMap.toList.{u_1, u_2}`
  • `Lean.PersistentHashSet.toList.{u_1}`
  • `Lean.RBMap.toList.{u, v}`
  • `Lean.RBTree.toList.{u}`
  • `Lean.SMap.toList.{u, v}`
  • `Lean.SSet.toList.{u}`
  • `List.Vector.toList.{u_1}`
  • `Std.DHashMap.toList.{u, v}`
  • `Std.DTreeMap.toList.{u, v}`
  • `Std.ExtDTreeMap.toList.{u, v}`
  • `Std.ExtTreeMap.toList.{u, v}`
  • `Std.ExtTreeSet.toList.{u}`
  • `Std.HashMap.toList.{u, v}`
  • `Std.HashSet.toList.{u}`
  • `Std.Iter.toList.{w}`
  • `Std.IterM.toList.{w, w'}`
  • `Std.Rcc.toList.{u}`
  • `Std.Rci.toList.{u}`
  • `Std.Rco.toList.{u}`
  • `Std.Ric.toList.{u}`
  • `Std.Rii.toList.{u}`
  • `Std.Rio.toList.{u}`
  • `Std.Roc.toList.{u}`
  • `Std.Roi.toList.{u}`
  • `Std.Roo.toList.{u}`
  • `Std.Slice.toList.{u_1, u_2}`
  • `Std.TreeMap.toList.{u, v}`
  • `Std.TreeSet.toList.{u}`
  • `Vector.Perm.toList.{u_1}`
  • `Lean.Omega.Coeffs.toList`
  • `Std.DHashMap.Const.toList.{u, v}`
  • `Std.DHashMap.Raw.toList.{u, v}`
  • `Std.DTreeMap.Const.toList.{u, v}`
  • `Std.DTreeMap.Raw.toList.{u, v}`
  • `Std.ExtDTreeMap.Const.toList.{u, v}`
  • `Std.HashMap.Raw.toList.{u, v}`
  • `Std.HashSet.Raw.toList.{u}`
  • `Std.Http.Headers.toList`
  • `Std.Http.Trailer.toList`
  • `Std.Internal.IndexMultiMap.toList.{u, v}`
  • `Std.Iter.Total.toList.{w}`
  • `Std.IterM.Total.toList.{w, w'}`
  • `Std.Legacy.Range.toList`
  • `Std.TreeMap.Raw.toList.{u, v}`
  • `Std.TreeSet.Raw.toList.{u}`
  • `Aeneas.Data.ListN.ListN.toList.{u_1}`
  • `Batteries.BinomialHeap.Imp.Heap.toList.{u_1}`
  • `Lean.Data.AC.Expr.toList`
  • `Lean.Meta.RefinedDiscrTree.LazyEntry.toList`
  • `Std.DHashMap.Internal.AssocList.toList.{v, u}`
  • `Std.DHashMap.Raw.Const.toList.{u, v}`
  • `Std.DTreeMap.Internal.Impl.toList.{u, v}`
  • `Std.DTreeMap.Internal.Zipper.toList.{u, v}`
  • `Std.DTreeMap.Raw.Const.toList.{u, v}`
  • `Std.DTreeMap.Internal.Impl.Const.toList.{u, v}`
```

stderr.log
```text
```

time.log
```text
Command exited with non-zero status 1
	Command being timed: "timeout 600 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/out/Inspect0.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect0.lean"
	User time (seconds): 3.99
	System time (seconds): 1.59
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:05.61
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 2731412
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 4
	Minor (reclaiming a frame) page faults: 107469
	Voluntary context switches: 170
	Involuntary context switches: 88
	Swaps: 0
	File system inputs: 1472
	File system outputs: 96
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1
```

exit
```text
1
```

## Inspect1 — exit 1

stdout.log
```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect1.lean:2:7: error: cannot use `import all` without `module`
```

stderr.log
```text
```

time.log
```text
Command exited with non-zero status 1
	Command being timed: "timeout 600 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/out/Inspect1.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect1.lean"
	User time (seconds): 0.05
	System time (seconds): 0.02
	Percent of CPU this job got: 100%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.08
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 92464
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 2649
	Voluntary context switches: 6
	Involuntary context switches: 1
	Swaps: 0
	File system inputs: 0
	File system outputs: 8
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1
```

exit
```text
1
```

## Inspect12 — exit 1

stdout.log
```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect12.lean:78:15: error: unknown namespace `Command`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect12.lean:83:0: error: to use this command, include `import Lean.Elab.Command`
```

stderr.log
```text
```

time.log
```text
Command exited with non-zero status 1
	Command being timed: "timeout 600 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/out/Inspect12.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect12.lean"
	User time (seconds): 0.50
	System time (seconds): 0.33
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.84
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 540736
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 21675
	Voluntary context switches: 207
	Involuntary context switches: 17
	Swaps: 0
	File system inputs: 0
	File system outputs: 8
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1
```

exit
```text
1
```

## Inspect26 — exit 1

stdout.log
```text
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect26.lean:78:15: error: unknown namespace `Command`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect26.lean:83:0: error: to use this command, include `import Lean.Elab.Command`
```

stderr.log
```text
```

time.log
```text
Command exited with non-zero status 1
	Command being timed: "timeout 600 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/out/Inspect26.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect26.lean"
	User time (seconds): 0.33
	System time (seconds): 0.21
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.54
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 788328
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 20566
	Voluntary context switches: 206
	Involuntary context switches: 17
	Swaps: 0
	File system inputs: 0
	File system outputs: 8
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1
```

exit
```text
1
```

## Inspect46 — exit 1

stdout.log
```text
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontierBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.pool","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Bytes32"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier4_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier4) AspisR1.BindRecordedGates.withdrawal.next_frontier4Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1971564388 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.pairIndex","owner":"BindRecordedGates","type":"AspisR1.PublicIndexCodec.Index"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.recordedPrefix.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.recordedPrefix (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (List.cons.{0} 1 List.nil.{0}) AspisR1.BindRecordedGates.withdrawal.anchorBytes) AspisR1.BindRecordedGates.withdrawal.nullifierBytes) AspisR1.BindRecordedGates.withdrawal.assetBytes) (List.cons.{0} 0 List.nil.{0})) AspisR1.BindRecordedGates.withdrawal.changeBytes) (List.cons.{0} 1 List.nil.{0})) AspisR1.BindRecordedGates.withdrawal.amountBytes) AspisR1.BindRecordedGates.withdrawal.indexBytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontierBytes) AspisR1.BindRecordedGates.withdrawal.next_rootBytes) AspisR1.BindRecordedGates.withdrawal.next_frontierBytes) ↑AspisR1.BindRecordedGates.withdrawal.pool) ↑AspisR1.BindRecordedGates.withdrawal.deployment_domain)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier4) AspisR1.BindRecordedGates.transfer.snapshot_frontier4Bytes"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"def","name":"AspisRefine.Semantic.semBTagSide","owner":"AspisSemBCopyTagConstants","type":"Fin 272 → Bool"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Parser.parse_packed_shape_result._simp_4","owner":"AspisParserHeader","type":"∀ {α : Type u_1} {β : Type u_2} {f : α → β} {l : List.{u_1} α} {i : ℕ}, Eq.{u_2 + 1} (List.take.{u_2} i (List.map.{u_1, u_2} f l)) (List.map.{u_1, u_2} f (List.take.{u_1} i l))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier11) AspisR1.BindRecordedGates.transfer.snapshot_frontier11Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier11","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1488433836 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier5Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.destination._proof_1","owner":"BindRecordedGates","type":"Eq.{1} (List.length.{0} (List.cons.{0} 184 (List.cons.{0} 186 (List.cons.{0} 90 (List.cons.{0} 239 (List.cons.{0} 242 (List.cons.{0} 33 (List.cons.{0} 221 (List.cons.{0} 91 (List.cons.{0} 64 (List.cons.{0} 211 (List.cons.{0} 170 (List.cons.{0} 96 (List.cons.{0} 78 (List.cons.{0} 48 (List.cons.{0} 51 (List.cons.{0} 236 (List.cons.{0} 192 (List.cons.{0} 142 (List.cons.{0} 77 (List.cons.{0} 82 (List.cons.{0} 172 (List.cons.{0} 38 (List.cons.{0} 243 (List.cons.{0} 48 (List.cons.{0} 79 (List.cons.{0} 193 (List.cons.{0} 50 (List.cons.{0} 215 (List.cons.{0} 14 (List.cons.{0} 245 (List.cons.{0} 192 (List.cons.{0} 168 List.nil.{0}))))))))))))))))))))))))))))))))) 32"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.BindRecordedTeeth.0.AspisR1.SemanticPublicWire.expect.match_1.splitter","owner":"BindRecordedTeeth","type":"(motive : List.{0} AspisR1.SemanticPublicWire.Byte → Sort u_1) → (x : List.{0} AspisR1.SemanticPublicWire.Byte) → (Unit → motive List.nil.{0}) → ((x : AspisR1.SemanticPublicWire.Byte) → (xs : List.{0} AspisR1.SemanticPublicWire.Byte) → motive (List.cons.{0} x xs)) → motive x"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisRefine.Semantic.SemBTagRegistryAt","owner":"AspisSemBCopyTagPredicate","type":"Fin 272 → Prop"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.core.iter.traits.iterator.Iterator.any.default"],"kind":"theorem","name":"AspisRefine.Merkle.keyTreeCall_verifyMerged","owner":"AspisMerkleTreeRefine","type":"AspisContracts.CoreIteratorAny.chunksExactU8 → ∀ (H : AspisRefine.Oracle) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144), Eq.{1} p.wire (List.map.{0, 0} AspisRefine.byteOf ↑proof) → ∀ (tree : Aeneas.Std.Usize), LE.le.{0} (↑tree) 2 → (Eq.{1} (AspisRefine.Merkle.keyTreeCall H proof q (AspisRefine.bytesOf (AspisR1.OraclePortBatchDraft.committedRoot p ↑tree)) tree) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ↔ Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q ↑tree)).2 Bool.true)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1132946362 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1410054461 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier7_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier7) AspisR1.BindRecordedGates.withdrawal.next_frontier7Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 700790873 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 136887117 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 776350424 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier2_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier2) AspisR1.BindRecordedGates.withdrawal.next_frontier2Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Semantic.semBTagLink._proof_1","owner":"AspisSemBCopyTagConstants","type":"NeZero.{0} (HAdd.hAdd.{0, 0, 0} 135 1)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier5","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 368420457 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 958210541 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1321679285 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier11_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier11) AspisR1.BindRecordedGates.transfer.next_frontier11Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.expectedPublic.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.expectedPublic (AspisR1.SemanticPublicWire.toPublic AspisR1.BindRecordedGates.withdrawal.expectedWire)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 711700630 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier12Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.nullifier","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier1Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.withdrawal.bad_tag_rejected","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic AspisR1.BindRecordedTeeth.withdrawal.badTagBytes) Option.none.{0}"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier13_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier13) AspisR1.BindRecordedGates.withdrawal.next_frontier13Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier15_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier15) AspisR1.BindRecordedGates.transfer.next_frontier15Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier0","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedTeeth.transfer.destinationAddedBytes","owner":"BindRecordedTeeth","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontierBytes.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.next_frontierBytes (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.withdrawal.next_frontier0Bytes AspisR1.BindRecordedGates.withdrawal.next_frontier1Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier2Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier3Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier4Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier5Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier6Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier7Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier8Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier9Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier10Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier11Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier12Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier13Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier14Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier15Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier16Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier17Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier18Bytes) AspisR1.BindRecordedGates.withdrawal.next_frontier19Bytes)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier18","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.readIndex_append","owner":"BindRecordedTeeth","type":"∀ (i : AspisR1.PublicIndexCodec.Index) (tail : List.{0} AspisR1.SemanticPublicWire.Byte), Eq.{1} (AspisR1.PublicByteCursor.read 8 AspisR1.PublicIndexListCodec.decode (HAppend.hAppend.{0, 0, 0} (AspisR1.PublicIndexListCodec.encode i) tail)) (Option.some.{0} (Prod.mk.{0, 0} i tail))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 995080285 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1070989053 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1458413287 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 259096234 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 98906846 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisOneTx.mergedCapacity.eq_1","owner":"AspisMerkleSlotLayout","type":"∀ (kind : ℕ), Eq.{1} (AspisOneTx.mergedCapacity kind) (Option.getD.{0} (GetElem?.getElem?.{0, 0, 0} (List.cons.{0} 296 (List.cons.{0} 296 (List.cons.{0} 254 List.nil.{0}))) kind) 0)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1671492367 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.nullifier) AspisR1.BindRecordedGates.withdrawal.nullifierBytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1308966872 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1766003331 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.semBTagCoordinate._proof_3","owner":"AspisSemBCopyTagConstants","type":"∀ (i : Fin 272), ¬LT.lt.{0} (↑i) 136 → LT.lt.{0} (HSub.hSub.{0, 0, 0} (↑i) 136) (Nat.succ 135)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 529540893 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 160087699 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Parser.packed_proof_bytes","owner":"AspisParserHeader","type":"Eq.{1} AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES (Aeneas.Std.Result.ok.{0} 55815#usize)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier10Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.withdrawal.badTagBytes.eq_1","owner":"BindRecordedTeeth","type":"Eq.{1} AspisR1.BindRecordedTeeth.withdrawal.badTagBytes (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.withdrawal.recordedPrefix (List.cons.{0} 2 ↑AspisR1.BindRecordedGates.withdrawal.destination))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 751563811 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1155026731 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Parser.packed_slot_offset","owner":"AspisParserHeader","type":"Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset 3#usize) (Aeneas.Std.Result.ok.{0} 55431#usize)"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.BindRecordedTeeth.0.AspisR1.SemanticPublicWire.expect.match_1.eq_1","owner":"BindRecordedTeeth","type":"∀ (motive : List.{0} AspisR1.SemanticPublicWire.Byte → Sort u_1) (h_1 : Unit → motive List.nil.{0}) (h_2 : (x : AspisR1.SemanticPublicWire.Byte) → (xs : List.{0} AspisR1.SemanticPublicWire.Byte) → motive (List.cons.{0} x xs)),\n  Eq.{u_1}\n    (match List.nil.{0} with\n    | List.nil.{0} => h_1 ()\n    | List.cons.{0} x xs => h_2 x xs)\n    (h_1 ())"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.nullifier","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1519171443 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier13Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1150440729 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier19","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1547838249 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1740161118 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq","AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne"],"kind":"theorem","name":"AspisRefine.Parser.parse_packed_shape_reject_iff","owner":"AspisParserHeader","type":"AspisContracts.CoreArraySliceOps.sliceArrayNe → ∀ (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8), Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Parse)) ↔ Eq.{1} (AspisOneTx.acceptsSummed (AspisRefine.Parser.modelBytes proof)) Bool.false"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.recordedPublicBytes.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.recordedPublicBytes (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.withdrawal.recordedPrefix (List.cons.{0} 1 ↑AspisR1.BindRecordedGates.withdrawal.destination))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1965157891 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier12","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier13","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 152153378 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 591983876 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.deployment_domain","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Bytes32"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier15) AspisR1.BindRecordedGates.transfer.snapshot_frontier15Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier16","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisParserHeader.0.AspisRefine.Parser.slot_body_1","owner":"AspisParserHeader","type":"Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize 37831#usize 1#usize) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.cont.{0, 0} (Prod.mk.{0, 0} 47303#usize 2#usize)))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1582474903 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1653526884 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier12) AspisR1.BindRecordedGates.transfer.snapshot_frontier12Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1048067361 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.asset._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 76 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1621086152 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier13_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier13) AspisR1.BindRecordedGates.transfer.next_frontier13Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recordedPublicBytes.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.recordedPublicBytes (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.transfer.recordedPrefix (List.cons.{0} 0 List.nil.{0}))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.expectedWire","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Wire"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 782621547 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier15_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier15) AspisR1.BindRecordedGates.withdrawal.next_frontier15Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.destination","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Bytes32"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1819200879 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.readDigest_append","owner":"BindRecordedTeeth","type":"∀ (d : AspisR1.SemanticPublicWire.Digest) (tail : List.{0} AspisR1.SemanticPublicWire.Byte), Eq.{1} (AspisR1.PublicByteCursor.read 32 AspisR1.PublicFieldBlockCodec.decodeDigest (HAppend.hAppend.{0, 0, 0} (AspisR1.PublicFieldBlockCodec.encodeDigest d) tail)) (Option.some.{0} (Prod.mk.{0, 0} d tail))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 437725170 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.deployment_domain.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.deployment_domain (Subtype.mk.{1} (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 List.nil.{0})))))))))))))))))))))))))))))))) AspisR1.BindRecordedGates.transfer.deployment_domain._proof_1)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier18","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 821191340 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.transfer.bad_tag_rejected","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic AspisR1.BindRecordedTeeth.transfer.badTagBytes) Option.none.{0}"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.SemBTagRegistryAt._proof_6","owner":"AspisSemBCopyTagPredicate","type":"∀ (i : Fin 272), LT.lt.{0} (HAdd.hAdd.{0, 0, 0} (↑(AspisRefine.Semantic.semBTagCoordinate i)) 1) 31"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier10_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier10) AspisR1.BindRecordedGates.withdrawal.next_frontier10Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1087165412 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1255722274 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2039379732 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 494667091 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontierBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 727237968 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.binding","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.expectedPublic.pool ↑AspisR1.BindRecordedGates.transfer.pool ∧ Eq.{1} AspisR1.BindRecordedGates.transfer.expectedPublic.deploymentDomain ↑AspisR1.BindRecordedGates.transfer.deployment_domain ∧ Eq.{1} AspisR1.BindRecordedGates.transfer.expectedPublic.destination Option.none.{0}"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 466658548 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1235587171 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 561084591 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.common.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.common { anchor := AspisR1.BindRecordedGates.withdrawal.anchor, nullifier := AspisR1.BindRecordedGates.withdrawal.nullifier, assetId := AspisR1.BindRecordedGates.withdrawal.asset, change := AspisR1.BindRecordedGates.withdrawal.change, nextPairIndex := AspisR1.BindRecordedGates.withdrawal.pairIndex, snapshotFrontier := AspisR1.BindRecordedGates.withdrawal.snapshot_frontier, nextRoot := AspisR1.BindRecordedGates.withdrawal.next_root, nextFrontier := AspisR1.BindRecordedGates.withdrawal.next_frontier, pool := AspisR1.BindRecordedGates.withdrawal.pool, deploymentDomain := AspisR1.BindRecordedGates.withdrawal.deployment_domain, destination := Option.some.{0} AspisR1.BindRecordedGates.withdrawal.destination }"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 266860321 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 210022646 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier16_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier16) AspisR1.BindRecordedGates.withdrawal.next_frontier16Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 608008704 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 547369940 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1584234518 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.transfer.badTagBytes.eq_1","owner":"BindRecordedTeeth","type":"Eq.{1} AspisR1.BindRecordedTeeth.transfer.badTagBytes (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.transfer.recordedPrefix (List.cons.{0} 2 List.nil.{0}))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier19) AspisR1.BindRecordedGates.transfer.snapshot_frontier19Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.asset_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.ExactLeafFieldCodec.encodeM31 AspisR1.BindRecordedGates.withdrawal.asset) AspisR1.BindRecordedGates.withdrawal.assetBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier19","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier2_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier2) AspisR1.BindRecordedGates.transfer.next_frontier2Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Parser.packed_off_nodes","owner":"AspisParserHeader","type":"Eq.{1} AspisX1.aspis_r1_cost_probe.compact.OFF_NODES (Aeneas.Std.Result.ok.{0} 28359#usize)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.amount_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.ExactLeafFieldCodec.encodeM31 AspisR1.BindRecordedGates.withdrawal.amount) AspisR1.BindRecordedGates.withdrawal.amountBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 940847520 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1691233046 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisParserHeader.0.Aeneas.Std.loop.match_1.eq_1","owner":"AspisParserHeader","type":"∀ {α : Type u_1} {β : Type u_2} (motive : Aeneas.Std.ControlFlow.{u_1, u_2} α β → Sort u_3) (x : α) (h_1 : (x : α) → motive (Aeneas.Std.ControlFlow.cont.{u_1, u_2} x)) (h_2 : (x : β) → motive (Aeneas.Std.ControlFlow.done.{u_1, u_2} x)),\n  Eq.{u_3}\n    (match Aeneas.Std.ControlFlow.cont.{u_1, u_2} x with\n    | Aeneas.Std.ControlFlow.cont.{u_1, u_2} x => h_1 x\n    | Aeneas.Std.ControlFlow.done.{u_1, u_2} x => h_2 x)\n    (h_1 x)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 379236286 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.verifyMerged_short_slot","owner":"AspisMerkleTreeRefine","type":"∀ (H : AspisRefine.Oracle) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144), Eq.{1} p.wire (List.map.{0, 0} AspisRefine.byteOf ↑proof) → ∀ (tree : Aeneas.Std.Usize), LE.le.{0} (↑tree) 2 → ¬LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof) → Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q ↑tree)).2 Bool.false"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 837284625 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier14_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier14) AspisR1.BindRecordedGates.transfer.next_frontier14Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier8) AspisR1.BindRecordedGates.transfer.snapshot_frontier8Bytes"}
R6_DECL {"axioms":["propext","Quot.sound","AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq"],"kind":"def","name":"AspisContracts.CoreArraySliceOps.sliceArrayEq","owner":"contracts.CoreArraySliceOps_sliceArrayEq","type":"Prop"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_root) AspisR1.BindRecordedGates.transfer.next_rootBytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1299980412 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1744307697 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.SemBTagRegistryAt._proof_3","owner":"AspisSemBCopyTagPredicate","type":"∀ (i : Fin 272), LT.lt.{0} (↑(AspisRefine.Semantic.semBTagCoordinate i)) 30 → ¬LT.lt.{0} (HAdd.hAdd.{0, 0, 0} (↑(AspisRefine.Semantic.semBTagCoordinate i)) 1) 31 → False"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1687567202 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier14Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1633368760 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.assetBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.destination.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.destination (Subtype.mk.{1} (List.cons.{0} 184 (List.cons.{0} 186 (List.cons.{0} 90 (List.cons.{0} 239 (List.cons.{0} 242 (List.cons.{0} 33 (List.cons.{0} 221 (List.cons.{0} 91 (List.cons.{0} 64 (List.cons.{0} 211 (List.cons.{0} 170 (List.cons.{0} 96 (List.cons.{0} 78 (List.cons.{0} 48 (List.cons.{0} 51 (List.cons.{0} 236 (List.cons.{0} 192 (List.cons.{0} 142 (List.cons.{0} 77 (List.cons.{0} 82 (List.cons.{0} 172 (List.cons.{0} 38 (List.cons.{0} 243 (List.cons.{0} 48 (List.cons.{0} 79 (List.cons.{0} 193 (List.cons.{0} 50 (List.cons.{0} 215 (List.cons.{0} 14 (List.cons.{0} 245 (List.cons.{0} 192 (List.cons.{0} 168 List.nil.{0})))))))))))))))))))))))))))))))) AspisR1.BindRecordedGates.withdrawal.destination._proof_1)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 167263576 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.readBytes32_append","owner":"BindRecordedTeeth","type":"∀ (b : AspisR1.SemanticPublicWire.Bytes32) (tail : List.{0} AspisR1.SemanticPublicWire.Byte), Eq.{1} (AspisR1.PublicByteCursor.read 32 AspisR1.SemanticPublicWire.decodeBytes32 (HAppend.hAppend.{0, 0, 0} (AspisR1.SemanticPublicWire.encodeBytes32 b) tail)) (Option.some.{0} (Prod.mk.{0, 0} b tail))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.change) AspisR1.BindRecordedGates.withdrawal.changeBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.tailB_short_slot._proof_1","owner":"AspisMerkleLeafFinishRefine","type":"∀ (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (tree : Aeneas.Std.Usize), ¬LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof) → Eq.{1} (↑(AspisRefine.Merkle.layoutStart tree)) (AspisOneTx.mergedStart ↑tree) → Eq.{1} (↑(AspisRefine.Merkle.layoutStop tree)) (HAdd.hAdd.{0, 0, 0} (↑(AspisRefine.Merkle.layoutStart tree)) (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree))) → LT.lt.{0} 0 (AspisOneTx.mergedCapacity ↑tree) → Eq.{1} (Min.min.{0} (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree)) (HSub.hSub.{0, 0, 0} (List.length.{0} ↑proof) (AspisOneTx.mergedStart ↑tree))) (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree)) → False"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1057897050 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier14) AspisR1.BindRecordedGates.transfer.snapshot_frontier14Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 46960256 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.transfer.destinationAddedBytes.eq_1","owner":"BindRecordedTeeth","type":"Eq.{1} AspisR1.BindRecordedTeeth.transfer.destinationAddedBytes (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.transfer.recordedPrefix (List.cons.{0} 1 ↑AspisR1.BindRecordedGates.withdrawal.destination))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.deployment_domain._proof_1","owner":"BindRecordedGates","type":"Eq.{1} (List.length.{0} (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 List.nil.{0}))))))))))))))))))))))))))))))))) 32"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.withdrawal.appended_rejected","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.withdrawal.recordedPublicBytes (List.cons.{0} 0 List.nil.{0}))) Option.none.{0}"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1057485144 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedTeeth.beforeDestinationWire.match_1","owner":"BindRecordedTeeth","type":"(motive : AspisR1.SemanticPublicWire.Wire → Sort u_1) → (w : AspisR1.SemanticPublicWire.Wire) → ((c : AspisR1.SemanticPublicWire.Common) → (r : AspisR1.SemanticPublicWire.Digest) → motive (AspisR1.SemanticPublicWire.Wire.transfer c r)) → ((c : AspisR1.SemanticPublicWire.Common) → (a : AspisR1.SemanticPublicWire.M31) → motive (AspisR1.SemanticPublicWire.Wire.withdrawal c a)) → motive w"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.nullifierBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1690439940 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier9","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier0Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier4_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier4) AspisR1.BindRecordedGates.transfer.next_frontier4Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq","AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne"],"kind":"theorem","name":"AspisRefine.Parser.parse_packed_shape_result","owner":"AspisParserHeader","type":"AspisContracts.CoreArraySliceOps.sliceArrayNe → ∀ (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8), Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof) (ite.{1} (Eq.{1} (AspisOneTx.acceptsSummed (AspisRefine.Parser.modelBytes proof)) Bool.true) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Parse)))"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.amountBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 418360491 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.expectedWire.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.expectedWire (AspisR1.SemanticPublicWire.Wire.withdrawal AspisR1.BindRecordedGates.withdrawal.common AspisR1.BindRecordedGates.withdrawal.amount)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier17Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 891454939 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1847940822 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisMerkleTreeRefine.0.AspisRefine.Merkle.merged_tree_first_short.match_1.splitter","owner":"AspisMerkleTreeRefine","type":"(motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) → (x : Option.{0} AspisR1.OraclePortFrozenOrder.Live) → (Unit → motive Option.none.{0}) → ((val : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} val)) → motive x"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1832113772 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.withdrawal.destination_removed_rejected","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic AspisR1.BindRecordedTeeth.withdrawal.destinationRemovedBytes) Option.none.{0}"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier19_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier19) AspisR1.BindRecordedGates.transfer.next_frontier19Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1704494753 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1796237567 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier2","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1397515673 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.deployment_domain","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Bytes32"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.nullifierBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_rootBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisX1.aspis_r1_cost_probe.transport.Variant.tag.eq_2","owner":"AspisParserHeader","type":"Eq.{1} AspisX1.aspis_r1_cost_probe.transport.Variant.S2.tag (Aeneas.Std.Result.ok.{0} 2#u8)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.SemBTagRegistryAt._proof_1","owner":"AspisSemBCopyTagPredicate","type":"∀ (i : Fin 272), LT.lt.{0} (↑i) 272 → LT.lt.{0} ↑i ↑272#usize"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier4","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1340577406 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleTreeRefine.0.AspisRefine.Merkle.merged_tree_first_short.match_1.eq_2","owner":"AspisMerkleTreeRefine","type":"∀ (motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) (val : AspisR1.OraclePortFrozenOrder.Live) (h_1 : Unit → motive Option.none.{0}) (h_2 : (val : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} val)),\n  Eq.{u_1}\n    (match Option.some.{0} val with\n    | Option.none.{0} => h_1 ()\n    | Option.some.{0} val => h_2 val)\n    (h_2 val)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 718980906 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 188964046 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontierBytes.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.snapshot_frontierBytes (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0Bytes AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18Bytes) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier19Bytes)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1121460311 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 579270722 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier17Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1280042061 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier8Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier12_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier12) AspisR1.BindRecordedGates.withdrawal.next_frontier12Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1692844260 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier6_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier6) AspisR1.BindRecordedGates.transfer.next_frontier6Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1560389044 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.core.iter.traits.iterator.Iterator.any.default"],"kind":"theorem","name":"AspisRefine.Merkle.keyTreeCall_whole_domain","owner":"AspisMerkleTreeRefine","type":"AspisContracts.CoreIteratorAny.chunksExactU8 →\n  ∀ (H : AspisRefine.Oracle) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144),\n    Eq.{1} p.wire (List.map.{0, 0} AspisRefine.byteOf ↑proof) →\n      ∀ (tree : Aeneas.Std.Usize),\n        LE.le.{0} (↑tree) 2 →\n          ite.{1} (LE.le.{0} 28359 (List.length.{0} ↑proof))\n            (ite.{1} (LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof)) (Eq.{1} (AspisRefine.Merkle.keyTreeCall H proof q (AspisRefine.bytesOf (AspisR1.OraclePortBatchDraft.committedRoot p ↑tree)) tree) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ↔ Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q ↑tree)).2 Bool.true)\n              (Eq.{1} (AspisRefine.Merkle.keyTreeCall H proof q (AspisRefine.bytesOf (AspisR1.OraclePortBatchDraft.committedRoot p ↑tree)) tree)\n                (match (AspisV8R19.MemoizedProgramLaw.eval H (AspisR1.OraclePortFrozenOrder.hashLeaves p q (↑tree) (AspisOneTx.sortedAll q ↑tree) List.nil.{0})).2 with\n                | Option.none.{0} => Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Merkle)\n                | Option.some.{0} val => Aeneas.Std.Result.fail.{0} Aeneas.Std.Error.panic)))\n            (∃ before bad tail,\n              Eq.{1} (AspisOneTx.sortedAll q ↑tree) (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} bad tail)) ∧\n                (∀ (pos : ℕ), Membership.mem.{0, 0} before pos → LE.le.{0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 10055 (HMul.hMul.{0, 0, 0} pos 832)) 832) (List.length.{0} ↑proof)) ∧\n                  ¬LE.le.{0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 10055 (HMul.hMul.{0, 0, 0} bad 832)) 832) (List.length.{0} ↑proof) ∧\n                    Eq.{1} (AspisRefine.Merkle.keyTreeCall H proof q (AspisRefine.bytesOf (AspisR1.OraclePortBatchDraft.committedRoot p ↑tree)) tree)\n                      (match (AspisV8R19.MemoizedProgramLaw.eval H (AspisRefine.Merkle.hashLeavesForward p q (↑tree) before List.nil.{0})).2 with\n                      | Option.none.{0} => Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Merkle)\n                      | Option.some.{0} val => Aeneas.Std.Result.fail.{0} Aeneas.Std.Error.panic))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 260546972 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.recordedPrefix","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.anchor_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.anchor) AspisR1.BindRecordedGates.withdrawal.anchorBytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier8Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1719505494 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 429051704 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.pool","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Bytes32"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 311423155 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 794377078 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier6) AspisR1.BindRecordedGates.transfer.snapshot_frontier6Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1314240615 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier17","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 251977765 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.source_slot_layout","owner":"AspisMerkleSlotLayout","type":"∀ (tree : Aeneas.Std.Usize), LE.le.{0} (↑tree) 2 → Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset tree) (Aeneas.Std.Result.ok.{0} (AspisRefine.Merkle.layoutStart tree)) ∧ Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset (tree.wrapping_add 1#usize)) (Aeneas.Std.Result.ok.{0} (AspisRefine.Merkle.layoutStop tree)) ∧ Eq.{1} (↑(AspisRefine.Merkle.layoutStart tree)) (AspisOneTx.mergedStart ↑tree) ∧ Eq.{1} (↑(AspisRefine.Merkle.layoutStop tree)) (HAdd.hAdd.{0, 0, 0} (↑(AspisRefine.Merkle.layoutStart tree)) (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree)))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1959318097 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.anchorBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 210122220 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1875589516 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.expectedPublic","owner":"BindRecordedGates","type":"R0P.Public AspisR1.SemanticPublicWire.M31"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1880070612 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisParserHeader.0.AspisRefine.Parser.slot_body_2","owner":"AspisParserHeader","type":"Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize 47303#usize 2#usize) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.cont.{0, 0} (Prod.mk.{0, 0} 55431#usize 3#usize)))"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.Aeneas.Std.loop.match_1.eq_1","owner":"AspisMerkleSlotOffsets","type":"∀ {α : Type u_1} {β : Type u_2} (motive : Aeneas.Std.ControlFlow.{u_1, u_2} α β → Sort u_3) (x : α) (h_1 : (x : α) → motive (Aeneas.Std.ControlFlow.cont.{u_1, u_2} x)) (h_2 : (x : β) → motive (Aeneas.Std.ControlFlow.done.{u_1, u_2} x)),\n  Eq.{u_3}\n    (match Aeneas.Std.ControlFlow.cont.{u_1, u_2} x with\n    | Aeneas.Std.ControlFlow.cont.{u_1, u_2} x => h_1 x\n    | Aeneas.Std.ControlFlow.done.{u_1, u_2} x => h_2 x)\n    (h_1 x)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 203201418 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1300835126 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.pairIndex","owner":"BindRecordedGates","type":"AspisR1.PublicIndexCodec.Index"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 300047812 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 19381882 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_rootBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1883549729 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1544844156 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 660349624 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1944458906 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 409542413 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1415820263 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier5","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1419670570 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier13) AspisR1.BindRecordedGates.transfer.snapshot_frontier13Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier7_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier7) AspisR1.BindRecordedGates.transfer.next_frontier7Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisParserHeader.0.AspisRefine.Parser.slot_body_0","owner":"AspisParserHeader","type":"Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize 28359#usize 0#usize) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.cont.{0, 0} (Prod.mk.{0, 0} 37831#usize 1#usize)))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.amount._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 249 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisRefine.Semantic.semBTagPosition","owner":"AspisSemBCopyTagConstants","type":"Fin 136 → Bool → Fin 272"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1127905361 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.index_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicIndexListCodec.encode AspisR1.BindRecordedGates.withdrawal.pairIndex) AspisR1.BindRecordedGates.withdrawal.indexBytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1124985673 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.readFrontier_append","owner":"BindRecordedTeeth","type":"∀ (f : AspisR1.SemanticPublicWire.Frontier) (tail : List.{0} AspisR1.SemanticPublicWire.Byte), Eq.{1} (AspisR1.PublicByteCursor.read 640 AspisR1.PublicFieldBlockCodec.decodeFrontier (HAppend.hAppend.{0, 0, 0} (AspisR1.PublicFieldBlockCodec.encodeFrontier f) tail)) (Option.some.{0} (Prod.mk.{0, 0} f tail))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 998194488 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier3Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1012157958 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier2Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier4Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier6Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 407274797 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier8","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.binding","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.expectedPublic.pool ↑AspisR1.BindRecordedGates.withdrawal.pool ∧ Eq.{1} AspisR1.BindRecordedGates.withdrawal.expectedPublic.deploymentDomain ↑AspisR1.BindRecordedGates.withdrawal.deployment_domain ∧ Eq.{1} AspisR1.BindRecordedGates.withdrawal.expectedPublic.destination (Option.some.{0} ↑AspisR1.BindRecordedGates.withdrawal.destination)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier6_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier6) AspisR1.BindRecordedGates.withdrawal.next_frontier6Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1340093884 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1848474046 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 141619946 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1442759751 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1966281458 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeFrontier AspisR1.BindRecordedGates.withdrawal.snapshot_frontier) AspisR1.BindRecordedGates.withdrawal.snapshot_frontierBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1366968219 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.nullifier) AspisR1.BindRecordedGates.transfer.nullifierBytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedTeeth.withdrawal.destinationRemovedBytes","owner":"BindRecordedTeeth","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier3","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier11_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier11) AspisR1.BindRecordedGates.withdrawal.next_frontier11Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.change","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier10Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier3","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.expectedPublic","owner":"BindRecordedGates","type":"R0P.Public AspisR1.SemanticPublicWire.M31"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1954463911 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.recipient","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.beforeDestinationWire.eq_1","owner":"BindRecordedTeeth","type":"∀ (c : AspisR1.SemanticPublicWire.Common) (r : AspisR1.SemanticPublicWire.Digest), Eq.{1} (AspisR1.BindRecordedTeeth.beforeDestinationWire (AspisR1.SemanticPublicWire.Wire.transfer c r)) (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (List.cons.{0} 0 List.nil.{0}) (AspisR1.SemanticPublicWire.header c)) (List.cons.{0} 1 List.nil.{0})) (AspisR1.PublicFieldBlockCodec.encodeDigest r)) (AspisR1.PublicFieldBlockCodec.encodeDigest c.change)) (List.cons.{0} 0 List.nil.{0})) (AspisR1.BindRecordedTeeth.beforeDestination c))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.amount","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.M31"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeFrontier AspisR1.BindRecordedGates.transfer.snapshot_frontier) AspisR1.BindRecordedGates.transfer.snapshot_frontierBytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 123724891 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2031728152 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisParserHeader.0.AspisRefine.Parser.slot_body_3","owner":"AspisParserHeader","type":"Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body 3#usize 55431#usize 3#usize) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.done.{0, 0} 55431#usize))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1097072341 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 662862399 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 289234969 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.tailB_short_slot","owner":"AspisMerkleLeafFinishRefine","type":"∀ (H : AspisRefine.Oracle) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (p : AspisR1.OraclePortCompactDraft.Parsed), Eq.{1} p.wire (List.map.{0, 0} AspisRefine.byteOf ↑proof) → ∀ (tree : Aeneas.Std.Usize) (live : AspisR1.OraclePortFrozenOrder.Live), LE.le.{0} (↑tree) 2 → ¬LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof) → Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.tailB 22 (AspisOneTx.mergedCapacity ↑tree) (AspisOneTx.mergedStart ↑tree) p (↑tree) live)).2 Bool.false"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1204987729 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier16Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier18Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.common","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Common"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier0Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1863820228 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier1Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Merkle.layoutStart._proof_1","owner":"AspisMerkleSlotLayout","type":"LE.le.{0} 28359 (Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier9Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier2Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.SemBTagRegistryAt._proof_2","owner":"AspisSemBCopyTagPredicate","type":"∀ (i : Fin 272), LT.lt.{0} (↑(AspisRefine.Semantic.semBTagCoordinate i)) 30 → ¬LT.lt.{0} (↑(AspisRefine.Semantic.semBTagCoordinate i)) 31 → False"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier16Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedTeeth.transfer.badTagBytes","owner":"BindRecordedTeeth","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier4Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.transfer.prefix_recorded","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.BindRecordedTeeth.beforeDestinationWire AspisR1.BindRecordedGates.transfer.expectedWire) AspisR1.BindRecordedGates.transfer.recordedPrefix"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier14","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier15","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2069732267 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1948984971 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Frontier"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier12Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.expectedWire.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.expectedWire (AspisR1.SemanticPublicWire.Wire.transfer AspisR1.BindRecordedGates.transfer.common AspisR1.BindRecordedGates.transfer.recipient)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.encoded_recorded","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.SemanticPublicWire.encode AspisR1.BindRecordedGates.transfer.expectedWire) AspisR1.BindRecordedGates.transfer.recordedPublicBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier9) AspisR1.BindRecordedGates.transfer.snapshot_frontier9Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier17Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1331550069 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedTeeth.beforeDestinationWire","owner":"BindRecordedTeeth","type":"AspisR1.SemanticPublicWire.Wire → List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier9","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1565239148 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1234090298 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisRefine.Merkle.layoutStop","owner":"AspisMerkleSlotLayout","type":"Aeneas.Std.Usize → Aeneas.Std.Usize"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier17) AspisR1.BindRecordedGates.transfer.snapshot_frontier17Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.recordedPublicBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier17","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1680224982 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier8_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier8) AspisR1.BindRecordedGates.withdrawal.next_frontier8Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.anchor","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier8_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier8) AspisR1.BindRecordedGates.transfer.next_frontier8Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Merkle.layoutStop._proof_1","owner":"AspisMerkleSlotLayout","type":"LE.le.{0} 55431 (Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 673192755 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.beforeDestination.eq_1","owner":"BindRecordedTeeth","type":"∀ (c : AspisR1.SemanticPublicWire.Common), Eq.{1} (AspisR1.BindRecordedTeeth.beforeDestination c) (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (AspisR1.PublicIndexListCodec.encode c.nextPairIndex) (AspisR1.PublicFieldBlockCodec.encodeFrontier c.snapshotFrontier)) (AspisR1.PublicFieldBlockCodec.encodeDigest c.nextRoot)) (AspisR1.PublicFieldBlockCodec.encodeFrontier c.nextFrontier)) (AspisR1.SemanticPublicWire.encodeBytes32 c.pool)) (AspisR1.SemanticPublicWire.encodeBytes32 c.deploymentDomain))"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier13Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisMerkleTreeRefine.0.AspisOneTx.slotB.match_1.splitter","owner":"AspisMerkleTreeRefine","type":"(motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) → (out : Option.{0} AspisR1.OraclePortFrozenOrder.Live) → (Unit → motive Option.none.{0}) → ((live : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} live)) → motive out"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.pairIndex._proof_1","owner":"BindRecordedGates","type":"NeZero.{0} (HPow.hPow.{0, 0, 0} 2 64)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier3","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier3) AspisR1.BindRecordedGates.transfer.snapshot_frontier3Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.anchor) AspisR1.BindRecordedGates.transfer.anchorBytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 450526802 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1585955759 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier15","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Parser.modelByte.eq_1","owner":"AspisParserHeader","type":"∀ (b : Aeneas.Std.U8), Eq.{1} (AspisRefine.Parser.modelByte b) ⟨↑b, ⋯⟩"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.accepted","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic AspisR1.BindRecordedGates.transfer.recordedPublicBytes) (Option.some.{0} AspisR1.BindRecordedGates.transfer.expectedPublic)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier11Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2063463196 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1896695131 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.anchorBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontierBytes.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.next_frontierBytes (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.transfer.next_frontier0Bytes AspisR1.BindRecordedGates.transfer.next_frontier1Bytes) AspisR1.BindRecordedGates.transfer.next_frontier2Bytes) AspisR1.BindRecordedGates.transfer.next_frontier3Bytes) AspisR1.BindRecordedGates.transfer.next_frontier4Bytes) AspisR1.BindRecordedGates.transfer.next_frontier5Bytes) AspisR1.BindRecordedGates.transfer.next_frontier6Bytes) AspisR1.BindRecordedGates.transfer.next_frontier7Bytes) AspisR1.BindRecordedGates.transfer.next_frontier8Bytes) AspisR1.BindRecordedGates.transfer.next_frontier9Bytes) AspisR1.BindRecordedGates.transfer.next_frontier10Bytes) AspisR1.BindRecordedGates.transfer.next_frontier11Bytes) AspisR1.BindRecordedGates.transfer.next_frontier12Bytes) AspisR1.BindRecordedGates.transfer.next_frontier13Bytes) AspisR1.BindRecordedGates.transfer.next_frontier14Bytes) AspisR1.BindRecordedGates.transfer.next_frontier15Bytes) AspisR1.BindRecordedGates.transfer.next_frontier16Bytes) AspisR1.BindRecordedGates.transfer.next_frontier17Bytes) AspisR1.BindRecordedGates.transfer.next_frontier18Bytes) AspisR1.BindRecordedGates.transfer.next_frontier19Bytes)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2129200333 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"Aeneas.Std.core.slice.index.Slice.index.eq_1","owner":"AspisParserHeader","type":"∀ {T : Type u_1} {I : Type u_2} {Output : Type u_3} (inst : Aeneas.Std.core.slice.index.SliceIndex.{u_2, u_1, u_3} I (Aeneas.Std.Slice.{u_1} T) Output) (slice : Aeneas.Std.Slice.{u_1} T) (i : I), Eq.{u_3 + 1} (Aeneas.Std.core.slice.index.Slice.index.{u_1, u_2, u_3} inst slice i) (Aeneas.Std.core.slice.index.SliceIndex.index.{u_2, u_1, u_3} inst i slice)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 115075899 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier7","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.change) AspisR1.BindRecordedGates.transfer.changeBytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 885349000 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleTreeRefine.0.AspisRefine.Merkle.keyTreeCall_missing_slot.match_1.eq_1","owner":"AspisMerkleTreeRefine","type":"∀ (motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) (h_1 : Unit → motive Option.none.{0}) (h_2 : (val : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} val)),\n  Eq.{u_1}\n    (match Option.none.{0} with\n    | Option.none.{0} => h_1 ()\n    | Option.some.{0} val => h_2 val)\n    (h_1 ())"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.source_slot_offsets","owner":"AspisMerkleSlotOffsets","type":"Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset 0#usize) (Aeneas.Std.Result.ok.{0} 28359#usize) ∧ Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset 1#usize) (Aeneas.Std.Result.ok.{0} 37831#usize) ∧ Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset 2#usize) (Aeneas.Std.Result.ok.{0} 47303#usize) ∧ Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset 3#usize) (Aeneas.Std.Result.ok.{0} 55431#usize)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 474343396 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 984304316 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.asset","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.M31"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.expectedPublic.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.expectedPublic (AspisR1.SemanticPublicWire.toPublic AspisR1.BindRecordedGates.transfer.expectedWire)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.common","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Common"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 977162834 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1834405703 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier14","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier3_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier3) AspisR1.BindRecordedGates.withdrawal.next_frontier3Bytes"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleTreeRefine.0.AspisRefine.Merkle.keyTreeCall_missing_slot.match_1.eq_2","owner":"AspisMerkleTreeRefine","type":"∀ (motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) (val : AspisR1.OraclePortFrozenOrder.Live) (h_1 : Unit → motive Option.none.{0}) (h_2 : (val : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} val)),\n  Eq.{u_1}\n    (match Option.some.{0} val with\n    | Option.none.{0} => h_1 ()\n    | Option.some.{0} val => h_2 val)\n    (h_2 val)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1467689207 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Merkle.layoutStart._proof_2","owner":"AspisMerkleSlotLayout","type":"LE.le.{0} 37831 (Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier16","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1071849264 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 536161156 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_root) AspisR1.BindRecordedGates.withdrawal.next_rootBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier11","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.pool._proof_1","owner":"BindRecordedGates","type":"Eq.{1} (List.length.{0} (List.cons.{0} 111 (List.cons.{0} 103 (List.cons.{0} 154 (List.cons.{0} 43 (List.cons.{0} 213 (List.cons.{0} 207 (List.cons.{0} 171 (List.cons.{0} 0 (List.cons.{0} 120 (List.cons.{0} 58 (List.cons.{0} 108 (List.cons.{0} 164 (List.cons.{0} 148 (List.cons.{0} 172 (List.cons.{0} 232 (List.cons.{0} 101 (List.cons.{0} 140 (List.cons.{0} 5 (List.cons.{0} 73 (List.cons.{0} 122 (List.cons.{0} 157 (List.cons.{0} 74 (List.cons.{0} 140 (List.cons.{0} 204 (List.cons.{0} 177 (List.cons.{0} 130 (List.cons.{0} 24 (List.cons.{0} 145 (List.cons.{0} 137 (List.cons.{0} 12 (List.cons.{0} 52 (List.cons.{0} 83 List.nil.{0}))))))))))))))))))))))))))))))))) 32"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.pool.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.pool (Subtype.mk.{1} (List.cons.{0} 111 (List.cons.{0} 103 (List.cons.{0} 154 (List.cons.{0} 43 (List.cons.{0} 213 (List.cons.{0} 207 (List.cons.{0} 171 (List.cons.{0} 0 (List.cons.{0} 120 (List.cons.{0} 58 (List.cons.{0} 108 (List.cons.{0} 164 (List.cons.{0} 148 (List.cons.{0} 172 (List.cons.{0} 232 (List.cons.{0} 101 (List.cons.{0} 140 (List.cons.{0} 5 (List.cons.{0} 73 (List.cons.{0} 122 (List.cons.{0} 157 (List.cons.{0} 74 (List.cons.{0} 140 (List.cons.{0} 204 (List.cons.{0} 177 (List.cons.{0} 130 (List.cons.{0} 24 (List.cons.{0} 145 (List.cons.{0} 137 (List.cons.{0} 12 (List.cons.{0} 52 (List.cons.{0} 83 List.nil.{0})))))))))))))))))))))))))))))))) AspisR1.BindRecordedGates.transfer.pool._proof_1)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.changeBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 939091033 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.beforeDestinationWire.eq_2","owner":"BindRecordedTeeth","type":"∀ (c : AspisR1.SemanticPublicWire.Common) (a : AspisR1.SemanticPublicWire.M31), Eq.{1} (AspisR1.BindRecordedTeeth.beforeDestinationWire (AspisR1.SemanticPublicWire.Wire.withdrawal c a)) (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (List.cons.{0} 1 List.nil.{0}) (AspisR1.SemanticPublicWire.header c)) (List.cons.{0} 0 List.nil.{0})) (AspisR1.PublicFieldBlockCodec.encodeDigest c.change)) (List.cons.{0} 1 List.nil.{0})) (AspisR1.ExactLeafFieldCodec.encodeM31 a)) (AspisR1.BindRecordedTeeth.beforeDestination c))"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier1","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1191607211 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleTreeRefine.0.AspisOneTx.slotB.match_1.eq_2","owner":"AspisMerkleTreeRefine","type":"∀ (motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) (live : AspisR1.OraclePortFrozenOrder.Live) (h_1 : Unit → motive Option.none.{0}) (h_2 : (live : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} live)),\n  Eq.{u_1}\n    (match Option.some.{0} live with\n    | Option.none.{0} => h_1 ()\n    | Option.some.{0} live => h_2 live)\n    (h_2 live)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier11Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1855504615 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Frontier"}
R6_DECL {"axioms":[],"kind":"def","name":"AspisRefine.Merkle.keyTreeCall_missing_slot.match_1","owner":"AspisMerkleTreeRefine","type":"(motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) → (x : Option.{0} AspisR1.OraclePortFrozenOrder.Live) → (Unit → motive Option.none.{0}) → ((val : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} val)) → motive x"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1798985422 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_root","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.AspisRefine.Merkle.slot_body_1","owner":"AspisMerkleSlotOffsets","type":"∀ (slot : Aeneas.Std.Usize), LT.lt.{0} 1#usize slot → Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body slot 37831#usize 1#usize) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.cont.{0, 0} (Prod.mk.{0, 0} 47303#usize 2#usize)))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.tree_cases","owner":"AspisMerkleSlotLayout","type":"∀ (tree : Aeneas.Std.Usize), LE.le.{0} (↑tree) 2 → Eq.{1} tree 0#usize ∨ Eq.{1} tree 1#usize ∨ Eq.{1} tree 2#usize"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.indexBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 3479578 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchorBytes._proof_1","owner":"BindRecordedGates","type":"NeZero.{0} (HAdd.hAdd.{0, 0, 0} 255 1)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier10","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier7Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier6Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier13","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier13","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 987656903 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1617603772 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.AspisRefine.Merkle.slot_body_done._simp_1","owner":"AspisMerkleSlotOffsets","type":"∀ {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty), Eq.{1} (LT.lt.{0} x y) (LT.lt.{0} ↑x ↑y)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1272281348 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1183354667 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier15Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 38070811 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1542969868 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier17_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier17) AspisR1.BindRecordedGates.withdrawal.next_frontier17Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 454024325 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier14_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier14) AspisR1.BindRecordedGates.withdrawal.next_frontier14Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.trailing_wire","owner":"BindRecordedTeeth","type":"∀ (w : AspisR1.SemanticPublicWire.Wire), Eq.{1} (AspisR1.SemanticPublicWire.parsePublic (HAppend.hAppend.{0, 0, 0} (AspisR1.SemanticPublicWire.encode w) (List.cons.{0} 0 List.nil.{0}))) Option.none.{0}"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontierBytes.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.snapshot_frontierBytes (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.transfer.snapshot_frontier0Bytes AspisR1.BindRecordedGates.transfer.snapshot_frontier1Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier2Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier3Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier4Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier5Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier6Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier7Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier8Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier9Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier10Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier11Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier12Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier13Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier14Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier15Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier16Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier17Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier18Bytes) AspisR1.BindRecordedGates.transfer.snapshot_frontier19Bytes)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2026788775 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.SemBTagRegistryAt._proof_4","owner":"AspisSemBCopyTagPredicate","type":"∀ (i : Fin 272), LT.lt.{0} ↑i ↑272#usize"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.index_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicIndexListCodec.encode AspisR1.BindRecordedGates.transfer.pairIndex) AspisR1.BindRecordedGates.transfer.indexBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier7","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisMerkleTreeRefine.0.AspisRefine.Merkle.keyTreeCall_missing_slot.match_1.splitter","owner":"AspisMerkleTreeRefine","type":"(motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) → (x : Option.{0} AspisR1.OraclePortFrozenOrder.Live) → (Unit → motive Option.none.{0}) → ((val : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} val)) → motive x"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontierBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.asset_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.ExactLeafFieldCodec.encodeM31 AspisR1.BindRecordedGates.transfer.asset) AspisR1.BindRecordedGates.transfer.assetBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier10_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier10) AspisR1.BindRecordedGates.transfer.next_frontier10Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 782233259 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 887470404 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 864453459 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier5Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 472096211 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1453532834 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.layoutStart.eq_1","owner":"AspisMerkleSlotLayout","type":"∀ (tree : Aeneas.Std.Usize), Eq.{1} (AspisRefine.Merkle.layoutStart tree) (ite.{1} (Eq.{1} (↑tree) 0) 28359#usize (ite.{1} (Eq.{1} (↑tree) 1) 37831#usize 47303#usize))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1862343135 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier16_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier16) AspisR1.BindRecordedGates.transfer.next_frontier16Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1119858537 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Parser.parse_packed_shape_result._simp_8","owner":"AspisParserHeader","type":"∀ {n : ℕ} {a b : Fin n}, Eq.{1} (Eq.{1} a b) (Eq.{1} ↑a ↑b)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.recordedPublicBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1272373355 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier10) AspisR1.BindRecordedGates.transfer.snapshot_frontier10Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 871749116 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 891350893 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recordedPrefix.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.recordedPrefix (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (HAppend.hAppend.{0, 0, 0} (List.cons.{0} 0 List.nil.{0}) AspisR1.BindRecordedGates.transfer.anchorBytes) AspisR1.BindRecordedGates.transfer.nullifierBytes) AspisR1.BindRecordedGates.transfer.assetBytes) (List.cons.{0} 1 List.nil.{0})) AspisR1.BindRecordedGates.transfer.recipientBytes) AspisR1.BindRecordedGates.transfer.changeBytes) (List.cons.{0} 0 List.nil.{0})) AspisR1.BindRecordedGates.transfer.indexBytes) AspisR1.BindRecordedGates.transfer.snapshot_frontierBytes) AspisR1.BindRecordedGates.transfer.next_rootBytes) AspisR1.BindRecordedGates.transfer.next_frontierBytes) ↑AspisR1.BindRecordedGates.transfer.pool) ↑AspisR1.BindRecordedGates.transfer.deployment_domain)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.core.iter.traits.iterator.Iterator.any.default"],"kind":"theorem","name":"AspisRefine.Merkle.leafFinish_slot","owner":"AspisMerkleLeafFinishRefine","type":"∀ (H : AspisRefine.Oracle) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (root : AspisRefine.DigestBytes) (tree : Aeneas.Std.Usize) (idx : AspisRefine.Merkle.Indices) (val : AspisRefine.Merkle.Digests) (n : Aeneas.Std.Usize), LE.le.{0} (↑tree) 2 → Eq.{1} (AspisRefine.Merkle.leafFinish H proof root tree idx val n) (ite.{1} (LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof)) (AspisRefine.Merkle.countedVerdictCall H root idx val n (AspisRefine.Merkle.rangeSlice proof ↑(AspisRefine.Merkle.layoutStart tree) ↑(AspisRefine.Merkle.layoutStop tree))) (Aeneas.Std.Result.fail.{0} Aeneas.Std.Error.panic))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 671215599 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 926653736 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1673216291 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier0","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.SemBTagRegistryAt._proof_5","owner":"AspisSemBCopyTagPredicate","type":"∀ (i : Fin 272), LT.lt.{0} (↑(AspisRefine.Semantic.semBTagCoordinate i)) 31"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier6","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier18_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier18) AspisR1.BindRecordedGates.transfer.next_frontier18Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1854222875 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.beforeDestinationWire._proof_1","owner":"BindRecordedTeeth","type":"NeZero.{0} (HAdd.hAdd.{0, 0, 0} 255 1)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.leafFinish_domain._proof_2","owner":"AspisMerkleLeafFinishRefine","type":"∀ (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (tree n : Aeneas.Std.Usize), ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (↑(AspisRefine.Merkle.layoutStart tree)) (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree))) ↑(AspisRefine.Merkle.layoutStart tree)) (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree)) → False"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 350208876 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1924608550 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier18) AspisR1.BindRecordedGates.transfer.snapshot_frontier18Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 128294436 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier2) AspisR1.BindRecordedGates.transfer.snapshot_frontier2Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier8Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_root","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"def","name":"AspisRefine.Semantic.semBTagLink","owner":"AspisSemBCopyTagConstants","type":"Fin 272 → Fin 136"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.asset","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.M31"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier3_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier3) AspisR1.BindRecordedGates.transfer.next_frontier3Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2048066787 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2105703726 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.anchor","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Frontier"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Parser.parse_packed_shape_result._proof_1","owner":"AspisParserHeader","type":"∀ (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8), Eq.{1} (List.length.{0} ↑proof) 55815 → ¬LT.lt.{0} 8 (List.length.{0} ↑proof) → False"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2118470692 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier10Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"def","name":"AspisRefine.Semantic.semBTagCoordinate","owner":"AspisSemBCopyTagConstants","type":"Fin 272 → Fin 30"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1489339095 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 690985541 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 111402621 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 524379092 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1774537486 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier14","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1492314977 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 712995353 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 785477786 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisRefine.Semantic.semBTagOffset","owner":"AspisSemBCopyTagConstants","type":"Fin 31 → ℕ"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.AspisRefine.Merkle.slot_body_0","owner":"AspisMerkleSlotOffsets","type":"∀ (slot : Aeneas.Std.Usize), LT.lt.{0} 0#usize slot → Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body slot 28359#usize 0#usize) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.cont.{0, 0} (Prod.mk.{0, 0} 37831#usize 1#usize)))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1214723476 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_root._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1179208441 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier14Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.recipientBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier5Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier4Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1038346535 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier8","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 903679200 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisX1.aspis_r1_cost_probe.transport.Variant.tag.eq_1","owner":"AspisParserHeader","type":"Eq.{1} AspisX1.aspis_r1_cost_probe.transport.Variant.S1.tag (Aeneas.Std.Result.ok.{0} 1#u8)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier2","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1182639486 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.indexBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 101815281 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier1) AspisR1.BindRecordedGates.withdrawal.next_frontier1Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier17_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier17) AspisR1.BindRecordedGates.transfer.next_frontier17Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier9_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier9) AspisR1.BindRecordedGates.transfer.next_frontier9Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.accepted","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic AspisR1.BindRecordedGates.withdrawal.recordedPublicBytes) (Option.some.{0} AspisR1.BindRecordedGates.withdrawal.expectedPublic)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 394329218 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.assetBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.layoutStop.eq_1","owner":"AspisMerkleSlotLayout","type":"∀ (tree : Aeneas.Std.Usize), Eq.{1} (AspisRefine.Merkle.layoutStop tree) (ite.{1} (Eq.{1} (↑tree) 0) 37831#usize (ite.{1} (Eq.{1} (↑tree) 1) 47303#usize 55431#usize))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.common.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.transfer.common { anchor := AspisR1.BindRecordedGates.transfer.anchor, nullifier := AspisR1.BindRecordedGates.transfer.nullifier, assetId := AspisR1.BindRecordedGates.transfer.asset, change := AspisR1.BindRecordedGates.transfer.change, nextPairIndex := AspisR1.BindRecordedGates.transfer.pairIndex, snapshotFrontier := AspisR1.BindRecordedGates.transfer.snapshot_frontier, nextRoot := AspisR1.BindRecordedGates.transfer.next_root, nextFrontier := AspisR1.BindRecordedGates.transfer.next_frontier, pool := AspisR1.BindRecordedGates.transfer.pool, deploymentDomain := AspisR1.BindRecordedGates.transfer.deployment_domain, destination := Option.none.{0} }"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1821723371 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 24955604 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.canonical","owner":"BindRecordedGates","type":"AspisR1.PublicOptionShape.canonical AspisR1.BindRecordedGates.withdrawal.expectedPublic"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontierBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 906453205 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 659145896 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq","AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne"],"kind":"theorem","name":"AspisRefine.Parser.parse_packed_shape_iff","owner":"AspisParserHeader","type":"AspisContracts.CoreArraySliceOps.sliceArrayNe → ∀ (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8), Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape proof) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ↔ Eq.{1} (AspisOneTx.acceptsSummed (AspisRefine.Parser.modelBytes proof)) Bool.true"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.Aeneas.Std.loop.match_1.eq_2","owner":"AspisMerkleSlotOffsets","type":"∀ {α : Type u_1} {β : Type u_2} (motive : Aeneas.Std.ControlFlow.{u_1, u_2} α β → Sort u_3) (x : β) (h_1 : (x : α) → motive (Aeneas.Std.ControlFlow.cont.{u_1, u_2} x)) (h_2 : (x : β) → motive (Aeneas.Std.ControlFlow.done.{u_1, u_2} x)),\n  Eq.{u_3}\n    (match Aeneas.Std.ControlFlow.done.{u_1, u_2} x with\n    | Aeneas.Std.ControlFlow.cont.{u_1, u_2} x => h_1 x\n    | Aeneas.Std.ControlFlow.done.{u_1, u_2} x => h_2 x)\n    (h_2 x)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier1) AspisR1.BindRecordedGates.transfer.snapshot_frontier1Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1127845263 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1933666767 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2128512932 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier16","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier5_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier5) AspisR1.BindRecordedGates.transfer.next_frontier5Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier7Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 752346269 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1706590588 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 37437381 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.AspisRefine.Merkle.slot_body_done._proof_1","owner":"AspisMerkleSlotOffsets","type":"∀ (slot : Aeneas.Std.Usize), LT.lt.{0} ↑slot ↑slot → False"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier11Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Semantic.semBTagPosition._proof_1","owner":"AspisSemBCopyTagConstants","type":"NeZero.{0} (HAdd.hAdd.{0, 0, 0} 271 1)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Semantic.semBTagCoordinate._proof_2","owner":"AspisSemBCopyTagConstants","type":"NeZero.{0} (HAdd.hAdd.{0, 0, 0} 29 1)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1624306934 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2071909236 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 266092545 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.core.iter.traits.iterator.Iterator.any.default"],"kind":"theorem","name":"AspisRefine.Merkle.leafFinish_domain","owner":"AspisMerkleLeafFinishRefine","type":"AspisContracts.CoreIteratorAny.chunksExactU8 → ∀ (H : AspisRefine.Oracle) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (p : AspisR1.OraclePortCompactDraft.Parsed), Eq.{1} p.wire (List.map.{0, 0} AspisRefine.byteOf ↑proof) → ∀ (tree : Aeneas.Std.Usize) (idx : AspisRefine.Merkle.Indices) (val : AspisRefine.Merkle.Digests) (n : Aeneas.Std.Usize), LE.le.{0} (↑tree) 2 → LE.le.{0} (↑n) 22 → ite.{1} (LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof)) (Eq.{1} (AspisRefine.Merkle.leafFinish H proof (AspisRefine.bytesOf (AspisR1.OraclePortBatchDraft.committedRoot p ↑tree)) tree idx val n) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ↔ Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.tailB 22 (AspisOneTx.mergedCapacity ↑tree) (AspisOneTx.mergedStart ↑tree) p (↑tree) (AspisRefine.Merkle.livePrefix idx val ↑n))).2 Bool.true) (Eq.{1} (AspisRefine.Merkle.leafFinish H proof (AspisRefine.bytesOf (AspisR1.OraclePortBatchDraft.committedRoot p ↑tree)) tree idx val n) (Aeneas.Std.Result.fail.{0} Aeneas.Std.Error.panic) ∧ Eq.{1} (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.tailB 22 (AspisOneTx.mergedCapacity ↑tree) (AspisOneTx.mergedStart ↑tree) p (↑tree) (AspisRefine.Merkle.livePrefix idx val ↑n))).2 Bool.false)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.withdrawal.destinationRemovedBytes.eq_1","owner":"BindRecordedTeeth","type":"Eq.{1} AspisR1.BindRecordedTeeth.withdrawal.destinationRemovedBytes (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.withdrawal.recordedPrefix (List.cons.{0} 0 List.nil.{0}))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier12_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier12) AspisR1.BindRecordedGates.transfer.next_frontier12Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 673771448 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.decodeAfter_bad_tag","owner":"BindRecordedTeeth","type":"∀ (c : AspisR1.SemanticPublicWire.Common) (rest : List.{0} AspisR1.SemanticPublicWire.Byte), Eq.{1} (AspisR1.SemanticPublicWire.decodeAfter c.anchor c.nullifier c.assetId c.change (HAppend.hAppend.{0, 0, 0} (AspisR1.BindRecordedTeeth.beforeDestination c) (List.cons.{0} 2 rest))) Option.none.{0}"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2083375352 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.AspisRefine.Merkle.slot_body_done","owner":"AspisMerkleSlotOffsets","type":"∀ (slot cursor : Aeneas.Std.Usize), Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body slot cursor slot) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.done.{0, 0} cursor))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2053396183 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 27092218 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2047452741 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 84021755 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1206573291 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.anchor._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 669006784 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.pool.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.pool (Subtype.mk.{1} (List.cons.{0} 111 (List.cons.{0} 103 (List.cons.{0} 154 (List.cons.{0} 43 (List.cons.{0} 213 (List.cons.{0} 207 (List.cons.{0} 171 (List.cons.{0} 0 (List.cons.{0} 120 (List.cons.{0} 58 (List.cons.{0} 108 (List.cons.{0} 164 (List.cons.{0} 148 (List.cons.{0} 172 (List.cons.{0} 232 (List.cons.{0} 101 (List.cons.{0} 140 (List.cons.{0} 5 (List.cons.{0} 73 (List.cons.{0} 122 (List.cons.{0} 157 (List.cons.{0} 74 (List.cons.{0} 140 (List.cons.{0} 204 (List.cons.{0} 177 (List.cons.{0} 130 (List.cons.{0} 24 (List.cons.{0} 145 (List.cons.{0} 137 (List.cons.{0} 12 (List.cons.{0} 52 (List.cons.{0} 83 List.nil.{0})))))))))))))))))))))))))))))))) AspisR1.BindRecordedGates.transfer.pool._proof_1)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier19_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier19) AspisR1.BindRecordedGates.withdrawal.next_frontier19Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.bad_tag_full","owner":"BindRecordedTeeth","type":"∀ (w : AspisR1.SemanticPublicWire.Wire) (rest : List.{0} AspisR1.SemanticPublicWire.Byte), Eq.{1} (AspisR1.SemanticPublicWire.parsePublic (HAppend.hAppend.{0, 0, 0} (AspisR1.BindRecordedTeeth.beforeDestinationWire w) (List.cons.{0} 2 rest))) Option.none.{0}"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier7) AspisR1.BindRecordedGates.transfer.snapshot_frontier7Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier6","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_root._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 340202112 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"_private.AspisMerkleSlotOffsets.0.AspisRefine.Merkle.slot_body_2","owner":"AspisMerkleSlotOffsets","type":"∀ (slot : Aeneas.Std.Usize), LT.lt.{0} 2#usize slot → Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset_loop.body slot 47303#usize 2#usize) (Aeneas.Std.Result.ok.{0} (Aeneas.Std.ControlFlow.cont.{0, 0} (Prod.mk.{0, 0} 55431#usize 3#usize)))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1685367983 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier1) AspisR1.BindRecordedGates.transfer.next_frontier1Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier3Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisMerkleSlotOffsets.0.Aeneas.Std.loop.match_1.splitter","owner":"AspisMerkleSlotOffsets","type":"{α : Type u_1} → {β : Type u_2} → (motive : Aeneas.Std.ControlFlow.{u_1, u_2} α β → Sort u_3) → (r : Aeneas.Std.ControlFlow.{u_1, u_2} α β) → ((x : α) → motive (Aeneas.Std.ControlFlow.cont.{u_1, u_2} x)) → ((x : β) → motive (Aeneas.Std.ControlFlow.done.{u_1, u_2} x)) → motive r"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier1._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 877010631 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.deployment_domain.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.deployment_domain (Subtype.mk.{1} (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 (List.cons.{0} 5 List.nil.{0})))))))))))))))))))))))))))))))) AspisR1.BindRecordedGates.transfer.deployment_domain._proof_1)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier2._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1398246145 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 745931586 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisX1.aspis_r1_cost_probe.transport.Variant.tag.eq_3","owner":"AspisParserHeader","type":"Eq.{1} AspisX1.aspis_r1_cost_probe.transport.Variant.D.tag (Aeneas.Std.Result.ok.{0} 3#u8)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 3801438 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"def","name":"AspisRefine.Semantic.semBTagHigh","owner":"AspisSemBCopyTagConstants","type":"Fin 272 → Fin 64"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1948669367 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.encoded_recorded","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.SemanticPublicWire.encode AspisR1.BindRecordedGates.withdrawal.expectedWire) AspisR1.BindRecordedGates.withdrawal.recordedPublicBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.recipient) AspisR1.BindRecordedGates.transfer.recipientBytes"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Semantic.semBTagCoordinate._proof_1","owner":"AspisSemBCopyTagConstants","type":"∀ (i : Fin 272), ¬LT.lt.{0} (↑i) 136 → ¬LT.lt.{0} (HSub.hSub.{0, 0, 0} (↑i) 136) (Nat.succ 135) → False"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.change","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1540325865 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1800828892 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleTreeRefine.0.AspisRefine.Merkle.merged_tree_first_short.match_1.eq_1","owner":"AspisMerkleTreeRefine","type":"∀ (motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) (h_1 : Unit → motive Option.none.{0}) (h_2 : (val : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} val)),\n  Eq.{u_1}\n    (match Option.none.{0} with\n    | Option.none.{0} => h_1 ()\n    | Option.some.{0} val => h_2 val)\n    (h_1 ())"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 323154747 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.transfer.destination_added_rejected","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic AspisR1.BindRecordedTeeth.transfer.destinationAddedBytes) Option.none.{0}"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier0_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier0) AspisR1.BindRecordedGates.withdrawal.next_frontier0Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Merkle.layoutStart._proof_3","owner":"AspisMerkleSlotLayout","type":"LE.le.{0} 47303 (Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.recordedPrefix","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier12","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier19Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Parser.parse_packed_shape_result._simp_3","owner":"AspisParserHeader","type":"∀ {α : Type u_1} {β : Type u_2} {f : α → β} {l : List.{u_1} α} {i : ℕ}, Eq.{u_2 + 1} (List.drop.{u_2} i (List.map.{u_1, u_2} f l)) (List.map.{u_1, u_2} f (List.drop.{u_1} i l))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier19._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 665567442 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.next_frontier0) AspisR1.BindRecordedGates.transfer.next_frontier0Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1375125356 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier7._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 270061814 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1412785553 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier10","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisRefine.Semantic.semBTagHigh._proof_1","owner":"AspisSemBCopyTagConstants","type":"NeZero.{0} (HAdd.hAdd.{0, 0, 0} 63 1)"}
R6_DECL {"axioms":["propext","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.tree_cases._proof_1","owner":"AspisMerkleSlotLayout","type":"∀ (tree : Aeneas.Std.Usize), LE.le.{0} (↑tree) 2 → ¬(Eq.{1} (↑tree) 0 ∨ Eq.{1} (↑tree) 1 ∨ Eq.{1} (↑tree) 2) → False"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier12._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1323179655 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.recipient._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 600637156 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.BindRecordedTeeth.0.AspisR1.SemanticPublicWire.expect.match_1.eq_2","owner":"BindRecordedTeeth","type":"∀ (motive : List.{0} AspisR1.SemanticPublicWire.Byte → Sort u_1) (x : AspisR1.SemanticPublicWire.Byte) (xs : List.{0} AspisR1.SemanticPublicWire.Byte) (h_1 : Unit → motive List.nil.{0}) (h_2 : (x : AspisR1.SemanticPublicWire.Byte) → (xs : List.{0} AspisR1.SemanticPublicWire.Byte) → motive (List.cons.{0} x xs)),\n  Eq.{u_1}\n    (match List.cons.{0} x xs with\n    | List.nil.{0} => h_1 ()\n    | List.cons.{0} x xs => h_2 x xs)\n    (h_2 x xs)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeFrontier AspisR1.BindRecordedGates.withdrawal.next_frontier) AspisR1.BindRecordedGates.withdrawal.next_frontierBytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1578947754 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier17._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 74436573 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.keyTreeCall_verifyMerged._proof_1","owner":"AspisMerkleTreeRefine","type":"∀ (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (tree : Aeneas.Std.Usize), LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof) → LE.le.{0} 28359 ↑(AspisRefine.Merkle.layoutStop tree) → ¬LE.le.{0} 28359 (List.length.{0} ↑proof) → False"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 992485426 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1438900895 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 622864738 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier5_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier5) AspisR1.BindRecordedGates.withdrawal.next_frontier5Bytes"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisParserHeader.0.Aeneas.Std.loop.match_1.eq_2","owner":"AspisParserHeader","type":"∀ {α : Type u_1} {β : Type u_2} (motive : Aeneas.Std.ControlFlow.{u_1, u_2} α β → Sort u_3) (x : β) (h_1 : (x : α) → motive (Aeneas.Std.ControlFlow.cont.{u_1, u_2} x)) (h_2 : (x : β) → motive (Aeneas.Std.ControlFlow.done.{u_1, u_2} x)),\n  Eq.{u_3}\n    (match Aeneas.Std.ControlFlow.done.{u_1, u_2} x with\n    | Aeneas.Std.ControlFlow.cont.{u_1, u_2} x => h_1 x\n    | Aeneas.Std.ControlFlow.done.{u_1, u_2} x => h_2 x)\n    (h_2 x)"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier15Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1264441637 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.canonical","owner":"BindRecordedGates","type":"AspisR1.PublicOptionShape.canonical AspisR1.BindRecordedGates.transfer.expectedPublic"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier10._proof_6","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1504737041 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1687885812 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 388579817 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.nullifier._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 419515201 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier0_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier0) AspisR1.BindRecordedGates.transfer.snapshot_frontier0Bytes"}
R6_DECL {"axioms":[],"kind":"def","name":"_private.AspisParserHeader.0.Aeneas.Std.loop.match_1.splitter","owner":"AspisParserHeader","type":"{α : Type u_1} → {β : Type u_2} → (motive : Aeneas.Std.ControlFlow.{u_1, u_2} α β → Sort u_3) → (r : Aeneas.Std.ControlFlow.{u_1, u_2} α β) → ((x : α) → motive (Aeneas.Std.ControlFlow.cont.{u_1, u_2} x)) → ((x : β) → motive (Aeneas.Std.ControlFlow.done.{u_1, u_2} x)) → motive r"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier14._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1239966480 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 287880813 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier2","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier18Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier13._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2113798036 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier6Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisOneTx.summedMagic.eq_1","owner":"AspisParserHeader","type":"Eq.{1} AspisOneTx.summedMagic (List.cons.{0} 65 (List.cons.{0} 83 (List.cons.{0} 80 (List.cons.{0} 73 (List.cons.{0} 83 (List.cons.{0} 0 (List.cons.{0} 0 (List.cons.{0} 2 List.nil.{0}))))))))"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier0._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 986827500 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier7","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.leafFinish_slot._proof_1","owner":"AspisMerkleLeafFinishRefine","type":"∀ (tree : Aeneas.Std.Usize), Eq.{1} (↑(AspisRefine.Merkle.layoutStart tree)) (AspisOneTx.mergedStart ↑tree) → Eq.{1} (↑(AspisRefine.Merkle.layoutStop tree)) (HAdd.hAdd.{0, 0, 0} (↑(AspisRefine.Merkle.layoutStart tree)) (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree))) → ¬LE.le.{0} ↑(AspisRefine.Merkle.layoutStart tree) ↑(AspisRefine.Merkle.layoutStop tree) → False"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedTeeth.beforeDestination","owner":"BindRecordedTeeth","type":"AspisR1.SemanticPublicWire.Common → List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier18","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5._proof_7","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1306717762 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier3._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 2024887572 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier4._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 274330357 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier19Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.transfer.appended_rejected","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.SemanticPublicWire.parsePublic (HAppend.hAppend.{0, 0, 0} AspisR1.BindRecordedGates.transfer.recordedPublicBytes (List.cons.{0} 0 List.nil.{0}))) Option.none.{0}"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.withdrawal.prefix_recorded","owner":"BindRecordedTeeth","type":"Eq.{1} (AspisR1.BindRecordedTeeth.beforeDestinationWire AspisR1.BindRecordedGates.withdrawal.expectedWire) AspisR1.BindRecordedGates.withdrawal.recordedPrefix"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisRefine.Merkle.layoutStart","owner":"AspisMerkleSlotLayout","type":"Aeneas.Std.Usize → Aeneas.Std.Usize"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.amount.eq_1","owner":"BindRecordedGates","type":"Eq.{1} AspisR1.BindRecordedGates.withdrawal.amount 250"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier18_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier18) AspisR1.BindRecordedGates.withdrawal.next_frontier18Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound","AspisX1.core.iter.traits.iterator.Iterator.any.default"],"kind":"theorem","name":"AspisRefine.Merkle.keyTreeCall_missing_slot","owner":"AspisMerkleTreeRefine","type":"∀ (H : AspisRefine.Oracle) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144),\n  Eq.{1} p.wire (List.map.{0, 0} AspisRefine.byteOf ↑proof) →\n    ∀ (root : AspisRefine.DigestBytes) (tree : Aeneas.Std.Usize),\n      LE.le.{0} (↑tree) 2 →\n        LE.le.{0} 28359 (List.length.{0} ↑proof) →\n          ¬LE.le.{0} (↑(AspisRefine.Merkle.layoutStop tree)) (List.length.{0} ↑proof) →\n            Eq.{1} (AspisRefine.Merkle.keyTreeCall H proof q root tree)\n              (match (AspisV8R19.MemoizedProgramLaw.eval H (AspisR1.OraclePortFrozenOrder.hashLeaves p q (↑tree) (AspisOneTx.sortedAll q ↑tree) List.nil.{0})).2 with\n              | Option.none.{0} => Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.aspis_r1_cost_probe.verifier.Error.Merkle)\n              | Option.some.{0} val => Aeneas.Std.Result.fail.{0} Aeneas.Std.Error.panic)"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 364700024 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier6._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 244193610 1).AtLeastTwo"}
R6_DECL {"axioms":[],"kind":"theorem","name":"_private.AspisMerkleTreeRefine.0.AspisOneTx.slotB.match_1.eq_1","owner":"AspisMerkleTreeRefine","type":"∀ (motive : Option.{0} AspisR1.OraclePortFrozenOrder.Live → Sort u_1) (h_1 : Unit → motive Option.none.{0}) (h_2 : (live : AspisR1.OraclePortFrozenOrder.Live) → motive (Option.some.{0} live)),\n  Eq.{u_1}\n    (match Option.none.{0} with\n    | Option.none.{0} => h_1 ()\n    | Option.some.{0} live => h_2 live)\n    (h_1 ())"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.next_frontier_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeFrontier AspisR1.BindRecordedGates.transfer.next_frontier) AspisR1.BindRecordedGates.transfer.next_frontierBytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.expectedWire","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Wire"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier15._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1190686265 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 478071870 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier9_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.next_frontier9) AspisR1.BindRecordedGates.withdrawal.next_frontier9Bytes"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier1._proof_2","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1448060901 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 718553646 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier16_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier16) AspisR1.BindRecordedGates.transfer.snapshot_frontier16Bytes"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedTeeth.withdrawal.badTagBytes","owner":"BindRecordedTeeth","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier18._proof_4","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1449613581 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier1Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier9._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1972918327 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier9Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedTeeth.readField_append","owner":"BindRecordedTeeth","type":"∀ (x : AspisR1.SemanticPublicWire.M31) (tail : List.{0} AspisR1.SemanticPublicWire.Byte), Eq.{1} (AspisR1.PublicByteCursor.read 4 AspisR1.ExactLeafFieldCodec.decodeM31 (HAppend.hAppend.{0, 0, 0} (AspisR1.ExactLeafFieldCodec.encodeM31 x) tail)) (Option.some.{0} (Prod.mk.{0, 0} x tail))"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Frontier"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.change._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1301575505 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.next_frontier9Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.changeBytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.nullifier._proof_3","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 1182831487 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier0","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier8._proof_8","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 553704717 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier4","owner":"BindRecordedGates","type":"AspisR1.SemanticPublicWire.Digest"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.change._proof_5","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 231264527 1).AtLeastTwo"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12) AspisR1.BindRecordedGates.withdrawal.snapshot_frontier12Bytes"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisRefine.Merkle.leafFinish_domain._proof_1","owner":"AspisMerkleLeafFinishRefine","type":"∀ (tree n : Aeneas.Std.Usize), Eq.{1} (↑(AspisRefine.Merkle.layoutStart tree)) (AspisOneTx.mergedStart ↑tree) → Eq.{1} (↑(AspisRefine.Merkle.layoutStop tree)) (HAdd.hAdd.{0, 0, 0} (↑(AspisRefine.Merkle.layoutStart tree)) (HMul.hMul.{0, 0, 0} 32 (AspisOneTx.mergedCapacity ↑tree))) → ¬LE.le.{0} ↑(AspisRefine.Merkle.layoutStart tree) ↑(AspisRefine.Merkle.layoutStop tree) → False"}
R6_DECL {"axioms":["propext"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier11._proof_1","owner":"BindRecordedGates","type":"(HAdd.hAdd.{0, 0, 0} 986339639 1).AtLeastTwo"}
R6_DECL {"axioms":["propext"],"kind":"def","name":"AspisR1.BindRecordedGates.transfer.next_frontier15Bytes","owner":"BindRecordedGates","type":"List.{0} AspisR1.SemanticPublicWire.Byte"}
R6_DECL {"axioms":["propext","Classical.choice","Quot.sound"],"kind":"theorem","name":"AspisR1.BindRecordedGates.transfer.snapshot_frontier5_bytes","owner":"BindRecordedGates","type":"Eq.{1} (AspisR1.PublicFieldBlockCodec.encodeDigest AspisR1.BindRecordedGates.transfer.snapshot_frontier5) AspisR1.BindRecordedGates.transfer.snapshot_frontier5Bytes"}
'AspisContracts.CoreArraySliceOps.sliceArrayEq' depends on axioms: [propext,
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2}]
'AspisRefine.Merkle.keyTreeCall_missing_slot' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3}]
'AspisRefine.Merkle.keyTreeCall_verifyMerged' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3}]
'AspisRefine.Merkle.keyTreeCall_whole_domain' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3}]
'AspisRefine.Merkle.leafFinish_domain' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3}]
'AspisRefine.Merkle.leafFinish_slot' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3}]
'AspisRefine.Merkle.source_slot_layout' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Merkle.source_slot_offsets' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Merkle.tailB_short_slot' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Merkle.tree_cases' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Merkle.verifyMerged_short_slot' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Parser.packed_off_nodes' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Parser.packed_proof_bytes' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Parser.packed_slot_offset' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisRefine.Parser.parse_packed_shape_iff' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
'AspisRefine.Parser.parse_packed_shape_reject_iff' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
'AspisRefine.Parser.parse_packed_shape_result' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2}]
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:131:14: error(lean.unknownIdentifier): Unknown constant `_private.AspisParserHeader`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:131:40: error: unexpected token '.'; expected command
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:132:14: error(lean.unknownIdentifier): Unknown constant `_private.AspisParserHeader`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:132:40: error: unexpected token '.'; expected command
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:133:14: error(lean.unknownIdentifier): Unknown constant `_private.AspisParserHeader`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:133:40: error: unexpected token '.'; expected command
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:134:14: error(lean.unknownIdentifier): Unknown constant `_private.AspisParserHeader`
/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean:134:40: error: unexpected token '.'; expected command
```

stderr.log
```text
```

time.log
```text
Command exited with non-zero status 1
	Command being timed: "timeout 600 /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -R /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src -o /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/out/Inspect46.olean /home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/audits/src/Inspect46.lean"
	User time (seconds): 10.32
	System time (seconds): 2.09
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:12.45
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 4477708
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1
	Minor (reclaiming a frame) page faults: 128233
	Voluntary context switches: 391
	Involuntary context switches: 228
	Swaps: 0
	File system inputs: 56
	File system outputs: 408
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1
```

exit
```text
1
```
