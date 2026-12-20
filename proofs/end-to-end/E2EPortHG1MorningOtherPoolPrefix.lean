import E2EPortHG1MorningCheckpointPlan

/-! Source and counted entrypoint agreement for the initialization and
terminal discriminator branches, including stopped syscall prefixes. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.OtherPoolPrefix

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.OracleRow AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open AspisRefine.Pool.InvocationEnv7 AspisE2E.PortH.Night.Cost
open AspisE2E.PortH.G1.SourcePoolSteps

private theorem zero_lift_bind {α β : Type} (r : Result α) (next : α → CR β)
    (source : α → Result β) (same : ∀ a, r = .ok a → next a 0 = outc (source a) 0) :
    ((monadLift r : CR α) >>= next) 0 = outc (Aeneas.Std.bind r source) 0 := by
  rcases result_trichotomy r with ⟨a, read⟩ | ⟨err, rfl⟩ | rfl
  · rw [read, lift_ok_bind, bind_ok]
    exact same a read
  · rw [lift_fail_bind, bind_fail, outc_fail]
  · rw [lift_div_bind, bind_div, outc_div]

private theorem magic_cmp (magic : Slice U8) (a b : U8)
    (bytes : magic.val = [65#u8, 83#u8, a, b]) (x y : U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8, 83#u8, x, y]).to_slice = .ok (decide (a = x ∧ b = y)) := by
  rw [AspisRefine.PoolHash3.byte_slice_eq3]
  simp only [Slice.eq_iff, bytes, Array.val_to_slice, Array.make_val,
    List.cons.injEq, true_and, and_true]

private theorem process_dispatch_zero (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (gates : DispatchReached env data)
    (measured : dispatchCountedAt sp env program accounts data 0 =
      outc (dispatchAt7V sp.host env program accounts data) 0) :
    processCountedAt sp env program accounts data 0 =
      outc (processAt7V sp.host env program accounts data) 0 := by
  obtain ⟨source, counted⟩ := finishBranchReport_exact sp env program accounts data
    0 0 (dispatchAt7V sp.host env program accounts data) gates rfl measured
  rw [source]
  exact counted

/-- AS8I has zero completed permutation charge in the current source model,
including an outer stop while reading rent or running initialization. -/
theorem initialize_prefix_zero (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data magic : Slice U8) (gates : DispatchReached env data)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (bytes : magic.val = [65#u8, 83#u8, 56#u8, 73#u8]) :
    processCountedAt sp env program accounts data 0 =
      outc (processAt7V sp.host env program accounts data) 0 := by
  have selected := magic_cmp magic 56#u8 73#u8 bytes 56#u8 73#u8
  change _ = Result.ok true at selected
  apply process_dispatch_zero sp env program accounts data gates
  unfold dispatchCountedAt dispatchAt7V
  simp only [read, lift_ok_bind, bind_ok, AspisRefine.PoolHash2.full_slice2, selected, ite_true]
  apply zero_lift_bind
  intro rental _
  cases rental with
  | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, lift_ok_bind, bind_ok]
      rfl
  | Ok rent =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, lift_ok_bind, bind_ok]
      obtain ⟨charge, max, sim⟩ :=
        AspisE2E.PoolCostF.sim_pair_forest_process_pair_forest_initialize_with_runtime_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program accounts data rent () 0
      have zero : charge = 0 := by omega
      subst charge
      rw [bind_apply, sim]
      rcases result_trichotomy
          (pair_forest.process_pair_forest_initialize_with_runtime_v1
            processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
            program accounts data rent ()) with ⟨value, h⟩ | ⟨err, h⟩ | h
      · rw [h, outc_ok, bind_ok, k_ok, bind_ok]
        rfl
      · rw [h, outc_fail, bind_ok, k_error, bind_fail, outc_fail]
      · rw [h, outc_div, bind_div, bind_div, outc_div]

/-- The ASQ8 dispatcher lifts terminal processing through two dynamic
syscalls. This calculation is for the Pool mirror's own counter. -/
theorem terminal_prefix_zero (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data magic : Slice U8) (gates : DispatchReached env data)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (bytes : magic.val = [65#u8, 83#u8, 81#u8, 56#u8]) :
    processCountedAt sp env program accounts data 0 =
      outc (processAt7V sp.host env program accounts data) 0 := by
  have init := magic_cmp magic 81#u8 56#u8 bytes 56#u8 73#u8
  have checkpoint := magic_cmp magic 81#u8 56#u8 bytes 56#u8 67#u8
  have deposit := magic_cmp magic 81#u8 56#u8 bytes 56#u8 68#u8
  have terminal := magic_cmp magic 81#u8 56#u8 bytes 81#u8 56#u8
  change _ = Result.ok false at init checkpoint deposit
  change _ = Result.ok true at terminal
  apply process_dispatch_zero sp env program accounts data gates
  unfold dispatchCountedAt dispatchAt7V
  simp only [read, lift_ok_bind, bind_ok, AspisRefine.PoolHash2.full_slice2,
    init, checkpoint, deposit, terminal, Bool.false_eq_true, ite_false, ite_true]
  apply zero_lift_bind
  intro clockResult _
  cases clockResult with
  | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, lift_ok_bind, bind_ok]
      rfl
  | Ok clock =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, lift_ok_bind, bind_ok]
      apply zero_lift_bind
      intro rentResult _
      cases rentResult with
      | Err err =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, lift_ok_bind, bind_ok]
          rfl
      | Ok rent =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, lift_ok_bind, bind_ok]
          apply zero_lift_bind
          intro ret _
          cases ret
          rfl

open AspisE2E.PortH.G1.CheckpointPlan
open AspisE2E.PortH.G1.CheckpointPrefix (CheckpointOutcome)

private abbrev poolRuntime :=
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private def checkpointReply (outcome : Result (CheckpointOutcome Unit)) : Result DispatchAnswer :=
  Aeneas.Std.bind outcome fun answer => .ok (.Ok answer.1)

/-- Transport the fully retained AS8C planner report through the actual
discriminator, dynamic rent result, and outer entrypoint. -/
theorem checkpoint_complete_attempt (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data magic : Slice U8) (rent : solana_rent.Rent) (start : Nat)
    (gates : DispatchReached env data)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (bytes : magic.val = [65#u8, 83#u8, 56#u8, 67#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (report : Result (CheckpointOutcome Unit) × Nat)
    (recorded : reportCheckpointComplete poolRuntime program accounts data rent () start = some report) :
    let finished := finishBranchReport (checkpointReply report.1) report.2
    processAt7V sp.host env program accounts data = finished.outcome ∧
      processCountedAt sp env program accounts data start = outc finished.outcome finished.charge ∧
      finished.charge ≤ start + 7 := by
  have init := magic_cmp magic 56#u8 67#u8 bytes 56#u8 73#u8
  have checkpoint := magic_cmp magic 56#u8 67#u8 bytes 56#u8 67#u8
  change _ = Result.ok false at init
  change _ = Result.ok true at checkpoint
  obtain ⟨sourceRun, countedRun, limit⟩ :=
    reportCheckpointComplete_exact poolRuntime program accounts data rent () start report recorded
  have source : dispatchAt7V sp.host env program accounts data = checkpointReply report.1 := by
    unfold dispatchAt7V
    simp only [read, bind_ok, AspisRefine.PoolHash2.full_slice2, init, checkpoint,
      Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch, sourceRun]
    rfl
  have counted : dispatchCountedAt sp env program accounts data start =
      outc (checkpointReply report.1) report.2 := by
    unfold dispatchCountedAt
    simp only [read, lift_ok_bind, AspisRefine.PoolHash2.full_slice2, init, checkpoint,
      Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [bind_apply, countedRun]
    unfold checkpointReply
    rcases result_trichotomy report.1 with ⟨value, outcome⟩ | ⟨error, outcome⟩ | outcome
    · rw [outcome, outc_ok, bind_ok, k_ok, bind_ok]
      rfl
    · rw [outcome, outc_fail, bind_ok, k_error, bind_fail, outc_fail]
    · rw [outcome, outc_div, bind_div, bind_div, outc_div]
  obtain ⟨outer, mirrored⟩ := finishBranchReport_exact sp env program accounts data
    start report.2 (checkpointReply report.1) gates source counted
  exact ⟨outer, mirrored, limit⟩

/-- A full-length unrecognized discriminator is rejected during dispatch
without entering a charged handler. Short data is covered by the earlier
pre-dispatch stop theorem. -/
theorem unrecognized_prefix_zero (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data magic : Slice U8) (gates : DispatchReached env data)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = .ok magic)
    (notInit : magic.val ≠ [65#u8, 83#u8, 56#u8, 73#u8])
    (notCheckpoint : magic.val ≠ [65#u8, 83#u8, 56#u8, 67#u8])
    (notDeposit : magic.val ≠ [65#u8, 83#u8, 56#u8, 68#u8])
    (notTerminal : magic.val ≠ [65#u8, 83#u8, 81#u8, 56#u8]) :
    processCountedAt sp env program accounts data 0 =
      outc (processAt7V sp.host env program accounts data) 0 := by
  have rejected (a b : U8) (h : magic.val ≠ [65#u8, 83#u8, a, b]) :
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
        (Array.make 4#usize [65#u8, 83#u8, a, b]).to_slice = .ok false := by
    rw [AspisRefine.PoolHash3.byte_slice_eq3]
    simp only [Slice.eq_iff, Array.val_to_slice, Array.make_val, h, decide_false]
  apply process_dispatch_zero sp env program accounts data gates
  unfold dispatchCountedAt dispatchAt7V
  simp only [read, lift_ok_bind, bind_ok, AspisRefine.PoolHash2.full_slice2,
    rejected _ _ notInit, rejected _ _ notCheckpoint, rejected _ _ notDeposit,
    rejected _ _ notTerminal, Bool.false_eq_true, ite_false]
  rfl

#print axioms checkpoint_complete_attempt
#print axioms unrecognized_prefix_zero
#print axioms initialize_prefix_zero
#print axioms terminal_prefix_zero

end AspisE2E.PortH.G1.OtherPoolPrefix
