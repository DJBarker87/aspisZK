import E2EPortHG1MorningOtherPoolPrefix
import E2EPortHG1MorningReachedCharge

/-! Retain the actual AS8D post-load prefix and select the billed Pool
attempt from the source's discriminator and reached syscall results. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.FullAttempt

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisE2E.OracleRow AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open AspisRefine.Pool.InvocationEnv7 AspisE2E.PortH.Night.Cost
open AspisContracts.CoreSliceIteratorModel
open AspisE2E.PortH.G1.SourcePoolSteps AspisE2E.PortH.G1.OtherPoolPrefix
open AspisE2E.PortH.G1.DepositPrefix AspisE2E.PortH.G1.LoaderPrefix
open AspisE2E.PortH.G1.CheckpointPlan

private abbrev poolRuntime :=
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private def handlerReply (outcome : Result (PoolAnswer × Unit)) : Result DispatchAnswer :=
  Aeneas.Std.bind outcome fun answer => .ok (.Ok answer.1)

private def readMagic (data : Slice U8) : Result (Slice U8) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    data { «end» := 4#usize }

private def depositReport (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (rent : solana_rent.Rent)
    (load : Result LoaderOutcome × Nat) : DispatchPrefixReport :=
  let report := finishLoadReport poolRuntime program accounts rent () load
  finishBranchReport (handlerReply report.outcome) load.2

private def checkpointReport (report : Result (PoolAnswer × Unit) × Nat) : DispatchPrefixReport :=
  finishBranchReport (handlerReply report.1) report.2

private theorem magic_cmp (magic : Slice U8) (a b : U8)
    (bytes : magic.val = [65#u8, 83#u8, a, b]) (x y : U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8, 83#u8, x, y]).to_slice = .ok (decide (a = x ∧ b = y)) := by
  rw [AspisRefine.PoolHash3.byte_slice_eq3]
  simp only [Slice.eq_iff, bytes, Array.val_to_slice, Array.make_val,
    List.cons.injEq, true_and, and_true]

theorem deposit_complete_attempt (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data magic : Slice U8)
    (rent : solana_rent.Rent) (start : Nat)
    (gates : DispatchReached env data) (read : readMagic data = .ok magic)
    (bytes : magic.val = [65#u8, 83#u8, 56#u8, 68#u8])
    (rentValue : env.rent = .ok (.Ok rent))
    (load : Result LoaderOutcome × Nat)
    (recorded : reportLoad view program accounts data start = some load) :
    let report := depositReport program accounts rent load
    processAt7V sp.host env program accounts data = report.outcome ∧
      processCountedAt sp env program accounts data start = outc report.outcome report.charge ∧
      report.charge ≤ start + 64 := by
  have init := magic_cmp magic 56#u8 68#u8 bytes 56#u8 73#u8
  have checkpoint := magic_cmp magic 56#u8 68#u8 bytes 56#u8 67#u8
  have deposit := magic_cmp magic 56#u8 68#u8 bytes 56#u8 68#u8
  change _ = Result.ok false at init checkpoint
  change _ = Result.ok true at deposit
  unfold readMagic at read
  obtain ⟨original, counted, limit⟩ := reportLoad_exact view proj program accounts data start load recorded
  obtain ⟨sourceRun, countedRun, _⟩ :=
    finishLoadReport_exact poolRuntime program accounts data rent () start load original counted
  let post := finishLoadReport poolRuntime program accounts rent () load
  have source : dispatchAt7V sp.host env program accounts data = handlerReply post.outcome := by
    unfold dispatchAt7V
    simp only [read, bind_ok, AspisRefine.PoolHash2.full_slice2, init, checkpoint, deposit,
      Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch, sourceRun]
    rfl
  have measured : dispatchCountedAt sp env program accounts data start =
      outc (handlerReply post.outcome) load.2 := by
    unfold dispatchCountedAt
    simp only [read, lift_ok_bind, AspisRefine.PoolHash2.full_slice2, init, checkpoint, deposit,
      Bool.false_eq_true, ite_false, ite_true, rentValue,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [bind_apply, countedRun]
    unfold handlerReply
    rcases result_trichotomy post.outcome with ⟨value, outcome⟩ | ⟨error, outcome⟩ | outcome
    · rw [outcome, outc_ok, bind_ok, k_ok, bind_ok]
      rfl
    · rw [outcome, outc_fail, bind_ok, k_error, bind_fail, outc_fail]
    · rw [outcome, outc_div, bind_div, bind_div, outc_div]
  obtain ⟨outer, mirrored⟩ := finishBranchReport_exact sp env program accounts data
    start load.2 (handlerReply post.outcome) gates source measured
  exact ⟨outer, mirrored, limit⟩

private inductive ChargedArm where
  | checkpoint
  | deposit

private def armBytes : ChargedArm → List U8
  | .checkpoint => [65#u8, 83#u8, 56#u8, 67#u8]
  | .deposit => [65#u8, 83#u8, 56#u8, 68#u8]

attribute [local instance] Classical.propDecidable

/-- Discover whether the actual opening gates and discriminator reach a
charged handler. Clock remains in the ordinary ASQ8 source evaluation. -/
private def liveArm (env : InvocationSyscalls7) (data : Slice U8) : Option (ChargedArm × solana_rent.Rent) :=
  if DispatchReached env data then
    match (readMagic data).match with
    | .ok magic =>
      if magic.val = armBytes .checkpoint then
        match env.rent.match with
        | .ok (.Ok rent) => some (.checkpoint, rent)
        | _ => none
      else if magic.val = armBytes .deposit then
        match env.rent.match with
        | .ok (.Ok rent) => some (.deposit, rent)
        | _ => none
      else none
    | _ => none
  else none

private theorem liveArm_iff (env : InvocationSyscalls7) (data : Slice U8)
    (arm : ChargedArm) (rent : solana_rent.Rent) :
    liveArm env data = some (arm, rent) ↔
      DispatchReached env data ∧ ∃ magic, readMagic data = .ok magic ∧
        magic.val = armBytes arm ∧ env.rent = .ok (.Ok rent) := by
  unfold liveArm
  by_cases gates : DispatchReached env data
  · simp only [if_pos gates, gates, true_and]
    rcases result_trichotomy (readMagic data) with ⟨magic, read⟩ | ⟨error, failed⟩ | diverged
    · simp only [read, Result.match.ok, Result.ok.injEq, exists_eq_left]
      rcases result_trichotomy env.rent with ⟨answer, observed⟩ | ⟨error, failed⟩ | diverged
      · cases answer with
        | Err error => cases arm <;> simp [observed]
        | Ok actual =>
            cases arm with
            | checkpoint =>
                simp only [observed, Result.match.ok, Result.ok.injEq, core.result.Result.Ok.injEq]
                by_cases ck : magic.val = armBytes .checkpoint
                · simp [ck]
                · simp [ck, apply_ite]
            | deposit =>
                have disjoint : armBytes ChargedArm.checkpoint ≠ armBytes .deposit := by decide
                simp only [observed, Result.match.ok, Result.ok.injEq, core.result.Result.Ok.injEq]
                by_cases ck : magic.val = armBytes .checkpoint
                · have no : magic.val ≠ armBytes .deposit := ck ▸ disjoint
                  simp [ck, no, disjoint]
                · simp [ck]
      · cases arm <;> simp [failed]
      · cases arm <;> simp [diverged]
    · simp [failed]
    · simp [diverged]
  · simp [gates]

/-- Read the exact retained AS8C or AS8D report at the reached source branch.
The fallback uses the original outcome and the ordinary counter at every
other discriminator and pre-handler stop. -/
def sourceAttemptReport (view : FieldView2) (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) : Option DispatchPrefixReport :=
  match liveArm env data with
  | some (.checkpoint, rent) =>
      (reportCheckpointComplete poolRuntime program accounts data rent () 0).map checkpointReport
  | some (.deposit, rent) =>
      (reportLoad view program accounts data 0).map (depositReport program accounts rent)
  | none => some ⟨processAt7V sp.host env program accounts data,
      invocationCount sp env ⟨program, accounts, data⟩⟩

/-- Before the dispatcher is entered, its actual report retains zero
permutation work, even if the outer source result is failure or divergence. -/
theorem sourceAttemptReport_before_dispatch (view : FieldView2)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (stopped : ¬ DispatchReached env data) :
    sourceAttemptReport view sp env program accounts data =
      some ⟨processAt7V sp.host env program accounts data, 0⟩ := by
  have counted := stopped_before_dispatch_prefix sp env program accounts data 0 stopped
  have zero : invocationCount sp env ⟨program, accounts, data⟩ = 0 := by
    change countOf (processCountedAt sp env program accounts data 0) = 0
    rw [counted]
    rcases result_trichotomy (processAt7V sp.host env program accounts data) with
      ⟨answer, returned⟩ | ⟨err, failed⟩ | diverged
    · simp only [returned, outc_ok, countOf_ok]
    · simp only [failed, outc_fail, countOf_ok]
    · simp only [diverged, outc_div, countOf_div]
  simp only [sourceAttemptReport, liveArm, ite_eq_right stopped, zero]

theorem sourceAttemptReport_total (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) :
    ∃ report, sourceAttemptReport view sp env program accounts data = some report := by
  unfold sourceAttemptReport
  cases liveArm env data with
  | none => exact ⟨_, rfl⟩
  | some entry =>
      obtain ⟨kind, rent⟩ := entry
      cases kind with
      | checkpoint =>
          obtain ⟨report, read⟩ := reportCheckpointComplete_total poolRuntime program accounts data rent () 0
          change ∃ out, (reportCheckpointComplete poolRuntime program accounts data rent () 0).map
            checkpointReport = some out
          rw [read]
          exact ⟨_, rfl⟩
      | deposit =>
          obtain ⟨report, read⟩ := reportLoad_total view proj program accounts data 0
          change ∃ out, (reportLoad view program accounts data 0).map (depositReport program accounts rent) = some out
          rw [read]
          exact ⟨_, rfl⟩

theorem sourceAttemptReport_exact (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) (report : DispatchPrefixReport)
    (recorded : sourceAttemptReport view sp env program accounts data = some report) :
    processAt7V sp.host env program accounts data = report.outcome ∧
      processCountedAt sp env program accounts data 0 = outc report.outcome report.charge ∧
      report.charge ≤ 64 ∧
      report.charge ≤ AspisE2E.PortH.G1.ReachedCharge.reserveReached
        (processCountedAt sp env program accounts data 0) := by
  suffices facts : processAt7V sp.host env program accounts data = report.outcome ∧
      processCountedAt sp env program accounts data 0 = outc report.outcome report.charge ∧ report.charge ≤ 64 by
    obtain ⟨source, counted, limit⟩ := facts
    refine ⟨source, counted, limit, ?_⟩
    rw [counted]
    rcases result_trichotomy report.outcome with ⟨answer, h⟩ | ⟨error, h⟩ | h
    · simp only [h, outc_ok, AspisE2E.PortH.G1.ReachedCharge.reserveReached, Result.match.ok, Nat.le_refl]
    · simpa only [h, outc_fail, AspisE2E.PortH.G1.ReachedCharge.reserveReached, Result.match.ok] using limit
    · simpa only [h, outc_div, AspisE2E.PortH.G1.ReachedCharge.reserveReached, Result.match.div] using limit
  unfold sourceAttemptReport at recorded
  cases branch : liveArm env data with
  | none =>
      rw [branch] at recorded
      cases recorded
      obtain ⟨cost, bound⟩ := invocationCount_spec sp env view proj ⟨program, accounts, data⟩
      exact ⟨rfl, cost, bound⟩
  | some entry =>
      obtain ⟨kind, rent⟩ := entry
      obtain ⟨gates, magic, read, bytes, rentValue⟩ := (liveArm_iff env data kind rent).mp branch
      rw [branch] at recorded
      cases kind with
      | checkpoint =>
          obtain ⟨found, computed⟩ := reportCheckpointComplete_total poolRuntime program accounts data rent () 0
          change (reportCheckpointComplete poolRuntime program accounts data rent () 0).map
            checkpointReport = some report at recorded
          rw [computed] at recorded
          cases recorded
          obtain ⟨source, counted, limit⟩ := checkpoint_complete_attempt sp env program accounts data magic rent 0
            gates read bytes rentValue found computed
          exact ⟨source, counted, by exact limit.trans (by decide)⟩
      | deposit =>
          obtain ⟨found, computed⟩ := reportLoad_total view proj program accounts data 0
          change (reportLoad view program accounts data 0).map
            (depositReport program accounts rent) = some report at recorded
          rw [computed] at recorded
          cases recorded
          exact deposit_complete_attempt view proj sp env program accounts data magic rent 0
            gates read bytes rentValue found computed

open AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.Night.AttemptedCalls AspisE2E.PortH.G1.DepositOccurrences
open AspisE2E.PortH.G1.ReachedCharge (callReachedCharge reachedPrecharge reachedPrecharge_le)

/-- The report belongs to this observed call's exact instruction, accounts,
and supplied invocation environment. Its physical success bit is still
part of the observation. -/
def SourceReportAt (sp : TerminalSpec) (env : InvocationSyscalls7)
    (report : DispatchPrefixReport) : Execution21 → Prop
  | .call ix accounts _ _ _ _ _ =>
      processAt7V sp.host env ix.program_id accounts ix.data.slice = report.outcome ∧
      processCountedAt sp env ix.program_id accounts ix.data.slice 0 =
        outc report.outcome report.charge
  | _ => False

private theorem atProgram_of_attempt {pool : solana_pubkey.Pubkey}
    {ts : List ObservedTransaction13} {occurrence : Execution21}
    (observed : occurrence ∈ observedPoolAttempts pool ts) : atProgram pool occurrence = true := by
  obtain ⟨_, _, member⟩ := List.mem_flatMap.mp observed
  exact (List.mem_filter.mp member).2

theorem source_report_of_observed_attempt (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    {pool : solana_pubkey.Pubkey} {ts : List ObservedTransaction13} {occurrence : Execution21}
    (observed : occurrence ∈ observedPoolAttempts pool ts) :
    ∃ report, SourceReportAt sp env report occurrence ∧ report.charge ≤ callReachedCharge sp env occurrence := by
  have selected := atProgram_of_attempt observed
  cases occurrence with
  | atom => cases selected
  | seq => cases selected
  | call ix accounts sg before after success body =>
      obtain ⟨report, read⟩ := sourceAttemptReport_total view proj sp env ix.program_id accounts ix.data.slice
      obtain ⟨source, counted, _, charge⟩ :=
        sourceAttemptReport_exact view proj sp env ix.program_id accounts ix.data.slice report read
      exact ⟨report, ⟨source, counted⟩, charge⟩

/-- One source report per original preorder occurrence, including equal and
rolled-back calls. The aggregate is consumable at the existing reached
campaign reservation. -/
theorem observed_source_report_budget (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : poolChunksM31_12) (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (attemptBound : (observedPoolAttempts pool ts).length ≤ K) :
    ∃ report : Fin (observedPoolAttempts pool ts).length → DispatchPrefixReport,
      (∀ i, SourceReportAt sp (env i) (report i) (observedPoolAttempts pool ts)[i.val]) ∧
      own + ∑ i, (report i).charge ≤ reachedPrecharge sp pool ts env own ∧
      reachedPrecharge sp pool ts env own ≤ Q_P + 64 * K := by
  obtain ⟨view, proj, _⟩ := full_implies_eight2 chunks
  have chosen (i : Fin (observedPoolAttempts pool ts).length) :
      ∃ report, SourceReportAt sp (env i) report (observedPoolAttempts pool ts)[i.val] ∧
        report.charge ≤ callReachedCharge sp (env i) (observedPoolAttempts pool ts)[i.val] :=
    source_report_of_observed_attempt view proj sp (env i) (List.getElem_mem i.isLt)
  choose report related charged using chosen
  exact ⟨report, related, Nat.add_le_add_left (Finset.sum_le_sum fun i _ => charged i) own,
    reachedPrecharge_le sp pool ts env chunks own Q_P K ownBound attemptBound⟩

#print axioms observed_source_report_budget
#print axioms sourceAttemptReport_total
#print axioms sourceAttemptReport_exact
#print axioms deposit_complete_attempt

#print axioms sourceAttemptReport_before_dispatch
end AspisE2E.PortH.G1.FullAttempt
