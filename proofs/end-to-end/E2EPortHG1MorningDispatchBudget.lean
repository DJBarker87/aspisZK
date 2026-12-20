import E2EPortHG1MorningSourceObservation

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.DispatchBudget

open Aeneas Aeneas.Std AspisX2
open AspisContracts.CoreSliceIteratorModel
open AspisRefine.Payment AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.OracleRow AspisE2E.PoolCostF
open AspisE2E.PortH.G1.SourcePoolSteps AspisE2E.PortH.G1.FullAttempt
open AspisE2E.PortH.G1.SourceObservation
open AspisE2E.PortH.G1.DepositOccurrences (observedPoolAttempts)

attribute [local instance] Classical.propDecidable

/-- Zero for the source pre-dispatch prefix, including early failure.
The upper bound on an entered dispatcher remains 64 per occurrence. -/
def dispatchAllowance (env : InvocationSyscalls7) : Execution21 → Nat
  | .call ix _ _ _ _ _ _ => if DispatchReached env ix.data.slice then 64 else 0
  | _ => 0

theorem nested_dispatchAllowance_zero (env : InvocationSyscalls7)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
    (success : Bool) (body : Execution21) (height top : Usize)
    (stack : env.stackHeight = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top) :
    dispatchAllowance env (.call ix accounts signers before tentative success body) = 0 := by
  have stopped : ¬ DispatchReached env ix.data.slice := by
    rintro ⟨actual, _, read, gate, _⟩
    have same := Result.ok_injective (read.symm.trans stack)
    subst actual
    unfold processor.require_transaction_level_invocation_v1 at gate
    rw [constant, bind_ok] at gate
    have different : (height != top) = true := bne_iff_ne.mpr nested
    simp only [different, ite_true] at gate
    obtain ⟨err, _, result⟩ := bind_ok_inv' _ _ _ gate
    cases Result.ok_injective result
  simp only [dispatchAllowance, ite_eq_right stopped]

theorem retainedCharge_le_dispatchAllowance (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7) (report : DispatchPrefixReport)
    (attempt : Execution21) (retained : RetainedSourceReportAt view sp env report attempt) :
    report.charge ≤ dispatchAllowance env attempt := by
  cases attempt with
  | atom => exact False.elim retained
  | seq => exact False.elim retained
  | call ix accounts signers before tentative success body =>
    change sourceAttemptReport view sp env ix.program_id accounts ix.data.slice = some report at retained
    change report.charge ≤ if DispatchReached env ix.data.slice then 64 else 0
    split
    · exact (sourceAttemptReport_exact view proj sp env ix.program_id accounts ix.data.slice report retained).2.2.1
    · rename_i stopped
      rw [sourceAttemptReport_before_dispatch view sp env ix.program_id accounts ix.data.slice stopped] at retained
      cases retained
      exact Nat.le_refl _

/-- Reuses the original physical list and environment indexing. The
workload cap is on entered source dispatches, so it can include
arbitrarily many observed pre-dispatch stops without billing them. -/
theorem observed_retained_source_dispatch_budget (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : poolChunksM31_12) (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (dispatchBound :
      (∑ i, dispatchAllowance (env i) (observedPoolAttempts pool ts)[i.val]) ≤ 284 * K) :
    ∃ view : FieldView2, ∃ report : Fin (observedPoolAttempts pool ts).length → DispatchPrefixReport,
      (∀ i, RetainedSourceReportAt view sp (env i) (report i) (observedPoolAttempts pool ts)[i.val] ∧
        SourceReportAt sp (env i) (report i) (observedPoolAttempts pool ts)[i.val]) ∧
      own + ∑ i, (report i).charge ≤ Q_P + 284 * K := by
  obtain ⟨view, proj, _⟩ := full_implies_eight2 chunks
  have atCall (attempt : Execution21) (member : attempt ∈ observedPoolAttempts pool ts) (e : InvocationSyscalls7) :
      ∃ report, RetainedSourceReportAt view sp e report attempt ∧ SourceReportAt sp e report attempt := by
    obtain ⟨_, _, occurs⟩ := List.mem_flatMap.mp member
    have selected := (List.mem_filter.mp occurs).2
    cases attempt with
    | atom => cases selected
    | seq => cases selected
    | call ix accounts signers before tentative success body =>
      obtain ⟨report, retained⟩ := sourceAttemptReport_total view proj sp e ix.program_id accounts ix.data.slice
      obtain ⟨source, counted, _, _⟩ :=
        sourceAttemptReport_exact view proj sp e ix.program_id accounts ix.data.slice report retained
      exact ⟨report, retained, source, counted⟩
  have rows (i : Fin (observedPoolAttempts pool ts).length) :=
    atCall (observedPoolAttempts pool ts)[i.val] (List.getElem_mem i.isLt) (env i)
  choose report exactRows using rows
  have charged := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    retainedCharge_le_dispatchAllowance view proj sp (env i) (report i)
      (observedPoolAttempts pool ts)[i.val] (exactRows i).1
  exact ⟨view, report, exactRows, Nat.add_le_add ownBound (charged.trans dispatchBound)⟩

#print axioms nested_dispatchAllowance_zero
#print axioms observed_retained_source_dispatch_budget
end AspisE2E.PortH.G1.DispatchBudget
