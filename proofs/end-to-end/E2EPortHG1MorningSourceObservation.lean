import E2EPortHG1MorningSegmentProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.SourceObservation

open Aeneas Aeneas.Std AspisX2
open AspisContracts.CoreSliceIteratorModel
open AspisRefine.Payment AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.OracleRow AspisE2E.PoolCostF AspisE2E.PoolCostF.PortS
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.SourcePoolSteps AspisE2E.PortH.G1.FullAttempt
open AspisE2E.PortH.G1.DepositOccurrences (observedPoolAttempts)
open AspisE2E.PortH.G1.ReachedCharge
open AspisE2E.PortH.G1.SegmentProjection

/-- Preserve the value read by the split source reporter, including the
charge on divergence, which the outer counted result erases. -/
def RetainedSourceReportAt (view : FieldView2) (sp : TerminalSpec) (env : InvocationSyscalls7)
    (report : DispatchPrefixReport) : Execution21 → Prop
  | .call ix infos _ _ _ _ _ =>
      sourceAttemptReport view sp env ix.program_id infos ix.data.slice = some report
  | _ => False

private theorem retained_source_report_of_attempt (view : FieldView2) (proj : FieldProjection2 view)
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    {pool : solana_pubkey.Pubkey} {ts : List ObservedTransaction13} {attempt : Execution21}
    (member : attempt ∈ observedPoolAttempts pool ts) :
    ∃ report, RetainedSourceReportAt view sp env report attempt ∧
      SourceReportAt sp env report attempt ∧ report.charge ≤ callReachedCharge sp env attempt := by
  obtain ⟨_, _, occurs⟩ := List.mem_flatMap.mp member
  have selected := (List.mem_filter.mp occurs).2
  cases attempt with
  | atom => cases selected
  | seq => cases selected
  | call ix accounts sg before after success body =>
    obtain ⟨report, read⟩ := sourceAttemptReport_total view proj sp env ix.program_id accounts ix.data.slice
    obtain ⟨source, counted, _, charge⟩ :=
      sourceAttemptReport_exact view proj sp env ix.program_id accounts ix.data.slice report read
    exact ⟨report, read, ⟨source, counted⟩, charge⟩

theorem observed_retained_source_report_budget (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : poolChunksM31_12) (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (attemptBound : (observedPoolAttempts pool ts).length ≤ K) :
    ∃ view : FieldView2, ∃ report : Fin (observedPoolAttempts pool ts).length → DispatchPrefixReport,
      (∀ i, RetainedSourceReportAt view sp (env i) (report i) (observedPoolAttempts pool ts)[i.val] ∧
        SourceReportAt sp (env i) (report i) (observedPoolAttempts pool ts)[i.val]) ∧
      own + ∑ i, (report i).charge ≤ reachedPrecharge sp pool ts env own ∧
      reachedPrecharge sp pool ts env own ≤ Q_P + 64 * K := by
  obtain ⟨view, proj, _⟩ := full_implies_eight2 chunks
  have chosen (i : Fin (observedPoolAttempts pool ts).length) :
      ∃ report, RetainedSourceReportAt view sp (env i) report (observedPoolAttempts pool ts)[i.val] ∧
        SourceReportAt sp (env i) report (observedPoolAttempts pool ts)[i.val] ∧
        report.charge ≤ callReachedCharge sp (env i) (observedPoolAttempts pool ts)[i.val] :=
    retained_source_report_of_attempt view proj sp (env i) (List.getElem_mem i.isLt)
  choose report retained related charged using chosen
  exact ⟨view, report, fun i => ⟨retained i, related i⟩,
    Nat.add_le_add_left (Finset.sum_le_sum fun i _ => charged i) own,
    reachedPrecharge_le sp pool ts env chunks own Q_P K ownBound attemptBound⟩

/-- At a matched committed root, the adopted source row identifies the
source report's successful result and exact modeled charge. -/
theorem committed_retained_source_outcome (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (view : FieldView2) (proj : FieldProjection2 view) (mark : Bool × Execution21)
    (row : ReturnedPool sp) (report : DispatchPrefixReport)
    (aligned : ReturnedAt pool mark (some row))
    (retained : RetainedSourceReportAt view sp row.env report mark.2) :
    mark.2.RootSuccess ∧ report.outcome = .ok (.Ok ()) ∧
      report.charge = invocationCount sp row.env row.submission := by
  obtain ⟨actual, read, _, result, cost⟩ := committed_position_report sp pool view proj mark row aligned
  obtain ⟨flag, occurrence⟩ := mark
  cases flag with
  | false => cases aligned
  | true =>
    obtain ⟨_, eq, ok, _, sg, before, after, body, observed⟩ := aligned
    cases eq
    dsimp only at observed retained ⊢
    rw [observed] at retained ⊢
    have same := Option.some.inj (retained.symm.trans read)
    cases same
    exact ⟨rfl, result.trans (congrArg Result.ok ok), cost⟩

/-- Neither retained prefix evidence nor the exact source outcome observes
an execution-tree success bit. Committed alignment supplies it separately. -/
theorem source_report_ignores_success_bit (view : FieldView2) (sp : TerminalSpec)
    (env : InvocationSyscalls7) (report : DispatchPrefixReport)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState) (body : Execution21) :
    (RetainedSourceReportAt view sp env report (.call ix infos signers before after false body) ∧
      SourceReportAt sp env report (.call ix infos signers before after false body)) ↔
    (RetainedSourceReportAt view sp env report (.call ix infos signers before after true body) ∧
      SourceReportAt sp env report (.call ix infos signers before after true body)) :=
  Iff.rfl

#print axioms observed_retained_source_report_budget
#print axioms committed_retained_source_outcome
#print axioms source_report_ignores_success_bit
end AspisE2E.PortH.G1.SourceObservation
