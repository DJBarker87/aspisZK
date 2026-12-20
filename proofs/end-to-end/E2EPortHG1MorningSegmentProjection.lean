import E2EPortHG1MorningFullAttempt

/-! Attach committed source rows to the exact transaction-segment preorder. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.SegmentProjection

open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.InvocationEnv7 AspisRefine.State.Log5
open AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.ForestBase.PortS
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.SourcePoolSteps
open AspisE2E.PortH.G1.FullAttempt

private abbrev Marked := Bool × Execution21

private def unmarked (call : Execution21) : Marked := (false, call)

/-- Only the top-level Pool root is marked as committed. CPI descendants
and calls in a failed transaction remain in preorder as ordinary attempts. -/
def markRoot (pool : solana_pubkey.Pubkey) (committed : Bool) : Execution21 → List Marked
  | root@(.call ix infos sg before after success body) =>
      let rest := ((inOrder body).filter (atProgram pool)).map unmarked
      if atProgram pool root then (committed, root) :: rest else rest
  | other => ((inOrder other).filter (atProgram pool)).map unmarked

def markCommitted (mark : Marked) : Option Execution21 :=
  if mark.1 then some mark.2 else none

private theorem markedRoot_calls (pool : solana_pubkey.Pubkey) (committed : Bool) (root : Execution21) :
    (markRoot pool committed root).map Prod.snd = (inOrder root).filter (atProgram pool) := by
  cases root with
  | atom => rfl
  | seq a b => simp [markRoot, unmarked, List.map_map, Function.comp_def]
  | call ix infos sg before after success body =>
      simp only [markRoot, inOrder, List.filter_cons]
      split <;> simp [unmarked, List.map_map, Function.comp_def]

private theorem markedRoot_committed (pool : solana_pubkey.Pubkey) (committed : Bool) (root : Execution21) :
    (markRoot pool committed root).filterMap markCommitted =
      if committed then [root].filter (atProgram pool) else [] := by
  cases root with
  | atom => cases committed <;> rfl
  | seq a b => cases committed <;>
      simp [markRoot, markCommitted, unmarked, atProgram, List.filterMap_map, Function.comp_def]
  | call ix infos sg before after success body =>
      simp only [markRoot, List.filter_cons, List.filter_nil]
      cases chosen : atProgram pool (.call ix infos sg before after success body) <;>
        cases committed <;>
        simp [chosen, markCommitted, unmarked, List.filterMap_map, Function.comp_def]

/-- This is the same transaction preorder used for visible segment counting. -/
def markedAttempts (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) : List Marked :=
  ts.flatMap fun t => t.1.instructions.flatMap (markRoot pool t.1.committed)

theorem markedAttempts_calls (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    (markedAttempts pool ts).map Prod.snd = observedPoolAttempts pool ts := by
  induction ts with
  | nil => rfl
  | cons tx tail ih =>
      simp only [markedAttempts, observedPoolAttempts, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ih]
      congr 1
      induction tx.1.instructions with
      | nil => rfl
      | cons root roots step =>
          simp only [List.flatMap_cons, List.map_append, List.filter_append, markedRoot_calls, step]

theorem markedAttempts_committed (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    (markedAttempts pool ts).filterMap markCommitted = committedPoolRoots pool ts := by
  induction ts with
  | nil => rfl
  | cons tx tail ih =>
      simp only [markedAttempts, committedPoolRoots, List.flatMap_cons, List.filterMap_append] at ih ⊢
      rw [ih]
      congr 1
      induction tx.1.instructions with
      | nil => cases tx.1.committed <;> rfl
      | cons root roots step =>
          simp only [List.flatMap_cons, List.filterMap_append, markedRoot_committed, step]
          cases chosen : atProgram pool root <;> cases tx.1.committed <;> simp [chosen]

theorem markedAttempts_segment_length (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    (markedAttempts pool ts).length = (ts.map fun t => (verifierAttempts pool t.1).length).sum := by
  have length := congrArg List.length (markedAttempts_calls pool ts)
  simp only [List.length_map] at length
  rw [length]
  clear length
  induction ts with
  | nil => rfl
  | cons tx tail ih =>
      simp only [observedPoolAttempts, List.flatMap_cons, List.length_append, verifierAttempts,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- A present row provides the environment only at a marked committed
root position. Equal observations at other positions remain independent. -/
def ReturnedAt {sp : TerminalSpec} (pool : solana_pubkey.Pubkey)
    (mark : Marked) (row : Option (ReturnedPool sp)) : Prop :=
  if mark.1 then ∃ source, row = some source ∧ MatchesRoot pool mark.2 source
  else row = none

private theorem alignMarked {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    (positions : List Marked) (rows : List (ReturnedPool sp))
    (aligned : List.Forall₂ (MatchesRoot pool) (positions.filterMap markCommitted) rows) :
    ∃ sources : List (Option (ReturnedPool sp)),
      List.Forall₂ (ReturnedAt pool) positions sources ∧ sources.filterMap id = rows := by
  induction positions generalizing rows with
  | nil =>
      cases aligned
      exact ⟨[], .nil, rfl⟩
  | cons position rest ih =>
      obtain ⟨committed, call⟩ := position
      cases committed
      · simp only [List.filterMap_cons, markCommitted, Bool.false_eq_true, ite_false] at aligned
        obtain ⟨sources, paired, flattened⟩ := ih rows aligned
        exact ⟨none :: sources, .cons (by rfl) paired, flattened⟩
      · simp only [List.filterMap_cons, markCommitted, ite_true] at aligned
        cases aligned with
        | cons linked tail =>
            obtain ⟨sources, paired, flattened⟩ := ih _ tail
            exact ⟨some _ :: sources, .cons ⟨_, rfl, linked⟩ paired,
              congrArg (List.cons _) flattened⟩

/-- The committed source class realizes precisely the committed positions of
the same transaction preorder used by the segment-based campaign. -/
theorem committed_segment_source_projection {sp : TerminalSpec} {pool system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {signed : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    (ts : List ObservedTransaction13)
    (classified : ∀ tx ∈ ts,
      TxClassSharedE2ENoG3 sp pool system cellBytes cellLamports createExecute u signed v w lp tx) :
    ∃ steps : PoolSteps sp Unit, ∃ sources : List (Option (ReturnedPool sp)),
      List.Forall₂ (ReturnedAt pool) (markedAttempts pool ts) sources ∧
      sources.filterMap id = poolRows steps ∧
      sources.length = (ts.map fun t => (verifierAttempts pool t.1).length).sum := by
  obtain ⟨steps, related, _⟩ := committed_poolSteps_from_sources ts classified
  rw [← markedAttempts_committed pool ts] at related
  obtain ⟨sources, positions, flattened⟩ := alignMarked _ _ related
  exact ⟨steps, sources, positions, flattened,
    positions.length_eq.symm.trans (markedAttempts_segment_length pool ts)⟩

open AspisContracts.CoreSliceIteratorModel
open AspisE2E.PortH.G1.ReachedCharge (callReachedCharge returned_callReachedCharge)

/-- Reuse the environment from the committed source row whenever available.
Only unfilled occurrence positions use the external observations. -/
def resolveEnvironment {sp : TerminalSpec} (sources : List (Option (ReturnedPool sp)))
    (unfilled : (i : Fin sources.length) → sources[i.val] = none → InvocationSyscalls7)
    (i : Fin sources.length) : InvocationSyscalls7 :=
  match read : sources[i.val] with
  | some row => row.env
  | none => unfilled i read

theorem resolveEnvironment_known {sp : TerminalSpec} (sources : List (Option (ReturnedPool sp)))
    (unfilled : (i : Fin sources.length) → sources[i.val] = none → InvocationSyscalls7)
    (i : Fin sources.length) (row : ReturnedPool sp) (known : sources[i.val] = some row) :
    resolveEnvironment sources unfilled i = row.env := by
  unfold resolveEnvironment
  split
  · rename_i actual read
    exact congrArg ReturnedPool.env (Option.some.inj (read.symm.trans known))
  · rename_i read
    cases read.symm.trans known

theorem resolveEnvironment_unfilled {sp : TerminalSpec} (sources : List (Option (ReturnedPool sp)))
    (unfilled : (i : Fin sources.length) → sources[i.val] = none → InvocationSyscalls7)
    (i : Fin sources.length) (missing : sources[i.val] = none) :
    resolveEnvironment sources unfilled i = unfilled i missing := by
  unfold resolveEnvironment
  split
  · rename_i actual read
    cases read.symm.trans missing
  · rfl

/-- A source-filled position uses the exact returned Pool charge already
realized by the adopted committed-root class. -/
theorem committed_position_charge (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (view : FieldView2) (proj : FieldProjection2 view) (mark : Marked)
    (row : ReturnedPool sp) (aligned : ReturnedAt pool mark (some row)) :
    mark.1 = true ∧ callReachedCharge sp row.env mark.2 = invocationCount sp row.env row.submission := by
  obtain ⟨flag, execution⟩ := mark
  cases flag with
  | false => cases aligned
  | true =>
      obtain ⟨actual, eq, _, _, sg, before, after, body, observed⟩ := aligned
      cases eq
      dsimp only at observed ⊢
      rw [observed]
      exact ⟨rfl, returned_callReachedCharge sp view proj row sg before after true body⟩

open AspisE2E.PoolCostF.PortS AspisE2E.PoolCostF
open AspisRefine.Pool.InvocationEnv7.PortS

/-- The full source report at a filled segment position recovers the same
answer and modeled charge as its already checked returned Pool row. -/
theorem committed_position_report (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (view : FieldView2) (proj : FieldProjection2 view) (mark : Marked)
    (row : ReturnedPool sp) (aligned : ReturnedAt pool mark (some row)) :
    ∃ report, sourceAttemptReport view sp row.env row.instruction.program_id row.infos
      row.instruction.data.slice = some report ∧ SourceReportAt sp row.env report mark.2 ∧
      report.outcome = .ok row.answer ∧ report.charge = invocationCount sp row.env row.submission := by
  obtain ⟨flag, execution⟩ := mark
  cases flag with
  | false => cases aligned
  | true =>
      obtain ⟨actual, eq, _, _, sg, before, after, body, observed⟩ := aligned
      cases eq
      obtain ⟨report, read⟩ := sourceAttemptReport_total view proj sp row.env
        row.instruction.program_id row.infos row.instruction.data.slice
      obtain ⟨source, counted, _, _⟩ := sourceAttemptReport_exact view proj sp row.env
        row.instruction.program_id row.infos row.instruction.data.slice report read
      have replay := (AspisE2E.PortH.G1.processAt7V_logged_iff sp row.env
        row.instruction.program_id row.infos row.instruction.data.slice row.answer).mpr ⟨row.log, row.run⟩
      have answer := source.symm.trans replay
      have previous := (invocationCount_of_trace sp row.env view proj row.submission row.answer row.log row.run).1
      change processCountedAt sp row.env row.instruction.program_id row.infos row.instruction.data.slice 0 =
        .ok (.ok row.answer, invocationCount sp row.env row.submission) at previous
      rw [answer, outc_ok] at counted
      have sameCharge := congrArg Prod.snd (Aeneas.Std.Result.ok_injective (counted.symm.trans previous))
      exact ⟨report, read, by rw [observed]; exact ⟨source, by simpa only [answer, outc_ok] using counted⟩,
        answer, sameCharge⟩

open AspisE2E.PortH.G1.ReachedCharge (reachedPrecharge)

private theorem observed_length_of_sources {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {ts : List ObservedTransaction13} {sources : List (Option (ReturnedPool sp))}
    (paired : List.Forall₂ (ReturnedAt pool) (markedAttempts pool ts) sources) :
    (observedPoolAttempts pool ts).length = sources.length := by
  have length := congrArg List.length (markedAttempts_calls pool ts)
  simp only [List.length_map] at length
  exact length.symm.trans paired.length_eq

/-- Instantiate the campaign environment at its original preorder index.
Class-derived rows supply committed environments, with an observation
provider used only at the remaining positions. -/
def segmentEnvironment {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {ts : List ObservedTransaction13} {sources : List (Option (ReturnedPool sp))}
    (paired : List.Forall₂ (ReturnedAt pool) (markedAttempts pool ts) sources)
    (unfilled : (i : Fin sources.length) → sources[i.val] = none → InvocationSyscalls7) :
    Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7 :=
  fun i => resolveEnvironment sources unfilled (i.cast (observed_length_of_sources paired))

theorem segment_source_report_budget {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {ts : List ObservedTransaction13} {sources : List (Option (ReturnedPool sp))}
    (paired : List.Forall₂ (ReturnedAt pool) (markedAttempts pool ts) sources)
    (unfilled : (i : Fin sources.length) → sources[i.val] = none → InvocationSyscalls7)
    (chunks : poolChunksM31_12) (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (attemptBound : (ts.map fun t => (verifierAttempts pool t.1).length).sum ≤ K) :
    let env := segmentEnvironment paired unfilled
    ∃ report : Fin (observedPoolAttempts pool ts).length → DispatchPrefixReport,
      (∀ i, SourceReportAt sp (env i) (report i) (observedPoolAttempts pool ts)[i.val]) ∧
      own + ∑ i, (report i).charge ≤ reachedPrecharge sp pool ts env own ∧
      reachedPrecharge sp pool ts env own ≤ Q_P + 64 * K := by
  have seen : (observedPoolAttempts pool ts).length ≤ K := by
    have length := congrArg List.length (markedAttempts_calls pool ts)
    simp only [List.length_map] at length
    rw [← length, markedAttempts_segment_length pool ts]
    exact attemptBound
  exact observed_source_report_budget sp pool ts (segmentEnvironment paired unfilled)
    chunks own Q_P K ownBound seen

#print axioms segment_source_report_budget
#print axioms committed_position_report
#print axioms resolveEnvironment_known
#print axioms committed_position_charge
#print axioms markedAttempts_calls
#print axioms markedAttempts_committed
#print axioms committed_segment_source_projection

end AspisE2E.PortH.G1.SegmentProjection
