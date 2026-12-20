import E2EHarvestReceiptWire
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

theorem all_attempts_budget (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : poolChunksM31_12) (own Q_P : Nat) (ownBound : own ≤ Q_P)
    :
    ∃ view : FieldView2, ∃ report : Fin (observedPoolAttempts pool ts).length → DispatchPrefixReport,
      (∀ i, RetainedSourceReportAt view sp (env i) (report i) (observedPoolAttempts pool ts)[i.val] ∧
        SourceReportAt sp (env i) (report i) (observedPoolAttempts pool ts)[i.val]) ∧
      own + ∑ i, (report i).charge ≤ Q_P + 64 * (observedPoolAttempts pool ts).length := by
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
  refine ⟨view, report, exactRows, Nat.add_le_add ownBound (charged.trans ?_)⟩
  have each (i : Fin (observedPoolAttempts pool ts).length) :
      dispatchAllowance (env i) (observedPoolAttempts pool ts)[i.val] ≤ 64 := by
    cases (observedPoolAttempts pool ts)[i.val] <;> simp [dispatchAllowance]
    split <;> omega
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)

#print axioms all_attempts_budget
end AspisE2E.PortH.G1.DispatchBudget

namespace AspisE2E.CostK
open AspisR1 AspisE2E.UtxoConservation

theorem arbitrary_raw_bound {Q P B K v : Nat} {m : ℚ} (positive : 1 ≤ B)
    (count : v ≤ B) (unit : m ≤ 1)
    (raw : m ≤ exactSoundCost (Q + 11*B) v + epsP2Coll (P + K) +
        epsZeroPreimage (P + K)) :
    m ≤ exactSoundCost (Q + 11*B) v + epsP2Coll (P + K) +
        epsZeroPreimage (P + K) ∧
    (permutationRoom (Q + P + B) (P + K) → m ≤ ((Q:ℚ) + P + B) / 2^100) :=
  ⟨raw, fun room => quadratic_budget positive unit raw le_rfl count room⟩

end AspisE2E.CostK
namespace AspisE2E.PortH.G3
open AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisE2E.CostK AspisE2E.PortH.G1.RootOrder
open AspisE2E.PortH.G1.DepositOccurrences

open AspisE2E.Interactive

def attemptCost (pool : solana_pubkey.Pubkey) (B : Nat) (ts : List ObservedTransaction13) :=
  7780 * localWidth B pool ts + 64 * (observedPoolAttempts pool ts).length

variable {X : Type} (p : Program Bytes State X) (tx : X → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey) (B : Nat)

def attemptPeak : Nat :=
  let cost := fun x => attemptCost pool B (tx x)
  cost (eval (Classical.choose (reached_peak p cost)) p).2

theorem attemptPeak_spec :
    (∀ H, attemptCost pool B (tx (eval H p).2) ≤ attemptPeak p tx pool B) ∧
    ∃ G, attemptPeak p tx pool B = attemptCost pool B (tx (eval G p).2) := by
  let cost := fun x => attemptCost pool B (tx x)
  exact ⟨Classical.choose_spec (reached_peak p cost),_,rfl⟩

theorem attemptPeak_le (K : Nat) (width : B ≤ K)
    (tops : ∀ H, (topPool pool (tx (eval H p).2)).length ≤ K)
    (calls : ∀ H, 64 * (observedPoolAttempts pool (tx (eval H p).2)).length ≤ 284 * K) :
    attemptPeak p tx pool B ≤ 8064 * K := by
  obtain ⟨G,h⟩ := (attemptPeak_spec p tx pool B).2
  rw [h,attemptCost]
  have low := max_le width (tops G)
  have cap := calls G
  unfold localWidth
  omega

#print axioms attemptPeak_spec
#print axioms attemptPeak_le
end AspisE2E.PortH.G3
