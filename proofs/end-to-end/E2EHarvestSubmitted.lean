import E2EHarvestStackBudget
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G3
open AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.Night.AttemptedCalls AspisE2E.PortH.G1.DepositOccurrences
attribute [local instance] Classical.propDecidable

def rootIx : Execution21 → Option solana_instruction.Instruction
  | .call ix _ _ _ _ _ _ => some ix
  | _ => none

def executedRoots (ts : List ObservedTransaction13) :=
  ts.flatMap fun t => (t.1.instructions.flatMap directCalls22).filterMap rootIx

def submittedPool (pool : solana_pubkey.Pubkey) (xs : List solana_instruction.Instruction) :=
  xs.filter fun ix => decide (ix.program_id = pool)

private theorem filtered (pool : solana_pubkey.Pubkey) (es : List Execution21) :
    (es.filter (atProgram pool)).length = (submittedPool pool (es.filterMap rootIx)).length := by
  unfold submittedPool
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | atom => simpa only [List.filter_cons, List.filterMap_cons, atProgram, rootIx,
        Bool.false_eq_true, ite_false] using ih
    | seq => simpa only [List.filter_cons, List.filterMap_cons, atProgram, rootIx,
        Bool.false_eq_true, ite_false] using ih
    | call ix infos sg b a ok body =>
      by_cases h : ix.program_id = pool
      · simp only [List.filterMap_cons, rootIx, List.filter_cons, atProgram, h, decide_true,
          ite_true, List.length_cons, ih]
      · simp only [List.filterMap_cons, rootIx, List.filter_cons, atProgram, h, decide_false,
          Bool.false_eq_true, ite_false, ih]

theorem top_count (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    (topPool pool ts).length = (submittedPool pool (executedRoots ts)).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have front := filtered pool (t.1.instructions.flatMap directCalls22)
    unfold topPool submittedPool executedRoots at *
    simp only [List.flatMap_cons, List.filter_append, List.length_append, front, ih]

/-- The submitted list includes foreign and direct verifier instructions.
A failed transaction may skip an arbitrary suffix. Only top-level
instructions are matched, preserving occurrence order. -/
theorem charged_roots (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (submitted : List solana_instruction.Instruction) (K : Nat)
    (ordered : (executedRoots ts).Sublist submitted)
    (cap : (submittedPool pool submitted).length ≤ K) :
    (topPool pool ts).length ≤ K ∧ (committedPoolRoots pool ts).length ≤ K := by
  have bound : (topPool pool ts).length ≤ K := by
    rw [top_count]
    exact (ordered.filter (fun ix => decide (ix.program_id = pool))).length_le.trans cap
  exact ⟨bound, (marker_account pool ts).2.2.length_le.trans bound⟩

#print axioms top_count
#print axioms charged_roots
end AspisE2E.PortH.G3
