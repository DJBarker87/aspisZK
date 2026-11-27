import AspisFinalEquality
import AspisAcceptanceAlgebra

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisFuture.StageD
open scoped BigOperators

/-- The sum against the actual emitted equality table is the final-message
fold. This is the table/algebra join, not an EbyKDot execution theorem. -/
theorem final_message_table_fold {E : Type} [Field E]
    (e : QM31Exact →+* E) (r : FinalChallenges)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val))
    (f : Fin 64 → E) :
    ∃ eq digits,
      aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables r = Result.ok (eq,digits) ∧
      (∀ k : Fin 64, CanonQM31 (finalEqAt eq k.val)) ∧
      (∑ j : Fin 64, f j * e (absQM31 (finalEqAt eq j.val))) =
        foldAll e (r.val.map absQM31) (AspisAcceptance.natVec f) 0 := by
  obtain ⟨eq,digits,he,ee,ed⟩ := final_equality_tables_refines r cr
  refine ⟨eq,digits,he,fun k => (ee k).1,?_⟩
  rw [foldAll_zero_eq_sum]
  have hl : (r.val.map absQM31).length = 6 := by simp
  rw [hl]
  change _ = ∑ j ∈ Finset.range 64, AspisAcceptance.natVec f j * eqw e (r.val.map absQM31) j
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [(ee j).2,final_eqw_map]
  simp [AspisAcceptance.natVec]

#print axioms final_message_table_fold
end AspisRefine
