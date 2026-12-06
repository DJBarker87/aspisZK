import AspisFinalMessageLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx
open AspisFuture.StageD
open scoped BigOperators

/-- Canonicality of precisely the 64 cells read by the source. Surplus bytes
are ignored; short/malformed cells are included in the complementary branch. -/
def finalMessageCanonical (bytes : Slice U8) : Prop :=
  ∀ j : Fin 64, AspisR1.FoldedLeafCodec.decodeWide
    (codecModelBytes (finalMessageCell bytes j.val)) ≠ none

/-- Source-input abstraction using the existing strict model decoder. The
unused failure default does not enter the canonical-input refinement. -/
noncomputable def finalMessageModel (bytes : Slice U8) (j : Nat) : AspisWideTower.WideExact :=
  (AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell bytes j))).getD 0

/-- Actual final_message_at computes the 64-term dot, with canonical output.
No dot-correctness or raw-accumulator invariant is assumed by this constructor. -/
theorem final_message_at_refines (bytes : Slice U8) (eq : FinalEqTable)
    (ceq : ∀ k : Fin 64, CanonQM31 (finalEqAt eq k.val))
    (hc : finalMessageCanonical bytes) :
    ∃ z, final_message_at bytes eq = Result.ok (.Ok z) ∧ CanonE z ∧
      absE z = ∑ j : Fin 64, finalMessageModel bytes j.val *
        algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (finalEqAt eq j.val)) := by
  obtain ⟨d,hd,bd,count,ed⟩ := final_eby_new
  have hf (j : Nat) (_ : 0 ≤ j) (hj : j < 64) :
      AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell bytes j)) =
        some (finalMessageModel bytes j) := by
    cases he : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell bytes j)) with
    | none => exact False.elim (hc ⟨j,hj⟩ he)
    | some v => simp [finalMessageModel,he]
  obtain ⟨z,hz,cz,ez⟩ := final_message_loop_refines bytes eq ⟨0#usize,64#usize⟩ d
    (finalMessageModel bytes) rfl (by simp) bd count ceq (by simpa using hf)
  refine ⟨z,?_,cz,?_⟩
  · simpa only [final_message_at,hd,bind_ok] using hz
  · have hsum : absE z = ∑ j ∈ Finset.range 64, finalMessageModel bytes j *
        algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (finalEqAt eq j)) := by
      simpa [ed] using ez
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    exact hsum

/-- Exact complementary emitted-domain behavior. The final-message reader
aborts at an invalid/missing cell, rather than returning clean Error.Parse. -/
theorem final_message_at_invalid (bytes : Slice U8) (eq : FinalEqTable)
    (ceq : ∀ k : Fin 64, CanonQM31 (finalEqAt eq k.val))
    (hc : ¬ finalMessageCanonical bytes) : final_message_at bytes eq = Result.fail .panic := by
  classical
  simp only [finalMessageCanonical,not_forall,not_not] at hc
  obtain ⟨j,hj⟩ := hc
  obtain ⟨d,hd,bd,count,ed⟩ := final_eby_new
  have hloop := final_message_loop_invalid bytes eq ⟨0#usize,64#usize⟩ d j.val rfl (by simp)
    j.isLt bd count ceq hj
  simpa only [final_message_at,hd,bind_ok] using hloop

/-- The requested source-to-model fold join, using the actual emitted
shared equality table and the existing natVec/foldAll definitions. -/
theorem final_message_at_fold_refines (r : FinalChallenges)
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val))
    (bytes : Slice U8) (hc : finalMessageCanonical bytes) :
    ∃ eq digits z,
      equality_tables r = Result.ok (eq,digits) ∧
      final_message_at bytes eq = Result.ok (.Ok z) ∧ CanonE z ∧
      absE z = foldAll (algebraMap QM31Exact AspisWideTower.WideExact) (r.val.map absQM31)
        (AspisAcceptance.natVec (fun j : Fin 64 => finalMessageModel bytes j.val)) 0 := by
  obtain ⟨eq,digits,he,ce,ee⟩ := final_message_table_fold
    (algebraMap QM31Exact AspisWideTower.WideExact) r cr (fun j : Fin 64 => finalMessageModel bytes j.val)
  obtain ⟨z,hz,cz,ez⟩ := final_message_at_refines bytes eq ce hc
  refine ⟨eq,digits,z,he,hz,cz,?_⟩
  rw [ez,ee]

#print axioms final_message_at_refines
#print axioms final_message_at_invalid
#print axioms final_message_at_fold_refines
end AspisRefine
