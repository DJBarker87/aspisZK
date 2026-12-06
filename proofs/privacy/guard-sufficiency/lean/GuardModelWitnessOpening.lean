import GuardModelWitnessMetadata

/-! Generic public-opening closure, before the concrete record specialization.
No source-weight record or concrete recurrence is unfolded. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Subfield closure, following the existing generic opening-coefficient
argument of FieldInstance54e; isolated here to avoid importing an unrelated
whole privacy fixture merely for a scalar lemma. -/
theorem witness_lineBasis_mem {F : Type*} [Field F] (S : Subfield F) :
    ∀ (i : Nat) (x : F), x ∈ S → lineBasis i x ∈ S := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x hx
    have htwo : (2 : F) ∈ S := by simpa using S.add_mem S.one_mem S.one_mem
    have hc : 2*x*x-1 ∈ S := S.sub_mem (S.mul_mem (S.mul_mem htwo hx) hx) S.one_mem
    rw [lineBasis]
    split_ifs
    · exact S.one_mem
    · exact S.mul_mem S.one_mem (ih (i/2) (by omega) _ hc)
    · exact S.mul_mem hx (ih (i/2) (by omega) _ hc)

theorem witness_circleFibre_mem {F : Type*} [Field F] (S : Subfield F)
    {n : Nat} (C : Vec F (4*n)) (hC : ∀ j, C j ∈ S)
    (x y : F) (hx : x ∈ S) (hy : y ∈ S) (s : Fin 4) : circleFibre C x y s ∈ S := by
  have ht : (2 : F) ∈ S := by simpa using S.add_mem S.one_mem S.one_mem
  have hz : 2*x*x-1 ∈ S := S.sub_mem (S.mul_mem (S.mul_mem ht hx) hx) S.one_mem
  have channels (t : Fin 4) : circleChannels C x t ∈ S := by
    change (∑ d : Fin n, C (wire d t) * lineBasis d.val (2*x*x-1)) ∈ S
    exact sum_mem (fun d _ => S.mul_mem (hC _) (witness_lineBasis_mem S d.val _ hz))
  unfold circleFibre phiInverse
  fin_cases s <;> simp <;>
    repeat' first
      | apply S.add_mem | apply S.sub_mem | apply S.mul_mem
      | exact hx | exact hy | exact channels _

theorem witness_geoBase_of_coordinates {F E Ch : Type*} [Field F] [Field E]
    (S : Subfield F) (c : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (hx : ∀ i, c.cx i ∈ S) (hy : ∀ i, c.cy i ∈ S) :
    PTOP.TypedSpecPivot.geoBase S c := by
  intro i s j
  apply witness_circleFibre_mem S _ _ _ _ (hx i) (hy i) s
  intro k
  change ((Pi.single (c.order j) (1 : F)) : (Fin 10 → Bool) → F) (c.order k) ∈ S
  rw [Pi.single_apply]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

#print axioms witness_circleFibre_mem
#print axioms witness_geoBase_of_coordinates
end PTOP.GuardModel
