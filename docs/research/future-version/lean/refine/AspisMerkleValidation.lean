import AspisMerkleValidationLoop
import Mathlib.Data.List.Chain

/-! Join the literal adjacent scan to the existing model wellFormedB 22. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
attribute [local instance] Classical.propDecidable

def allIndicesGood (indices : Slice U32) : Prop :=
  (∀ j, j < indices.val.length → indices.val[j]!.val < 262144) ∧
  (∀ j, j+1 < indices.val.length → indices.val[j]!.val < indices.val[j+1]!.val)

theorem suffix_first_good (indices : Slice U32) (nonempty : 0 < indices.val.length) :
    (indices.val[0]!.val < 262144 ∧ suffixIndicesGood indices 1) ↔ allIndicesGood indices := by
  constructor
  · rintro ⟨first,tail⟩
    constructor
    · intro j hj
      by_cases zero : j = 0
      · simpa only [zero] using first
      · exact (tail j (by omega) hj).2
    · intro j hj
      have h := (tail (j+1) (by omega) hj).1
      simpa using h
  · rintro ⟨bounds,adjacent⟩
    refine ⟨bounds 0 nonempty, ?_⟩
    intro j hj hb
    have h := adjacent (j-1) (by omega)
    exact ⟨by simpa only [Nat.sub_add_cancel hj] using h, bounds j hb⟩

theorem allIndicesGood_model (indices : Slice U32) :
    allIndicesGood indices ↔
      (indices.val.map UScalar.val).Pairwise (· < ·) ∧
      ∀ x ∈ indices.val.map UScalar.val, x < 262144 := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem, List.forall_mem_iff_getElem]
  simp only [List.length_map, List.getElem_map]
  unfold allIndicesGood
  constructor
  · rintro ⟨bounds,adjacent⟩
    constructor
    · intro j hj
      simpa only [getElem!_pos indices.val j (by omega),
        getElem!_pos indices.val (j+1) hj] using adjacent j hj
    · intro j hj
      simpa only [getElem!_pos indices.val j hj] using bounds j hj
  · rintro ⟨adjacent,bounds⟩
    constructor
    · intro j hj
      simpa only [getElem!_pos indices.val j hj] using bounds j hj
    · intro j hj
      simpa only [getElem!_pos indices.val j (by omega),
        getElem!_pos indices.val (j+1) hj] using adjacent j hj

theorem well_formed_merged_model (indices : Slice U32) :
    aspis_r1_cost_probe.multiproof.well_formed_merged indices =
      .ok (decide (AspisOneTx.wellFormedB 22 (indices.val.map UScalar.val))) := by
  unfold aspis_r1_cost_probe.multiproof.well_formed_merged
  by_cases empty : indices.val = []
  · simp [core.slice.Slice.is_empty, empty, Slice.len, AspisOneTx.wellFormedB]
  · have nonempty : 0 < indices.val.length := List.length_pos_iff.mpr empty
    by_cases bound : indices.val.length ≤ 22
    · simp only [core.slice.Slice.is_empty, Slice.length, List.isEmpty_eq_false_iff.mpr empty,
        Bool.false_eq_true, ↓reduceIte, aspis_r1_cost_probe.multiproof.MAX_MERGED,
        UScalar.lt_equiv, Slice.len_val]
      simp only [show ¬ 22 < indices.val.length by omega, ↓reduceIte, bind_ok]
      have read : Slice.index_usize indices 0#usize = .ok indices.val[0]! := by
        simp [Slice.index_usize, nonempty, getElem!_pos]
      rw [read]
      simp only [bind_ok, lift]
      rw [validation_loop_model indices.val.length indices _ 1#usize (by simp) (by simp)]
      simp only [leaf_limit_val, UScalar.lt_equiv, show (1#usize).val = 1 by rfl, decide_eq_true_eq]
      simp only [show (22#usize).val = 22 by rfl,
        show indices.val.length ≠ 0 by omega, show ¬ 22 < indices.val.length by omega, ↓reduceIte]
      congr 2
      apply propext
      rw [suffix_first_good indices nonempty, allIndicesGood_model]
      simp [AspisOneTx.wellFormedB, empty, bound]
    · simp [core.slice.Slice.is_empty, empty, Slice.len, Slice.length,
        aspis_r1_cost_probe.multiproof.MAX_MERGED, UScalar.lt_equiv,
        show 22 < indices.val.length by omega, AspisOneTx.wellFormedB, bound]

#print axioms suffix_first_good
#print axioms allIndicesGood_model
#print axioms well_formed_merged_model
end AspisRefine.Merkle
end
