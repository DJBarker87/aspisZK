import GuardModelCorrectedWeights
import GuardModelTailFlatCore

/-! Entry identity for the corrected 21-coordinate aggregate tail, with the
actual specified public weights. Only public pivot/embedding identifications
are retained; no tail-entry equation or rank is assumed. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.GuardSufficiencyNativePQColumn
open PTOP.GuardSufficiencyPQCoefficientMap PTOP.GuardSufficiencySourceNativePQ
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem fixed_foldedWeight_dual {Ch : Type} (c : Public Ch) :
    foldedWeightFixed c = dual c.alpha0 (publicWeightFixed c) := by
  funext j
  rw [dual_entry (n:=256)]
  unfold foldedWeightFixed
  apply Finset.sum_congr rfl
  intro t _
  rw [perm_order]
  simp only [wire]

theorem fixed_foldedWeight_source {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) :
    foldedWeightFixed c = dual c.alpha0 (PTOP.SpecAttemptPivot.weights (physicalRow 0) c) := by
  rw [fixed_foldedWeight_dual,fixed_publicWeight_source c AddedPivotExcluded AddedEmbedding]

theorem fixed_tail_head {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE)
    (j : Fin 1024) (k : Fin 21) (hk : k.val < 7) :
    tailColumnFixed c j k = sourceRaw (physicalRow 0) c ⟨k.val,hk⟩ j := by
  rw [fixed_sourceRaw c AddedPivotExcluded AddedEmbedding]
  by_cases h0 : k.val = 0
  · have he : (⟨k.val,hk⟩ : Fin 7) = 0 := Fin.ext h0
    simp only [tailColumnFixed,if_pos h0,he]
  · simp only [tailColumnFixed,if_neg h0,dif_pos hk]

theorem fixed_tailColumn_source {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (j : Fin 1024) :
    tailColumnFixed c j =
      (flatColumn (n:=64) c.alpha0 c.alpha1 (PTOP.SpecAttemptPivot.weights (physicalRow 0) c)
        (sourceRaw (physicalRow 0) c) (fun i => c.embedding (c.cx i)) c.lx j).2 := by
  funext k
  rw [flatColumn_tail (n:=64)]
  by_cases h7 : k.val < 7
  · rw [dif_pos h7]
    exact fixed_tail_head c AddedPivotExcluded AddedEmbedding j k h7
  · have h0 : ¬ k.val = 0 := by omega
    rw [dif_neg h7]
    by_cases h14 : k.val < 14
    · rw [dif_pos h14]
      simp only [tailColumnFixed,if_neg h0,dif_neg h7,if_pos h14]
      rw [←fixed_publicWeight_source c AddedPivotExcluded AddedEmbedding,columnRound_entry (n:=256)]
      apply Finset.sum_congr rfl
      intro t _
      rw [←perm_order t]
      have he : k.val = 7+j.val%4+((![0,3,2,1] : Fin 4 → Nat) t) ↔
          k.val-7 = j.val%4+((![0,3,2,1] : Fin 4 → Nat) t) := by omega
      simp only [he,wire]
    · rw [dif_neg h14]
      simp only [tailColumnFixed,if_neg h0,dif_neg h7,if_neg h14]
      rw [←fixed_foldedWeight_source c AddedPivotExcluded AddedEmbedding,columnRound_entry (n:=64),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [←perm_order t]
      have he : k.val = 14+(j.val/4)%4+((![0,3,2,1] : Fin 4 → Nat) t) ↔
          k.val-14 = (j.val/4)%4+((![0,3,2,1] : Fin 4 → Nat) t) := by omega
      simp only [he]
      split_ifs
      · simp only [wire,div_eq_mul_inv]
        ring
      · simp

#print axioms fixed_foldedWeight_dual
#print axioms fixed_tailColumn_source
end PTOP.GuardModel
