import CompilerRowPoseidonWriter29c
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem lane_append_left29 (a b : List Nat) (j : Nat) (hj : j < a.length) : lane29 (a ++ b) j = lane29 a j := by
  unfold lane29
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem lane_take29 (a : List Nat) (n j : Nat) (hj : j < n) : lane29 (a.take n) j = lane29 a j := by
  unfold lane29
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

theorem lens29 (L R : Array U32 8#usize) :
    (valsOf29 L).length = 8 ∧ (valsOf29 R).length = 8 := by
  constructor
  · unfold valsOf29; rw [List.length_map, L.property]; rfl
  · unfold valsOf29; rw [List.length_map, R.property]; rfl

theorem lane_parentIn_lo29 (L R : Array U32 8#usize) (k : Nat) (hk : k < 8) :
    lane29 (parentIn29 (valsOf29 L) (valsOf29 R)) k = (L[k]!).val := by
  obtain ⟨hLl, hRl⟩ := lens29 L R
  unfold parentIn29
  rw [lane_append_left29 _ _ _ (by simp [hLl, hRl]; omega), lane_append_left29 _ _ _ (by omega),
    lane_valsOf29 L k (by have : (8#usize).val = 8 := rfl; omega)]

theorem lane_parentIn_mid29 (L R : Array U32 8#usize) (k : Nat) (h8 : 8 ≤ k) (h15 : k < 15) :
    lane29 (parentIn29 (valsOf29 L) (valsOf29 R)) k = (R[k - 8]!).val := by
  obtain ⟨hLl, hRl⟩ := lens29 L R
  unfold parentIn29
  have hap := lane_append_right29 (valsOf29 L) ((valsOf29 R).take 7) (k - 8)
  rw [hLl, show 8 + (k - 8) = k by omega] at hap
  rw [lane_append_left29 _ _ _ (by simp [hLl, hRl]; omega), hap, lane_take29 _ _ _ (by omega),
    lane_valsOf29 R (k - 8) (by have : (8#usize).val = 8 := rfl; omega)]

theorem lane_parentIn_hi29 (L R : Array U32 8#usize) :
    lane29 (parentIn29 (valsOf29 L) (valsOf29 R)) 15 = ((R[7]!).val + tweak29) % pM25 := by
  obtain ⟨hLl, hRl⟩ := lens29 L R
  unfold parentIn29
  have hap := lane_append_right29 ((valsOf29 L) ++ (valsOf29 R).take 7) [((valsOf29 R).getD 7 0 + tweak29) % pM25] 0
  have hlen : ((valsOf29 L) ++ (valsOf29 R).take 7).length = 15 := by simp [hLl, hRl]
  rw [hlen] at hap
  rw [hap]
  have h7 := lane_valsOf29 R 7 (by have : (8#usize).val = 8 := rfl; omega)
  unfold lane29 at h7
  unfold lane29
  simp only [List.getD_cons_zero]
  rw [h7]

#print axioms lane_parentIn_lo29
#print axioms lane_parentIn_mid29
#print axioms lane_parentIn_hi29
end I2
