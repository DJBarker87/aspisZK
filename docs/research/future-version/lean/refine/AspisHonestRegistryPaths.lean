import AspisHonestRegistryPrefix

/-! Symbolic copy lemmas for membership, append and chosen empty slots. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRegistryPaths
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

private theorem eq_of_pattern {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q := Prod.ext rfl h

theorem path_left (d : HonestSpend.Data) (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (trace d) tag ⟨succRow (pathBaseRow i), 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨poseidonBlockRow (nodeBlock i) 12, 0, 1⟩ := by
  apply eq_of_pattern
  rw [pattern1, pattern1]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_left d i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem path_right (d : HonestSpend.Data) (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (trace d) tag ⟨succRow (pathBaseRow i), 0, 13⟩ = copyEndpointTuple (trace d) tag ⟨poseidonBlockRow (nodeBlock i) 0, 0, 10⟩ := by
  apply eq_of_pattern
  rw [pattern13, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_right d i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem path_output (d : HonestSpend.Data) (tag : Nat) (i : Fin 23) :
    copyEndpointTuple (trace d) tag ⟨poseidonBlockRow (nodeBlock i.castSucc) 11, 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨pathBaseRow i.succ, 0, 12⟩ := by
  apply eq_of_pattern
  rw [pattern1, pattern12]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_output d i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem input_leaf (d : HonestSpend.Data) (tag : Nat)  :
    copyEndpointTuple (trace d) tag ⟨59, 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨913, 0, 12⟩ := by
  apply eq_of_pattern
  rw [pattern1, pattern12]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.input_leaf_copy d ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem append_copy (d : HonestSpend.Data) (tag : Nat) (i : Fin 20) :
    copyEndpointTuple (trace d) tag ⟨poseidonBlockRow ⟨33+i.val, by omega⟩ 11, 0, 1⟩ = copyEndpointTuple (trace d) tag ⟨poseidonBlockRow ⟨34+i.val, by omega⟩ 12, 0, 1⟩ := by
  apply eq_of_pattern
  rw [pattern1, pattern1]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact congrFun (HonestPlacedCopies.append_copy d i) ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem input_right_zero (d : HonestSpend.Data) (j : Fin 8) :
    AppendNode.right (trace d) 4 j = 0 := by
  have h := HonestPlacedCopies.path_right d 0 j
  have hs := HonestPlacedCopies.sides_read d 0 ⟨8+j.val, by omega⟩
  rw [dite_eq_right (show ¬ 8+j.val < 8 by omega)] at hs
  exact h.symm.trans hs

theorem append_right_zero (d : HonestSpend.Data) (j : Fin 8) :
    AppendNode.right (trace d) 33 j = 0 := by
  have hp := append_read d 33 (by decide) 0
  have hi := HonestNodeTrace.initial_read (HonestSpend.statement d) (HonestLinkedTrace.trace d)
    (HonestAppendTrace.left d) HonestAppendTrace.right 33 (by
      change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega)
  have he := congrFun (hp.trans hi) ⟨8+j.val, by omega⟩
  change poseidonState (trace d) 33 0 ⟨8+j.val, by omega⟩ +
    (if j.val = 7 then 1051521018 else 0) = 0
  rw [he, HonestDigestBindings.initial_untweak]
  simp [HonestAppendTrace.right]

theorem empty_input (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨64,0,10⟩ =
      copyEndpointTuple (trace d) tag ⟨1017,0,11⟩ := by
  apply eq_of_pattern
  rw [pattern10, pattern11]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact (input_right_zero d ⟨j.val,h⟩).trans
      (HonestPlacedCopies.empty_cell d _ 1017 (Or.inl rfl)).symm
  · simp only [dite_eq_right h, ite_eq_right h]

theorem empty_direction (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨913,0,6⟩ =
      copyEndpointTuple (trace d) tag ⟨1017,1,7⟩ := by
  apply eq_of_pattern
  rw [pattern6, pattern7]
  have hz : trace d 0 913 = 0 := by
    rw [HonestPlacedCopies.path_read _ _ _ (by decide)]
    simp [HonestPlacedCopies.pathSeed, HonestPathTrace.fill, HonestSpend.path]
  rw [hz, HonestPlacedCopies.empty_cell d 10 1017 (Or.inl rfl)]

theorem empty_output (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1018,0,11⟩ =
      copyEndpointTuple (trace d) tag ⟨528,0,10⟩ := by
  apply eq_of_pattern
  rw [pattern11, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact (HonestPlacedCopies.empty_cell d _ 1018 (Or.inr rfl)).trans
      (append_right_zero d ⟨j.val,h⟩).symm
  · simp only [dite_eq_right h, ite_eq_right h]

theorem change_pair (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨523,1,1⟩ =
      copyEndpointTuple (trace d) tag ⟨540,1,1⟩ := by
  apply eq_of_pattern
  rw [pattern1, pattern1]
  have hc := (congrArg digestOf (change_read d 2 11)).trans
    (HonestHashChain.note_output (HonestSpend.statement d) d.changeOwner 1 d.asset d.changeSalt)
  have ha := (append_read d 33 (by decide) 12).trans
    (HonestNodeTrace.absorption_read (HonestSpend.statement d) (HonestLinkedTrace.trace d)
      (HonestAppendTrace.left d) HonestAppendTrace.right 33 (by
        change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega))
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    have he := congrFun ha ⟨j.val, by omega⟩
    rw [dite_eq_left h] at he
    exact (congrFun hc ⟨j.val,h⟩).trans he.symm
  · simp only [dite_eq_right h, ite_eq_right h]

#print axioms path_left
#print axioms path_right
#print axioms path_output
#print axioms input_leaf
#print axioms append_copy
#print axioms input_right_zero
#print axioms append_right_zero
#print axioms empty_input
#print axioms empty_direction
#print axioms empty_output
#print axioms change_pair
end AspisRefine.HonestRegistryPaths
