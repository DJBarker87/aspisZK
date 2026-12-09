import AspisHonestRegistryPrefixT
import AspisHonestRegistryPathsG

/-! W1 for private transfers, step 8: membership, input-pair, output-pair and append copy links
on the placed trace of a general transfer (`HonestSpend.DataT`).

Membership, input pair (1124073490, 1124073491) and append (1124073496 + 2l, 1124073497 + 2l):
the G links with the T readers. Output pair, as the compiler writes a transfer
(`out_pair_r` = node(recipient, change), `out_rec` occupied with the change commitment):
- 1124073492 (kind 1), `change_outT`: change digest (row 523) = row 1018 columns 2..9;
- 1124073493 (kind 1), `recipient_pairT`: recipient digest (row 475) = block 33 left input;
- 1124073495 (kind 0), `out_pairT`: row 1018 columns 2..9 = block 33 right input.
Each is proved from `output_bindingsT`, `append_left33T` (`left_read33T`), `append_right33T`
(`right_read33T`) and `out_commitmentT`. Link 1124073494 (kind 2, the withdrawal's change as
block 33's left input) has weight 0 for every transfer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRegistryPaths
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

private theorem eq_of_patternT {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q := Prod.ext rfl h

section transfer
variable (g : HonestSpend.DataT)

theorem path_leftT (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (traceT g) tag ⟨succRow (pathBaseRow i), 0, 1⟩ =
      copyEndpointTuple (traceT g) tag ⟨poseidonBlockRow (nodeBlock i) 12, 0, 1⟩ := by
  apply eq_of_patternT
  rw [pattern1, pattern1]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_leftT g i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem path_rightT (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (traceT g) tag ⟨succRow (pathBaseRow i), 0, 13⟩ =
      copyEndpointTuple (traceT g) tag ⟨poseidonBlockRow (nodeBlock i) 0, 0, 10⟩ := by
  apply eq_of_patternT
  rw [pattern13, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_rightT g i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem path_outputT (tag : Nat) (i : Fin 23) :
    copyEndpointTuple (traceT g) tag ⟨poseidonBlockRow (nodeBlock i.castSucc) 11, 0, 1⟩ =
      copyEndpointTuple (traceT g) tag ⟨pathBaseRow i.succ, 0, 12⟩ := by
  apply eq_of_patternT
  rw [pattern1, pattern12]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_outputT g i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem input_leafT (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨59, 0, 1⟩ = copyEndpointTuple (traceT g) tag ⟨913, 0, 12⟩ := by
  apply eq_of_patternT
  rw [pattern1, pattern12]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.input_leaf_copyT g ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

/-- Zero bit at level i: the append output is the next node's left input. -/
theorem append_link_zeroT (tag : Nat) (i : Fin 20) (hz : digestBitZero (HonestSpend.statementT g) i) :
    copyEndpointTuple (traceT g) tag ⟨poseidonBlockRow ⟨33+i.val, by omega⟩ 11, 0, 1⟩ =
      copyEndpointTuple (traceT g) tag ⟨poseidonBlockRow ⟨34+i.val, by omega⟩ 12, 0, 1⟩ := by
  apply eq_of_patternT
  rw [pattern1, pattern1]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact congrFun (HonestPlacedCopies.append_copy_zeroT g i hz) ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

/-- One bit at level i: the append output is the next node's right input (with the lane-seven
inverse tweak of pattern 10). -/
theorem append_link_oneT (tag : Nat) (i : Fin 20) (hz : ¬ digestBitZero (HonestSpend.statementT g) i) :
    copyEndpointTuple (traceT g) tag ⟨poseidonBlockRow ⟨33+i.val, by omega⟩ 11, 1, 1⟩ =
      copyEndpointTuple (traceT g) tag ⟨poseidonBlockRow ⟨34+i.val, by omega⟩ 0, 0, 10⟩ := by
  apply eq_of_patternT
  rw [pattern1, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact congrFun (HonestPlacedCopies.append_copy_oneT g i hz) ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

/-- The level-0 sibling-ordered right digest is the pair's second commitment, either slot. -/
theorem second_level0T :
    (if (g.path 0).1 then
        HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path 0
      else (g.path 0).2) = g.pair.secondCommitment := by
  have hs := g.sibling
  have hc := g.selected
  change (if (g.path 0).1 then HonestSpend.inputCommitmentF g.d g.f g.v else (g.path 0).2) = _
  unfold AspisPool.V7PairLeafOccupancy.PairLeaf.selectedCommitment at hc
  cases hb : (g.path 0).1
  · rw [hb] at hs
    simpa using hs
  · rw [hb] at hc
    simpa using hc.symm

theorem input_rightT (j : Fin 8) : AppendNode.right (traceT g) 4 j = g.pair.secondCommitment j := by
  have h := HonestPlacedCopies.path_rightT g 0 j
  have hs := HonestPlacedCopies.sides_readT g 0 ⟨8+j.val, by omega⟩
  rw [dite_eq_right (show ¬ 8+j.val < 8 by omega)] at hs
  have hj : (⟨8+j.val-8, by omega⟩ : Fin 8) = j := Fin.ext (by simp)
  rw [hj] at hs
  refine h.symm.trans (hs.trans ?_)
  rw [← congrFun (second_level0T g) j]
  split_ifs <;> rfl

theorem second_cellT (lane : Fin 8) :
    traceT g ⟨2+lane.val, by omega⟩ 1017 = g.pair.secondCommitment lane :=
  (HonestPlacedCopies.late_pairT g _ 1017 (by decide)).trans
    ((HonestLinkedTrace.in_cellT g _).trans (HonestLinkedTrace.commitment_cellG g.toG lane))

/-- Link 1124073490: the level-0 right input is the pair row's second commitment. -/
theorem input_pairT (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨64,0,10⟩ = copyEndpointTuple (traceT g) tag ⟨1017,0,11⟩ := by
  apply eq_of_patternT
  rw [pattern10, pattern11]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact (input_rightT g ⟨j.val,h⟩).trans (second_cellT g ⟨j.val,h⟩).symm
  · simp only [dite_eq_right h, ite_eq_right h]

theorem direction_cellT : traceT g 0 913 = if (g.path 0).1 then 1 else 0 := by
  rw [HonestPlacedCopies.path_readT _ _ _ (by decide)]
  exact HonestPathReadback.direction _ _ _ 0

/-- Link 1124073491: the level-0 direction bit is the pair row's side cell. -/
theorem side_linkT (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨913,0,6⟩ = copyEndpointTuple (traceT g) tag ⟨1017,1,7⟩ := by
  apply eq_of_patternT
  rw [pattern6, pattern7]
  have hs : traceT g 10 1017 = if (g.path 0).1 then 1 else 0 :=
    (HonestPlacedCopies.late_pairT g 10 1017 (by decide)).trans
      ((HonestLinkedTrace.in_cellT g 10).trans (HonestLinkedTrace.side_cellG g.toG))
  rw [direction_cellT, hs]

/-- Link 1124073492 (weight kind 1): the change digest (block 32 output, row 523) is the output
pair row's commitment (row 1018, columns 2..9, as `out_rec` writes it). -/
theorem change_outT (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨523,0,1⟩ = copyEndpointTuple (traceT g) tag ⟨1018,0,11⟩ := by
  apply eq_of_patternT
  rw [pattern1, pattern11]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact ((output_bindingsT g).2.2.2.1 ⟨j.val,h⟩).trans
      (HonestPlacedCopies.out_commitmentT g ⟨j.val,h⟩).symm
  · simp only [dite_eq_right h, ite_eq_right h]

/-- Link 1124073493 (weight kind 1): the recipient digest (block 29 output, row 475) is block 33's
left input (absorption row 540). -/
theorem recipient_pairT (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨475,0,1⟩ = copyEndpointTuple (traceT g) tag ⟨540,0,1⟩ := by
  apply eq_of_patternT
  rw [pattern1, pattern1]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact ((output_bindingsT g).2.2.1 ⟨j.val,h⟩).trans
      (congrFun (HonestPlacedCopies.append_left33T g) ⟨j.val,h⟩).symm
  · simp only [dite_eq_right h, ite_eq_right h]

/-- Link 1124073495 (weight kind 0): the output pair row's commitment (row 1018) is block 33's
right input (row 528 capacity half, with the lane-seven inverse tweak): both are the change. -/
theorem out_pairT (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨1018,0,11⟩ = copyEndpointTuple (traceT g) tag ⟨528,0,10⟩ := by
  apply eq_of_patternT
  rw [pattern11, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact (HonestPlacedCopies.out_commitmentT g ⟨j.val,h⟩).trans
      (congrFun (HonestPlacedCopies.append_right33T g) ⟨j.val,h⟩).symm
  · simp only [dite_eq_right h, ite_eq_right h]

end transfer

#print axioms path_leftT
#print axioms path_rightT
#print axioms path_outputT
#print axioms input_leafT
#print axioms append_link_zeroT
#print axioms append_link_oneT
#print axioms second_level0T
#print axioms input_rightT
#print axioms second_cellT
#print axioms input_pairT
#print axioms direction_cellT
#print axioms side_linkT
#print axioms change_outT
#print axioms recipient_pairT
#print axioms out_pairT
end AspisRefine.HonestRegistryPaths
