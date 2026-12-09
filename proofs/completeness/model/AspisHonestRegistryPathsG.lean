import AspisHonestRegistryPrefixG

/-! W1 step 8: membership, input-pair and append copy links on the placed trace of a general
withdrawal (`HonestSpend.DataG`).

Input pair (registry links 1124073490, 1124073491, weight kind 0, active at every index):
- the level-0 right input (row 64, pattern 10) is the pair's second commitment in both slot
  choices (`input_rightG`, from `path_rightG` at level 0, the witness's `selected` and `sibling`
  fields), and row 1017 columns 2..9 hold that commitment (`write_occupancy`);
- the path direction bit (row 913 column 0) equals the side cell (row 1017 column 10).
Append (links 1124073496 + 2l, kind 3, and 1124073497 + 2l, kind 4): the weight of the left link
of level l is 1 - bit l and of the right link bit l; `kind3_bit`/`kind4_bit` read the bit off a
nonzero weight, and `append_link_zeroG`/`append_link_oneG` prove the link in that branch. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRegistryPaths
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

private theorem eq_of_patternG {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q := Prod.ext rfl h

/-! ### Weight kinds 3 and 4: a nonzero weight fixes the index bit -/

theorem kind3_bit (link : CopyLink) (hk : link.weightKind = 3) (n : Nat) (v : Variant)
    (hw : copyLinkWeight (K := K) link n v ≠ 0) : ((n >>> link.weightLevel) &&& 1) = 0 := by
  obtain ⟨tag, k, lvl, p, c⟩ := link
  simp only at hk
  subst hk
  change (((1 - ((n >>> lvl) &&& 1)) : Nat) : K) ≠ 0 at hw
  show ((n >>> lvl) &&& 1) = 0
  have h2 : ((n >>> lvl) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
  by_contra h
  have h1 : ((n >>> lvl) &&& 1) = 1 := by omega
  rw [h1] at hw
  exact hw (by norm_num)

theorem kind4_bit (link : CopyLink) (hk : link.weightKind = 4) (n : Nat) (v : Variant)
    (hw : copyLinkWeight (K := K) link n v ≠ 0) : ¬ ((n >>> link.weightLevel) &&& 1) = 0 := by
  obtain ⟨tag, k, lvl, p, c⟩ := link
  simp only at hk
  subst hk
  change (((n >>> lvl) &&& 1 : Nat) : K) ≠ 0 at hw
  show ¬ ((n >>> lvl) &&& 1) = 0
  intro h
  rw [h] at hw
  exact hw (by norm_num)

section general
variable (g : HonestSpend.DataG)

theorem path_leftG (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (traceG g) tag ⟨succRow (pathBaseRow i), 0, 1⟩ =
      copyEndpointTuple (traceG g) tag ⟨poseidonBlockRow (nodeBlock i) 12, 0, 1⟩ := by
  apply eq_of_patternG
  rw [pattern1, pattern1]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_leftG g i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem path_rightG (tag : Nat) (i : Fin 24) :
    copyEndpointTuple (traceG g) tag ⟨succRow (pathBaseRow i), 0, 13⟩ =
      copyEndpointTuple (traceG g) tag ⟨poseidonBlockRow (nodeBlock i) 0, 0, 10⟩ := by
  apply eq_of_patternG
  rw [pattern13, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_rightG g i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem path_outputG (tag : Nat) (i : Fin 23) :
    copyEndpointTuple (traceG g) tag ⟨poseidonBlockRow (nodeBlock i.castSucc) 11, 0, 1⟩ =
      copyEndpointTuple (traceG g) tag ⟨pathBaseRow i.succ, 0, 12⟩ := by
  apply eq_of_patternG
  rw [pattern1, pattern12]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.path_outputG g i ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

theorem input_leafG (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨59, 0, 1⟩ = copyEndpointTuple (traceG g) tag ⟨913, 0, 12⟩ := by
  apply eq_of_patternG
  rw [pattern1, pattern12]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact HonestPlacedCopies.input_leaf_copyG g ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

/-- Zero bit at level i: the append output is the next node's left input. -/
theorem append_link_zeroG (tag : Nat) (i : Fin 20) (hz : digestBitZero (HonestSpend.statementG g) i) :
    copyEndpointTuple (traceG g) tag ⟨poseidonBlockRow ⟨33+i.val, by omega⟩ 11, 0, 1⟩ =
      copyEndpointTuple (traceG g) tag ⟨poseidonBlockRow ⟨34+i.val, by omega⟩ 12, 0, 1⟩ := by
  apply eq_of_patternG
  rw [pattern1, pattern1]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact congrFun (HonestPlacedCopies.append_copy_zeroG g i hz) ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

/-- One bit at level i: the append output is the next node's right input (with the lane-seven
inverse tweak of pattern 10). -/
theorem append_link_oneG (tag : Nat) (i : Fin 20) (hz : ¬ digestBitZero (HonestSpend.statementG g) i) :
    copyEndpointTuple (traceG g) tag ⟨poseidonBlockRow ⟨33+i.val, by omega⟩ 11, 1, 1⟩ =
      copyEndpointTuple (traceG g) tag ⟨poseidonBlockRow ⟨34+i.val, by omega⟩ 0, 0, 10⟩ := by
  apply eq_of_patternG
  rw [pattern1, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact congrFun (HonestPlacedCopies.append_copy_oneG g i hz) ⟨j.val,h⟩
  · simp only [dite_eq_right h, ite_eq_right h]

/-- The level-0 sibling-ordered right digest is the pair's second commitment, either slot. -/
theorem second_level0G :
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

theorem input_rightG (j : Fin 8) : AppendNode.right (traceG g) 4 j = g.pair.secondCommitment j := by
  have h := HonestPlacedCopies.path_rightG g 0 j
  have hs := HonestPlacedCopies.sides_readG g 0 ⟨8+j.val, by omega⟩
  rw [dite_eq_right (show ¬ 8+j.val < 8 by omega)] at hs
  have hj : (⟨8+j.val-8, by omega⟩ : Fin 8) = j := Fin.ext (by simp)
  rw [hj] at hs
  refine h.symm.trans (hs.trans ?_)
  rw [← congrFun (second_level0G g) j]
  split_ifs <;> rfl

theorem second_cellG (lane : Fin 8) :
    traceG g ⟨2+lane.val, by omega⟩ 1017 = g.pair.secondCommitment lane :=
  (HonestPlacedCopies.late_pairG g _ 1017 (by decide)).trans (HonestLinkedTrace.commitment_cellG g lane)

/-- Link 1124073490: the level-0 right input is the pair row's second commitment. -/
theorem input_pairG (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨64,0,10⟩ = copyEndpointTuple (traceG g) tag ⟨1017,0,11⟩ := by
  apply eq_of_patternG
  rw [pattern10, pattern11]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact (input_rightG g ⟨j.val,h⟩).trans (second_cellG g ⟨j.val,h⟩).symm
  · simp only [dite_eq_right h, ite_eq_right h]

theorem direction_cellG : traceG g 0 913 = if (g.path 0).1 then 1 else 0 := by
  rw [HonestPlacedCopies.path_readG _ _ _ (by decide)]
  exact HonestPathReadback.direction _ _ _ 0

/-- Link 1124073491: the level-0 direction bit is the pair row's side cell. -/
theorem side_linkG (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨913,0,6⟩ = copyEndpointTuple (traceG g) tag ⟨1017,1,7⟩ := by
  apply eq_of_patternG
  rw [pattern6, pattern7]
  have hs : traceG g 10 1017 = if (g.path 0).1 then 1 else 0 :=
    (HonestPlacedCopies.late_pairG g 10 1017 (by decide)).trans (HonestLinkedTrace.side_cellG g)
  rw [direction_cellG, hs]

theorem append_right_zeroG (j : Fin 8) : AppendNode.right (traceG g) 33 j = 0 := by
  have hp := append_readG g 33 (by decide) 0
  have hi := HonestNodeTrace.initial_read (HonestSpend.statementG g) (HonestLinkedTrace.traceG g)
    (HonestAppendTrace.leftG g) (HonestAppendTrace.rightG g) 33 (by
      change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega)
  have he := congrFun (hp.trans hi) ⟨8+j.val, by omega⟩
  change poseidonState (traceG g) 33 0 ⟨8+j.val, by omega⟩ +
    (if j.val = 7 then 1051521018 else 0) = 0
  rw [he, HonestDigestBindings.initial_untweak]
  simp [HonestAppendTrace.rightG]

/-- Link 1124073495: the empty output slot (row 1018) is block 33's zero right input. -/
theorem empty_outputG (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨1018,0,11⟩ = copyEndpointTuple (traceG g) tag ⟨528,0,10⟩ := by
  apply eq_of_patternG
  rw [pattern11, pattern10]
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    exact ((HonestPlacedCopies.late_pairG g ⟨2+j.val, by omega⟩ 1018 (by decide)).trans
      (HonestLinkedTrace.output_emptyG g ⟨2+j.val, by omega⟩ (by show 2 + j.val < 10; omega))).trans
      (append_right_zeroG g ⟨j.val,h⟩).symm
  · simp only [dite_eq_right h, ite_eq_right h]

/-- Link 1124073494: the change commitment is block 33's left input. -/
theorem change_pairG (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨523,1,1⟩ = copyEndpointTuple (traceG g) tag ⟨540,1,1⟩ := by
  apply eq_of_patternG
  rw [pattern1, pattern1]
  have hc := (congrArg digestOf (change_readG g 2 11)).trans
    (HonestHashChain.note_output (HonestSpend.statementG g) g.d.changeOwner (g.v.change : K)
      g.d.asset g.d.changeSalt)
  have ha := (append_readG g 33 (by decide) 12).trans
    (HonestNodeTrace.absorption_read (HonestSpend.statementG g) (HonestLinkedTrace.traceG g)
      (HonestAppendTrace.leftG g) (HonestAppendTrace.rightG g) 33 (by
        change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega))
  funext j
  by_cases h : j.val < 8
  · simp only [dite_eq_left h, ite_eq_left h]
    have he := congrFun ha ⟨j.val, by omega⟩
    rw [dite_eq_left h] at he
    exact (congrFun hc ⟨j.val,h⟩).trans he.symm
  · simp only [dite_eq_right h, ite_eq_right h]

end general

#print axioms kind3_bit
#print axioms kind4_bit
#print axioms path_leftG
#print axioms path_rightG
#print axioms path_outputG
#print axioms input_leafG
#print axioms append_link_zeroG
#print axioms append_link_oneG
#print axioms second_level0G
#print axioms input_rightG
#print axioms second_cellG
#print axioms input_pairG
#print axioms direction_cellG
#print axioms side_linkG
#print axioms append_right_zeroG
#print axioms empty_outputG
#print axioms change_pairG
end AspisRefine.HonestRegistryPaths
