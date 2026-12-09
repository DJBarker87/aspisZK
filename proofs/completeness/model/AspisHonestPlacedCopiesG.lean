import AspisHonestDigestBindingsG
import AspisHonestPlacedCopies

/-! W1 step 5: occupancy, input pair, membership and append copy cells on the placed trace of a
general withdrawal (`HonestSpend.DataG`). The path rows hold the witness's own direction bits and
siblings (`HonestPathTrace.fill`, as `write_path_aux` orders `(left, right)` by the bit), so the
path-side copies are proved for either direction; the append copies are proved in the branch the
index bit selects. No CopyLinkBalance or semantic endpoint is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedCopies
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

section general
variable (g : HonestSpend.DataG)

def pathSeedG : Trace K :=
  HonestPathTrace.fill (HonestLinkedTrace.innerG g)
    (HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path) g.path

theorem path_readG (c : Fin 29) (b : Fin 1024) (hb : 57 ≤ b.val/16) :
    traceG g c b = pathSeedG g c b := by
  rw [late_readG _ _ _ hb]
  exact HonestMembershipTrace.preserves_late _ _ _ _ _ _ hb

theorem current_readG (i : Fin 24) (j : Fin 8) :
    traceG g ⟨1+j.val, by omega⟩ (pathBaseRow i) =
      merkleRootAux (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i.val j := by
  rw [path_readG _ _ _ (pathBaseRow_mem i).1]
  exact HonestPathReadback.current _ _ _ i j

/-- The side row of level i: (left, right) ordered by the witness's direction bit. -/
theorem sides_readG (i : Fin 24) (j : Fin 16) :
    traceG g (j.castAdd 13) (succRow (pathBaseRow i)) =
      if h : j.val < 8 then
        (if (g.path i).1 then (g.path i).2 ⟨j.val,h⟩
         else HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i ⟨j.val,h⟩)
      else (if (g.path i).1 then
          HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i ⟨j.val-8, by omega⟩
        else (g.path i).2 ⟨j.val-8, by omega⟩) := by
  have hb : 57 ≤ (succRow (pathBaseRow i)).val/16 := by
    dsimp [succRow, pathBaseRow]; omega
  rw [path_readG _ _ _ hb]
  exact HonestPathReadback.sides _ _ _ i j

theorem late_pairG (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    traceG g c b = HonestLinkedTrace.traceG g c b :=
  late_readG _ _ _ (by omega)

theorem occupancy_holdsG : Holds occupancyFamily (HonestSpend.statementG g) (traceG g) := by
  have h := (occupancy_holds_iff _ _).mp (HonestLinkedTrace.occupancy_holdsG g)
  have e7 : ∀ c, traceG g c 1017 = HonestLinkedTrace.traceG g c 1017 :=
    fun c => late_pairG g c 1017 (by decide)
  have e8 : ∀ c, traceG g c 1018 = HonestLinkedTrace.traceG g c 1018 :=
    fun c => late_pairG g c 1018 (by decide)
  rw [occupancy_holds_iff]
  refine ⟨fun b hb => ?_, ?_, ?_⟩
  · rcases hb with rfl | rfl
    · simp only [e7]
      exact h.1 1017 (Or.inl rfl)
    · simp only [e8]
      exact h.1 1018 (Or.inr rfl)
  · simp only [e7]
    exact h.2.1
  · rw [e8]
    exact h.2.2

theorem input_firstG : AppendNode.left (traceG g) 4 = g.pair.firstCommitment := by
  have h := membership_readG g 4 (Or.inl (by decide)) 12
  have he : AppendNode.left (traceG g) 4 = AppendNode.left (HonestLinkedTrace.traceG g) 4 := by
    funext i
    exact congrFun h ⟨i.val, by omega⟩
  exact he.trans (HonestLinkedTrace.input_firstG g)

/-- The placed trace's input pair is the witness's pair leaf. -/
theorem chosen_pairG : InputPair.leaf (traceG g) = g.pair := by
  have e7 : ∀ c, traceG g c 1017 = HonestLinkedTrace.traceG g c 1017 :=
    fun c => late_pairG g c 1017 (by decide)
  have hl := HonestLinkedTrace.chosen_pairG g
  unfold InputPair.leaf at hl ⊢
  rw [input_firstG]
  simp only [e7]
  rw [← hl, HonestLinkedTrace.input_firstG]

/-- Every membership node's left absorption equals its actual path-side row, either direction. -/
theorem path_leftG (i : Fin 24) (j : Fin 8) :
    traceG g (j.castAdd 21) (succRow (pathBaseRow i)) =
      AppendNode.left (traceG g) (nodeBlock i) j := by
  have hn := nodeBlock_node i
  have hm := membership_readG g (nodeBlock i) (by
    unfold ScheduleNode at hn
    rcases hn with h | h
    · exact Or.inl h
    · have hi := i.isLt
      unfold nodeBlock
      split_ifs <;> simp_all <;> omega) 12
  have ha := congrFun (HonestNodeTrace.absorption_read (HonestSpend.statementG g) (pathSeedG g)
    (HonestMembershipTrace.left (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (nodeBlock i) hn) ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at ha
  have he := (congrFun hm ⟨j.val, by omega⟩).trans ha
  have hs := sides_readG g i ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at hs
  change traceG g (j.castAdd 21) (succRow (pathBaseRow i)) =
    poseidonState (traceG g) (nodeBlock i) 12 ⟨j.val, by omega⟩
  rw [he]
  change traceG g (j.castAdd 21) (succRow (pathBaseRow i)) = _ at hs
  rw [hs]
  simp only [HonestMembershipTrace.left, HonestMembershipTrace.level_nodeBlock]
  split_ifs <;> rfl

/-- The right-side copy includes the registry's lane-seven inverse tweak; either direction. -/
theorem path_rightG (i : Fin 24) (j : Fin 8) :
    traceG g ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) =
      AppendNode.right (traceG g) (nodeBlock i) j := by
  have hb : (4 ≤ (nodeBlock i).val ∧ (nodeBlock i).val < 25) ∨ 54 ≤ (nodeBlock i).val := by
    unfold nodeBlock
    split_ifs <;> dsimp <;> omega
  have hm := membership_readG g (nodeBlock i) hb 0
  have hi := HonestNodeTrace.initial_read (HonestSpend.statementG g) (pathSeedG g)
    (HonestMembershipTrace.left (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (nodeBlock i) (nodeBlock_node i)
  have he := congrFun (hm.trans hi) ⟨8+j.val, by omega⟩
  have hu := HonestDigestBindings.initial_untweak
    (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path (nodeBlock i)) j
  have hs := sides_readG g i ⟨8+j.val, by omega⟩
  rw [dite_eq_right (show ¬ (8+j.val < 8) by omega)] at hs
  change traceG g ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) =
    poseidonState (traceG g) (nodeBlock i) 0 ⟨8+j.val, by omega⟩ +
      (if j.val = 7 then (1051521018 : K) else 0)
  change traceG g ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) = _ at hs
  rw [he, hu, hs]
  have hj : (⟨8+j.val-8, by omega⟩ : Fin 8) = j := Fin.ext (by simp)
  simp only [hj, HonestMembershipTrace.right, HonestMembershipTrace.level_nodeBlock]
  split_ifs <;> rfl

/-- All 23 nonfinal node outputs feed the next path's current digest. -/
theorem path_outputG (i : Fin 23) (j : Fin 8) :
    traceG g (j.castAdd 21) (poseidonBlockRow (nodeBlock i.castSucc) 11) =
      traceG g ⟨1+j.val, by omega⟩ (pathBaseRow i.succ) := by
  have hb : (4 ≤ (nodeBlock i.castSucc).val ∧ (nodeBlock i.castSucc).val < 25) ∨
      54 ≤ (nodeBlock i.castSucc).val := by
    simp only [nodeBlock, Fin.val_castSucc]
    split_ifs <;> dsimp <;> omega
  have hm := membership_readG g (nodeBlock i.castSucc) hb 11
  have ho := HonestMembershipTrace.node_output (HonestSpend.statementG g)
    (HonestLinkedTrace.innerG g) (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i.castSucc
  have h := congrFun ((congrArg digestOf hm).trans ho) j
  exact h.trans (current_readG g i.succ j).symm

/-- The chosen note commitment is the carried leaf at the first path row. -/
theorem input_leaf_copyG (j : Fin 8) :
    traceG g (j.castAdd 21) 59 = traceG g ⟨1+j.val, by omega⟩ 913 := by
  have h := congrFun ((congrArg digestOf (input_readG g 2 11)).trans
    (HonestHashChain.note_output (HonestSpend.statementG g) _ _ _ _)) j
  exact h.trans (current_readG g 0 j).symm

theorem append_leftG (i : Fin 20) :
    AppendNode.left (traceG g) ⟨34+i.val, by omega⟩ =
      AppendNode.left (HonestAppendTrace.traceG g (HonestLinkedTrace.traceG g)) ⟨34+i.val, by omega⟩ := by
  have hc := append_readG g ⟨34+i.val, by omega⟩ (by change 33 ≤ 34+i.val ∧ 34+i.val < 54; omega) 12
  funext j
  exact congrFun hc ⟨j.val, by omega⟩

theorem append_rightG (i : Fin 20) :
    AppendNode.right (traceG g) ⟨34+i.val, by omega⟩ =
      AppendNode.right (HonestAppendTrace.traceG g (HonestLinkedTrace.traceG g)) ⟨34+i.val, by omega⟩ := by
  have hc := append_readG g ⟨34+i.val, by omega⟩ (by change 33 ≤ 34+i.val ∧ 34+i.val < 54; omega) 0
  funext j
  change poseidonState (traceG g) _ 0 _ + _ = poseidonState _ _ 0 _ + _
  rw [hc]

theorem append_outputG (i : Fin 20) :
    digestOf (poseidonState (traceG g) ⟨33+i.val, by omega⟩ 11) =
      digestOf (poseidonState (HonestAppendTrace.traceG g (HonestLinkedTrace.traceG g))
        ⟨33+i.val, by omega⟩ 11) := by
  rw [append_readG g ⟨33+i.val, by omega⟩ (by change 33 ≤ 33+i.val ∧ 33+i.val < 54; omega) 11]

/-- Zero index bit: the append output is copied to the next node's left input. -/
theorem append_copy_zeroG (i : Fin 20) (hz : digestBitZero (HonestSpend.statementG g) i) :
    digestOf (poseidonState (traceG g) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (traceG g) ⟨34+i.val, by omega⟩ := by
  rw [append_outputG, append_leftG]
  exact HonestAppendTrace.output_copy_zeroG g _ i hz

/-- One index bit: the append output is copied to the next node's right input. -/
theorem append_copy_oneG (i : Fin 20) (hz : ¬ digestBitZero (HonestSpend.statementG g) i) :
    digestOf (poseidonState (traceG g) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.right (traceG g) ⟨34+i.val, by omega⟩ := by
  rw [append_outputG, append_rightG]
  exact HonestAppendTrace.output_copy_oneG g _ i hz

end general

#print axioms occupancy_holdsG
#print axioms input_firstG
#print axioms chosen_pairG
#print axioms path_leftG
#print axioms path_rightG
#print axioms path_outputG
#print axioms input_leaf_copyG
#print axioms append_copy_zeroG
#print axioms append_copy_oneG
end AspisRefine.HonestPlacedCopies
