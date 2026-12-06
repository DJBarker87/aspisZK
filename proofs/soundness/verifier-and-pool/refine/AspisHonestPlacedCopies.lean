import AspisHonestDigestBindings
import AspisHonestPathReadback

/-! Actual chosen-pair occupancy and membership/append copy cells on the
single placed trace. No CopyLinkBalance or semantic endpoint is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedCopies
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

def pathSeed (d : HonestSpend.Data) : Trace K :=
  HonestPathTrace.fill (HonestValueTrace.putValues (HonestAssetTrace.seed d))
    (HonestMembershipTrace.current (HonestSpend.inputCommitment d) HonestSpend.path) HonestSpend.path

theorem path_read (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024)
    (hb : 57 ≤ b.val/16) : trace d c b = pathSeed d c b := by
  rw [late_read _ _ _ hb]
  exact HonestMembershipTrace.preserves_late _ _ _ _ _ _ hb

theorem current_read (d : HonestSpend.Data) (i : Fin 24) (j : Fin 8) :
    trace d ⟨1+j.val, by omega⟩ (pathBaseRow i) =
      merkleRootAux (HonestSpend.inputCommitment d) HonestSpend.path i.val j := by
  rw [path_read _ _ _ (pathBaseRow_mem i).1]
  exact HonestPathReadback.current _ _ _ i j

theorem sides_read (d : HonestSpend.Data) (i : Fin 24) (j : Fin 16) :
    trace d (j.castAdd 13) (succRow (pathBaseRow i)) =
      if h : j.val < 8 then
        merkleRootAux (HonestSpend.inputCommitment d) HonestSpend.path i.val ⟨j.val,h⟩ else 0 := by
  have hb : 57 ≤ (succRow (pathBaseRow i)).val/16 := by
    dsimp [succRow, pathBaseRow]; omega
  rw [path_read _ _ _ hb]
  exact (HonestPathReadback.sides _ _ _ i j).trans (by
    simp only [HonestSpend.path, Bool.false_eq_true, ite_false,
      HonestMembershipTrace.current, dite_eq_right, dite_eq_left]
    )

theorem empty_cell (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024)
    (hb : b = 1017 ∨ b = 1018) : trace d c b = 0 := by
  rw [late_read _ _ _ (by rcases hb with rfl | rfl <;> decide)]
  exact HonestLinkedTrace.empty_cell d c b hb

theorem occupancy_holds (d : HonestSpend.Data) :
    Holds occupancyFamily (HonestSpend.statement d) (trace d) := by
  rw [occupancy_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    simp [empty_cell d _ b hb]
  · simp [empty_cell d _ 1017 (Or.inl rfl)]
  · exact empty_cell d 0 1018 (Or.inr rfl)

theorem input_first (d : HonestSpend.Data) :
    AppendNode.left (trace d) 4 = HonestSpend.inputCommitment d := by
  have h := membership_read d 4 (Or.inl (by decide)) 12
  have he : AppendNode.left (trace d) 4 = AppendNode.left (HonestLinkedTrace.trace d) 4 := by
    funext i
    exact congrFun h ⟨i.val, by omega⟩
  exact he.trans (HonestLinkedTrace.input_first d)

theorem chosen_pair (d : HonestSpend.Data) :
    InputPair.leaf (trace d) =
      AspisPool.V7PairLeafOccupancy.singleOutputPair (HonestSpend.inputCommitment d) := by
  have hs : (fun i : Fin 8 => trace d ⟨2+i.val, by omega⟩ 1017) = fun _ => 0 :=
    funext (fun i => empty_cell d _ 1017 (Or.inl rfl))
  unfold InputPair.leaf
  rw [input_first, hs, empty_cell d 0 1017 (Or.inl rfl), empty_cell d 1 1017 (Or.inl rfl)]
  rfl

/-- Every membership node's left absorption equals its actual path-side row. -/
theorem path_left (d : HonestSpend.Data) (i : Fin 24) (j : Fin 8) :
    trace d (j.castAdd 21) (succRow (pathBaseRow i)) =
      AppendNode.left (trace d) (nodeBlock i) j := by
  have hn := nodeBlock_node i
  have hm := membership_read d (nodeBlock i) (by
    unfold ScheduleNode at hn
    rcases hn with h | h
    · exact Or.inl h
    · have hi := i.isLt
      unfold nodeBlock
      split_ifs <;> simp_all <;> omega) 12
  have ha := congrFun (HonestNodeTrace.absorption_read (HonestSpend.statement d) (pathSeed d)
    (HonestMembershipTrace.left (HonestSpend.inputCommitment d) HonestSpend.path)
    (HonestMembershipTrace.right (HonestSpend.inputCommitment d) HonestSpend.path)
    (nodeBlock i) hn) ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at ha
  have he := (congrFun hm ⟨j.val, by omega⟩).trans ha
  have hs := sides_read d i ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at hs
  change trace d (j.castAdd 21) (succRow (pathBaseRow i)) =
    poseidonState (trace d) (nodeBlock i) 12 ⟨j.val, by omega⟩
  rw [he]
  change trace d (j.castAdd 21) (succRow (pathBaseRow i)) = _ at hs
  simpa [HonestMembershipTrace.left, HonestMembershipTrace.level_nodeBlock,
    HonestSpend.path, Bool.false_eq_true, ite_false, HonestMembershipTrace.current] using hs

/-- The right-side copy includes the registry's lane-seven inverse tweak. -/
theorem path_right (d : HonestSpend.Data) (i : Fin 24) (j : Fin 8) :
    trace d ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) =
      AppendNode.right (trace d) (nodeBlock i) j := by
  have hb : (4 ≤ (nodeBlock i).val ∧ (nodeBlock i).val < 25) ∨ 54 ≤ (nodeBlock i).val := by
    unfold nodeBlock
    split_ifs <;> dsimp <;> omega
  have hm := membership_read d (nodeBlock i) hb 0
  have hi := HonestNodeTrace.initial_read (HonestSpend.statement d) (pathSeed d)
    (HonestMembershipTrace.left (HonestSpend.inputCommitment d) HonestSpend.path)
    (HonestMembershipTrace.right (HonestSpend.inputCommitment d) HonestSpend.path)
    (nodeBlock i) (nodeBlock_node i)
  have he := congrFun (hm.trans hi) ⟨8+j.val, by omega⟩
  have hu := HonestDigestBindings.initial_untweak
    (HonestMembershipTrace.right (HonestSpend.inputCommitment d) HonestSpend.path (nodeBlock i)) j
  have hs := sides_read d i ⟨8+j.val, by omega⟩
  rw [dite_eq_right (show ¬ (8+j.val < 8) by omega)] at hs
  change trace d ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) =
    poseidonState (trace d) (nodeBlock i) 0 ⟨8+j.val, by omega⟩ +
      (if j.val = 7 then (1051521018 : K) else 0)
  change trace d ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) = 0 at hs
  rw [he, hu, hs]
  simp [HonestMembershipTrace.right, HonestMembershipTrace.level_nodeBlock,
    HonestSpend.path, Bool.false_eq_true, ite_false]

/-- All 23 nonfinal node outputs feed the next path's current digest. -/
theorem path_output (d : HonestSpend.Data) (i : Fin 23) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow (nodeBlock i.castSucc) 11) =
      trace d ⟨1+j.val, by omega⟩ (pathBaseRow i.succ) := by
  have hb : (4 ≤ (nodeBlock i.castSucc).val ∧ (nodeBlock i.castSucc).val < 25) ∨
      54 ≤ (nodeBlock i.castSucc).val := by
    simp only [nodeBlock, Fin.val_castSucc]
    split_ifs <;> dsimp <;> omega
  have hm := membership_read d (nodeBlock i.castSucc) hb 11
  have ho := HonestMembershipTrace.node_output (HonestSpend.statement d)
    (HonestValueTrace.putValues (HonestAssetTrace.seed d))
    (HonestSpend.inputCommitment d) HonestSpend.path i.castSucc
  have h := congrFun ((congrArg digestOf hm).trans ho) j
  exact h.trans (current_read d i.succ j).symm

/-- The chosen note commitment is the carried leaf at the first path row. -/
theorem input_leaf_copy (d : HonestSpend.Data) (j : Fin 8) :
    trace d (j.castAdd 21) 59 = trace d ⟨1+j.val, by omega⟩ 913 := by
  have h := congrFun ((congrArg digestOf (input_read d 2 11)).trans
    (HonestHashChain.chosen_input_output d)) j
  exact h.trans (current_read d 0 j).symm

/-- All twenty enabled append carry copies on this same trace. -/
theorem append_copy (d : HonestSpend.Data) (i : Fin 20) :
    digestOf (poseidonState (trace d) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (trace d) ⟨34+i.val, by omega⟩ := by
  have hp := append_read d ⟨33+i.val, by omega⟩ (by change 33 ≤ 33+i.val ∧ 33+i.val < 54; omega) 11
  have hc := append_read d ⟨34+i.val, by omega⟩ (by change 33 ≤ 34+i.val ∧ 34+i.val < 54; omega) 12
  have h := HonestAppendTrace.output_copy d (HonestLinkedTrace.trace d) i
  funext j
  exact (congrFun (congrArg digestOf hp) j).trans
    ((congrFun h j).trans (congrFun hc ⟨j.val, by omega⟩).symm)

#print axioms path_read
#print axioms current_read
#print axioms sides_read
#print axioms empty_cell
#print axioms occupancy_holds
#print axioms input_first
#print axioms chosen_pair
#print axioms path_left
#print axioms path_right
#print axioms path_output
#print axioms input_leaf_copy
#print axioms append_copy
end AspisRefine.HonestPlacedCopies
