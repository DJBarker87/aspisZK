import AspisHonestDigestBindingsT
import AspisHonestPlacedCopiesG

/-! W1 for private transfers, step 5: occupancy, input pair, membership and append copy cells on
the placed trace of a general transfer (`HonestSpend.DataT`). The G proofs with the T placement
readers, plus the three output-pair reads the transfer's copy links need: block 33's left input
is the recipient commitment (`append_left33T`), its right input the change commitment
(`append_right33T`), and row 1018 columns 2..9 the change commitment (`out_commitmentT`).
Occupancy takes the wallet's change sentinel (`changeF .. 7 ≠ 0`), as `occupancy_holdsT` of the
linked trace does. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedCopies
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

section transfer
variable (g : HonestSpend.DataT)

def pathSeedT : Trace K :=
  HonestPathTrace.fill (HonestLinkedTrace.innerT g)
    (HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path) g.path

theorem path_readT (c : Fin 29) (b : Fin 1024) (hb : 57 ≤ b.val/16) :
    traceT g c b = pathSeedT g c b := by
  rw [late_readT _ _ _ hb]
  exact HonestMembershipTrace.preserves_late _ _ _ _ _ _ hb

theorem current_readT (i : Fin 24) (j : Fin 8) :
    traceT g ⟨1+j.val, by omega⟩ (pathBaseRow i) =
      merkleRootAux (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i.val j := by
  rw [path_readT _ _ _ (pathBaseRow_mem i).1]
  exact HonestPathReadback.current _ _ _ i j

/-- The side row of level i: (left, right) ordered by the witness's direction bit. -/
theorem sides_readT (i : Fin 24) (j : Fin 16) :
    traceT g (j.castAdd 13) (succRow (pathBaseRow i)) =
      if h : j.val < 8 then
        (if (g.path i).1 then (g.path i).2 ⟨j.val,h⟩
         else HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i ⟨j.val,h⟩)
      else (if (g.path i).1 then
          HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i ⟨j.val-8, by omega⟩
        else (g.path i).2 ⟨j.val-8, by omega⟩) := by
  have hb : 57 ≤ (succRow (pathBaseRow i)).val/16 := by
    dsimp [succRow, pathBaseRow]; omega
  rw [path_readT _ _ _ hb]
  exact HonestPathReadback.sides _ _ _ i j

theorem late_pairT (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    traceT g c b = HonestLinkedTrace.traceT g c b :=
  late_readT _ _ _ (by omega)

/-- Occupancy on the placed trace; the output pair's expected-1 equation needs the change sentinel. -/
theorem occupancy_holdsT (hc : HonestSpend.changeF g.d g.f g.v 7 ≠ 0) :
    Holds occupancyFamily (HonestSpend.statementT g) (traceT g) := by
  have h := (occupancy_holds_iff _ _).mp (HonestLinkedTrace.occupancy_holdsT g hc)
  have e7 : ∀ c, traceT g c 1017 = HonestLinkedTrace.traceT g c 1017 :=
    fun c => late_pairT g c 1017 (by decide)
  have e8 : ∀ c, traceT g c 1018 = HonestLinkedTrace.traceT g c 1018 :=
    fun c => late_pairT g c 1018 (by decide)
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

theorem input_firstT : AppendNode.left (traceT g) 4 = g.pair.firstCommitment := by
  have h := membership_readT g 4 (Or.inl (by decide)) 12
  have he : AppendNode.left (traceT g) 4 = AppendNode.left (HonestLinkedTrace.traceT g) 4 := by
    funext i
    exact congrFun h ⟨i.val, by omega⟩
  exact he.trans (HonestLinkedTrace.input_firstT g)

/-- The placed trace's input pair is the witness's pair leaf. -/
theorem chosen_pairT : InputPair.leaf (traceT g) = g.pair := by
  have e7 : ∀ c, traceT g c 1017 = HonestLinkedTrace.traceT g c 1017 :=
    fun c => late_pairT g c 1017 (by decide)
  have hl := HonestLinkedTrace.chosen_pairT g
  unfold InputPair.leaf at hl ⊢
  rw [input_firstT]
  simp only [e7]
  rw [← hl, HonestLinkedTrace.input_firstT]

/-- Every membership node's left absorption equals its actual path-side row, either direction. -/
theorem path_leftT (i : Fin 24) (j : Fin 8) :
    traceT g (j.castAdd 21) (succRow (pathBaseRow i)) =
      AppendNode.left (traceT g) (nodeBlock i) j := by
  have hn := nodeBlock_node i
  have hm := membership_readT g (nodeBlock i) (by
    unfold ScheduleNode at hn
    rcases hn with h | h
    · exact Or.inl h
    · have hi := i.isLt
      unfold nodeBlock
      split_ifs <;> simp_all <;> omega) 12
  have ha := congrFun (HonestNodeTrace.absorption_read (HonestSpend.statementT g) (pathSeedT g)
    (HonestMembershipTrace.left (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (nodeBlock i) hn) ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at ha
  have he := (congrFun hm ⟨j.val, by omega⟩).trans ha
  have hs := sides_readT g i ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at hs
  change traceT g (j.castAdd 21) (succRow (pathBaseRow i)) =
    poseidonState (traceT g) (nodeBlock i) 12 ⟨j.val, by omega⟩
  rw [he]
  change traceT g (j.castAdd 21) (succRow (pathBaseRow i)) = _ at hs
  rw [hs]
  simp only [HonestMembershipTrace.left, HonestMembershipTrace.level_nodeBlock]
  split_ifs <;> rfl

/-- The right-side copy includes the registry's lane-seven inverse tweak; either direction. -/
theorem path_rightT (i : Fin 24) (j : Fin 8) :
    traceT g ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) =
      AppendNode.right (traceT g) (nodeBlock i) j := by
  have hb : (4 ≤ (nodeBlock i).val ∧ (nodeBlock i).val < 25) ∨ 54 ≤ (nodeBlock i).val := by
    unfold nodeBlock
    split_ifs <;> dsimp <;> omega
  have hm := membership_readT g (nodeBlock i) hb 0
  have hi := HonestNodeTrace.initial_read (HonestSpend.statementT g) (pathSeedT g)
    (HonestMembershipTrace.left (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
    (nodeBlock i) (nodeBlock_node i)
  have he := congrFun (hm.trans hi) ⟨8+j.val, by omega⟩
  have hu := HonestDigestBindings.initial_untweak
    (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path (nodeBlock i)) j
  have hs := sides_readT g i ⟨8+j.val, by omega⟩
  rw [dite_eq_right (show ¬ (8+j.val < 8) by omega)] at hs
  change traceT g ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) =
    poseidonState (traceT g) (nodeBlock i) 0 ⟨8+j.val, by omega⟩ +
      (if j.val = 7 then (1051521018 : K) else 0)
  change traceT g ⟨8+j.val, by omega⟩ (succRow (pathBaseRow i)) = _ at hs
  rw [he, hu, hs]
  have hj : (⟨8+j.val-8, by omega⟩ : Fin 8) = j := Fin.ext (by simp)
  simp only [hj, HonestMembershipTrace.right, HonestMembershipTrace.level_nodeBlock]
  split_ifs <;> rfl

/-- All 23 nonfinal node outputs feed the next path's current digest. -/
theorem path_outputT (i : Fin 23) (j : Fin 8) :
    traceT g (j.castAdd 21) (poseidonBlockRow (nodeBlock i.castSucc) 11) =
      traceT g ⟨1+j.val, by omega⟩ (pathBaseRow i.succ) := by
  have hb : (4 ≤ (nodeBlock i.castSucc).val ∧ (nodeBlock i.castSucc).val < 25) ∨
      54 ≤ (nodeBlock i.castSucc).val := by
    simp only [nodeBlock, Fin.val_castSucc]
    split_ifs <;> dsimp <;> omega
  have hm := membership_readT g (nodeBlock i.castSucc) hb 11
  have ho := HonestMembershipTrace.node_output (HonestSpend.statementT g)
    (HonestLinkedTrace.innerT g) (HonestSpend.inputCommitmentF g.d g.f g.v) g.path i.castSucc
  have h := congrFun ((congrArg digestOf hm).trans ho) j
  exact h.trans (current_readT g i.succ j).symm

/-- The chosen note commitment is the carried leaf at the first path row. -/
theorem input_leaf_copyT (j : Fin 8) :
    traceT g (j.castAdd 21) 59 = traceT g ⟨1+j.val, by omega⟩ 913 := by
  have h := congrFun ((congrArg digestOf (input_readT g 2 11)).trans
    (HonestHashChain.note_output (HonestSpend.statementT g) _ _ _ _)) j
  exact h.trans (current_readT g 0 j).symm

theorem append_leftT (i : Fin 20) :
    AppendNode.left (traceT g) ⟨34+i.val, by omega⟩ =
      AppendNode.left (HonestAppendTrace.traceT g (HonestLinkedTrace.traceT g)) ⟨34+i.val, by omega⟩ := by
  have hc := append_readT g ⟨34+i.val, by omega⟩ (by change 33 ≤ 34+i.val ∧ 34+i.val < 54; omega) 12
  funext j
  exact congrFun hc ⟨j.val, by omega⟩

theorem append_rightT (i : Fin 20) :
    AppendNode.right (traceT g) ⟨34+i.val, by omega⟩ =
      AppendNode.right (HonestAppendTrace.traceT g (HonestLinkedTrace.traceT g)) ⟨34+i.val, by omega⟩ := by
  have hc := append_readT g ⟨34+i.val, by omega⟩ (by change 33 ≤ 34+i.val ∧ 34+i.val < 54; omega) 0
  funext j
  change poseidonState (traceT g) _ 0 _ + _ = poseidonState _ _ 0 _ + _
  rw [hc]

theorem append_outputT (i : Fin 20) :
    digestOf (poseidonState (traceT g) ⟨33+i.val, by omega⟩ 11) =
      digestOf (poseidonState (HonestAppendTrace.traceT g (HonestLinkedTrace.traceT g))
        ⟨33+i.val, by omega⟩ 11) := by
  rw [append_readT g ⟨33+i.val, by omega⟩ (by change 33 ≤ 33+i.val ∧ 33+i.val < 54; omega) 11]

/-- Zero index bit: the append output is copied to the next node's left input. -/
theorem append_copy_zeroT (i : Fin 20) (hz : digestBitZero (HonestSpend.statementT g) i) :
    digestOf (poseidonState (traceT g) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (traceT g) ⟨34+i.val, by omega⟩ := by
  rw [append_outputT, append_leftT]
  exact HonestAppendTrace.output_copy_zeroT g _ i hz

/-- One index bit: the append output is copied to the next node's right input. -/
theorem append_copy_oneT (i : Fin 20) (hz : ¬ digestBitZero (HonestSpend.statementT g) i) :
    digestOf (poseidonState (traceT g) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.right (traceT g) ⟨34+i.val, by omega⟩ := by
  rw [append_outputT, append_rightT]
  exact HonestAppendTrace.output_copy_oneT g _ i hz


/-- Block 33's left input on the placed trace is the recipient commitment. -/
theorem append_left33T : AppendNode.left (traceT g) 33 = HonestSpend.recipientT g := by
  have hc := append_readT g 33 (by decide) 12
  have he : AppendNode.left (traceT g) 33 =
      AppendNode.left (HonestAppendTrace.traceT g (HonestLinkedTrace.traceT g)) 33 := by
    funext j
    exact congrFun hc ⟨j.val, by omega⟩
  exact he.trans (HonestAppendTrace.left_read33T g _)

/-- Block 33's right input on the placed trace is the change commitment. -/
theorem append_right33T : AppendNode.right (traceT g) 33 = HonestSpend.changeF g.d g.f g.v := by
  have hc := append_readT g 33 (by decide) 0
  have he : AppendNode.right (traceT g) 33 =
      AppendNode.right (HonestAppendTrace.traceT g (HonestLinkedTrace.traceT g)) 33 := by
    funext j
    change poseidonState (traceT g) _ 0 _ + _ = poseidonState _ _ 0 _ + _
    rw [hc]
  exact he.trans (HonestAppendTrace.right_read33T g _)

/-- Row 1018 columns 2..9 on the placed trace are the change commitment. -/
theorem out_commitmentT (lane : Fin 8) :
    traceT g ⟨2+lane.val, by omega⟩ 1018 = HonestSpend.changeF g.d g.f g.v lane :=
  (late_pairT g _ 1018 (by decide)).trans (HonestLinkedTrace.out_commitmentT g lane)

end transfer

#print axioms occupancy_holdsT
#print axioms input_firstT
#print axioms chosen_pairT
#print axioms path_leftT
#print axioms path_rightT
#print axioms path_outputT
#print axioms input_leaf_copyT
#print axioms append_copy_zeroT
#print axioms append_copy_oneT
#print axioms append_left33T
#print axioms append_right33T
#print axioms out_commitmentT
end AspisRefine.HonestPlacedCopies
