import AspisHonestSpendT
import AspisHonestDigestBindings

/-! W1 for private transfers, step 3: the output pair and the twenty append nodes of a general
transfer (`HonestSpend.DataT`). Derived from AspisHonestAppendTraceG; only block 33 differs.

Block 33 hashes the transfer's output pair `two_outputs(recipient, change)`
(`pair_forest_trace.rs:331-333`, `SpendRelation.outputPair`): the recipient commitment is the
left input and the change commitment the right input (`left_read33T`, `right_read33T`). Block 34 + l is the append node of level l,
as `late_append` / the incremental tree computes it and `AppendPath.step` states it: when bit l
of `nextPairIndex` is zero the running digest is the left input and the frozen empty root of
level l the right input; when it is one the snapshot frontier cell of level l is the left input
and the running digest the right input. The frozen empty table stays opaque; no hash is
evaluated. The F version (`bit_zeroF`) covered only index 0, i.e. the first branch. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAppendTrace
open R0P AspisR1 HonestSpend
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

section general
variable (g : DataT)

def currentT (n : Nat) : Digest K :=
  AppendPath.pathPrefix (seedT g) (outputPairT g) n

def leftT (b : Fin 57) : Digest K :=
  if b.val = 33 then recipientT g
  else if h : 34 ≤ b.val ∧ b.val < 54 then
    (if digestBitZero (seedT g) ⟨b.val-34, by omega⟩ then currentT g (b.val-34)
     else g.frontier ⟨b.val-34, by omega⟩)
  else currentT g (b.val-34)

def rightT (b : Fin 57) : Digest K :=
  if b.val = 33 then changeF g.d g.f g.v
  else if h : 34 ≤ b.val ∧ b.val < 54 then
    (if digestBitZero (seedT g) ⟨b.val-34, by omega⟩ then
      AppendNode.frozenEmpty (Fin.castSucc ⟨b.val-34, by omega⟩)
     else currentT g (b.val-34))
  else fun _ => 0

def traceT (A : Trace K) : Trace K :=
  HonestNodeTrace.trace (statementT g) A (leftT g) (rightT g)

theorem node34T (i : Fin 20) : ScheduleNode (⟨34+i.val, by omega⟩ : Fin 57).val := by
  change (4 ≤ 34+i.val ∧ 34+i.val < 25) ∨ (33 ≤ 34+i.val ∧ 34+i.val < 57); omega

theorem current_stepT (i : Fin 20) :
    currentT g (i.val+1) = AppendPath.step (seedT g) i (currentT g i.val) := by
  rw [currentT, AppendPath.pathPrefix, dite_eq_left i.isLt]
  rfl

theorem leftT_level (i : Fin 20) :
    leftT g ⟨34+i.val, by omega⟩ =
      if digestBitZero (seedT g) i then currentT g i.val else g.frontier i := by
  simp only [leftT, Fin.val_mk, if_neg (show 34+i.val ≠ 33 by omega),
    dite_eq_left (show 34 ≤ 34+i.val ∧ 34+i.val < 54 by omega), Nat.add_sub_cancel_left]

theorem rightT_level (i : Fin 20) :
    rightT g ⟨34+i.val, by omega⟩ =
      if digestBitZero (seedT g) i then AppendNode.frozenEmpty i.castSucc else currentT g i.val := by
  simp only [rightT, Fin.val_mk, if_neg (show 34+i.val ≠ 33 by omega), dite_eq_left (show 34 ≤ 34+i.val ∧ 34+i.val < 54 by omega),
    Nat.add_sub_cancel_left]

/-- The actual block 33 output is the chosen output-pair hash. -/
theorem pair_outputT (A : Trace K) :
    digestOf (poseidonState (traceT g A) 33 11) = outputPairT g := by
  rw [traceT, HonestNodeTrace.output _ _ _ _ _ (by
    change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega)]
  simp only [leftT, rightT, Fin.val_ofNat, if_pos rfl]
  rfl

/-- Each append node computes one step of the append recurrence, in both bit branches. -/
theorem level_outputT (A : Trace K) (i : Fin 20) :
    digestOf (poseidonState (traceT g A) ⟨34+i.val, by omega⟩ 11) = currentT g (i.val+1) := by
  rw [traceT, HonestNodeTrace.output _ _ _ _ _ (node34T i), current_stepT, leftT_level, rightT_level,
    AppendPath.step]
  split_ifs <;> rfl

/-- Every append endpoint, including the carry, has one recurrence. -/
theorem prefix_outputT (A : Trace K) (i : Fin 21) :
    digestOf (poseidonState (traceT g A) ⟨33+i.val, by omega⟩ 11) = currentT g i.val := by
  by_cases hz : i.val = 0
  · have he : i = 0 := Fin.ext hz
    subst i
    exact pair_outputT g A
  · have h := level_outputT g A ⟨i.val-1, by omega⟩
    have he : 34+(i.val-1) = 33+i.val := by omega
    have hn : i.val-1+1 = i.val := by omega
    simpa only [he, hn] using h

/-- The public next-root field is the actual last append output. -/
theorem next_rootT (A : Trace K) (i : Fin 8) :
    traceT g A (i.castAdd 21) 859 = (statementT g).nextRoot i := by
  exact congrFun (prefix_outputT g A 20) i

/-- The carry output at the index's own carry level. -/
theorem carry_outputT (A : Trace K) (hc : digestCarry g.index < 20) :
    digestOf (poseidonState (traceT g A) ⟨33+digestCarry g.index, by omega⟩ 11) =
      (statementT g).nextFrontier ⟨digestCarry g.index, hc⟩ := by
  have h := prefix_outputT g A ⟨digestCarry g.index, by omega⟩
  rw [h]
  change currentT g (digestCarry g.index) =
    (if digestCarry g.index = digestCarry g.index then currentT g (digestCarry g.index) else _)
  rw [if_pos rfl]

/-- The left input of an append node, read from its absorption row. -/
theorem left_readT (A : Trace K) (i : Fin 20) :
    AppendNode.left (traceT g A) ⟨34+i.val, by omega⟩ = leftT g ⟨34+i.val, by omega⟩ := by
  funext j
  have h := congrFun (HonestNodeTrace.absorption_read (statementT g) A (leftT g) (rightT g)
    ⟨34+i.val, by omega⟩ (node34T i)) ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at h
  exact h

/-- The right input of an append node, read from its capacity half with the inverse tweak. -/
theorem right_readT (A : Trace K) (i : Fin 20) :
    AppendNode.right (traceT g A) ⟨34+i.val, by omega⟩ = rightT g ⟨34+i.val, by omega⟩ := by
  funext j
  have hi := congrFun (HonestNodeTrace.initial_read (statementT g) A (leftT g) (rightT g)
    ⟨34+i.val, by omega⟩ (node34T i)) ⟨8+j.val, by omega⟩
  change poseidonState (traceT g A) ⟨34+i.val, by omega⟩ 0 ⟨8+j.val, by omega⟩ +
    (if j.val = 7 then (1051521018 : K) else 0) = _
  change poseidonState (traceT g A) ⟨34+i.val, by omega⟩ 0 ⟨8+j.val, by omega⟩ = _ at hi
  rw [hi]
  exact HonestDigestBindings.initial_untweak _ j

/-- Bit zero: the previous output is the next node's left input. -/
theorem output_copy_zeroT (A : Trace K) (i : Fin 20) (hz : digestBitZero (seedT g) i) :
    digestOf (poseidonState (traceT g A) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (traceT g A) ⟨34+i.val, by omega⟩ := by
  have hp := prefix_outputT g A i.castSucc
  simp only [Fin.val_castSucc] at hp
  rw [hp, left_readT, leftT_level, if_pos hz]

/-- Bit one: the previous output is the next node's right input. -/
theorem output_copy_oneT (A : Trace K) (i : Fin 20) (hz : ¬ digestBitZero (seedT g) i) :
    digestOf (poseidonState (traceT g A) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.right (traceT g A) ⟨34+i.val, by omega⟩ := by
  have hp := prefix_outputT g A i.castSucc
  simp only [Fin.val_castSucc] at hp
  rw [hp, right_readT, rightT_level, if_neg hz]

/-- Bit one: the left input is the snapshot frontier cell of that level. -/
theorem frontier_leftT (A : Trace K) (i : Fin 20) (hz : ¬ digestBitZero (seedT g) i) :
    AppendNode.left (traceT g A) ⟨34+i.val, by omega⟩ = g.frontier i := by
  rw [left_readT, leftT_level, if_neg hz]

/-- Bit zero: the right input is the frozen empty root of that level. -/
theorem empty_rightT (A : Trace K) (i : Fin 20) (hz : digestBitZero (seedT g) i) :
    AppendNode.right (traceT g A) ⟨34+i.val, by omega⟩ = AppendNode.frozenEmpty i.castSucc := by
  rw [right_readT, rightT_level, if_pos hz]

theorem node33T : ScheduleNode (33 : Fin 57).val := by
  change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega

/-- Block 33's left input, read from its absorption row, is the recipient commitment. -/
theorem left_read33T (A : Trace K) : AppendNode.left (traceT g A) 33 = recipientT g := by
  funext j
  have h := congrFun (HonestNodeTrace.absorption_read (statementT g) A (leftT g) (rightT g)
    33 node33T) ⟨j.val, by omega⟩
  have hl : leftT g 33 = recipientT g := if_pos rfl
  rw [dite_eq_left j.isLt, hl] at h
  exact h

/-- Block 33's right input, read from its capacity half with the inverse tweak, is the change
commitment. -/
theorem right_read33T (A : Trace K) : AppendNode.right (traceT g A) 33 = changeF g.d g.f g.v := by
  funext j
  have hi := congrFun (HonestNodeTrace.initial_read (statementT g) A (leftT g) (rightT g)
    33 node33T) ⟨8+j.val, by omega⟩
  change poseidonState (traceT g A) 33 0 ⟨8+j.val, by omega⟩ +
    (if j.val = 7 then (1051521018 : K) else 0) = _
  change poseidonState (traceT g A) 33 0 ⟨8+j.val, by omega⟩ = _ at hi
  rw [hi]
  have hr : rightT g 33 = changeF g.d g.f g.v := if_pos rfl
  rw [← hr]
  exact HonestDigestBindings.initial_untweak _ j

end general

#print axioms current_stepT
#print axioms pair_outputT
#print axioms level_outputT
#print axioms prefix_outputT
#print axioms next_rootT
#print axioms carry_outputT
#print axioms left_readT
#print axioms right_readT
#print axioms output_copy_zeroT
#print axioms output_copy_oneT
#print axioms frontier_leftT
#print axioms empty_rightT
#print axioms left_read33T
#print axioms right_read33T
end AspisRefine.HonestAppendTrace
