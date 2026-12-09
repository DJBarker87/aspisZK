import AspisHonestSpendG
import AspisHonestDigestBindings

/-! W1 step 3: the twenty append nodes at any append index (`HonestSpend.DataG`).

Block 33 hashes the output pair (change, empty slot). Block 34 + l is the append node of level l,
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
variable (g : DataG)

def currentG (n : Nat) : Digest K :=
  AppendPath.pathPrefix (seedG g) (outputPairF g.d g.f g.v) n

def leftG (b : Fin 57) : Digest K :=
  if b.val = 33 then changeF g.d g.f g.v
  else if h : 34 ≤ b.val ∧ b.val < 54 then
    (if digestBitZero (seedG g) ⟨b.val-34, by omega⟩ then currentG g (b.val-34)
     else g.frontier ⟨b.val-34, by omega⟩)
  else currentG g (b.val-34)

def rightG (b : Fin 57) : Digest K :=
  if h : 34 ≤ b.val ∧ b.val < 54 then
    (if digestBitZero (seedG g) ⟨b.val-34, by omega⟩ then
      AppendNode.frozenEmpty (Fin.castSucc ⟨b.val-34, by omega⟩)
     else currentG g (b.val-34))
  else fun _ => 0

def traceG (A : Trace K) : Trace K :=
  HonestNodeTrace.trace (statementG g) A (leftG g) (rightG g)

theorem node34 (i : Fin 20) : ScheduleNode (⟨34+i.val, by omega⟩ : Fin 57).val := by
  change (4 ≤ 34+i.val ∧ 34+i.val < 25) ∨ (33 ≤ 34+i.val ∧ 34+i.val < 57); omega

theorem current_stepG (i : Fin 20) :
    currentG g (i.val+1) = AppendPath.step (seedG g) i (currentG g i.val) := by
  rw [currentG, AppendPath.pathPrefix, dite_eq_left i.isLt]
  rfl

theorem leftG_level (i : Fin 20) :
    leftG g ⟨34+i.val, by omega⟩ =
      if digestBitZero (seedG g) i then currentG g i.val else g.frontier i := by
  simp only [leftG, Fin.val_mk, if_neg (show 34+i.val ≠ 33 by omega),
    dite_eq_left (show 34 ≤ 34+i.val ∧ 34+i.val < 54 by omega), Nat.add_sub_cancel_left]

theorem rightG_level (i : Fin 20) :
    rightG g ⟨34+i.val, by omega⟩ =
      if digestBitZero (seedG g) i then AppendNode.frozenEmpty i.castSucc else currentG g i.val := by
  simp only [rightG, Fin.val_mk, dite_eq_left (show 34 ≤ 34+i.val ∧ 34+i.val < 54 by omega),
    Nat.add_sub_cancel_left]

/-- The actual block 33 output is the chosen output-pair hash. -/
theorem pair_outputG (A : Trace K) :
    digestOf (poseidonState (traceG g A) 33 11) = outputPairF g.d g.f g.v := by
  rw [traceG, HonestNodeTrace.output _ _ _ _ _ (by
    change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega)]
  simp only [leftG, rightG, Fin.val_ofNat, if_pos rfl,
    dite_eq_right (show ¬ (34 ≤ 33 ∧ 33 < 54) by omega)]
  rfl

/-- Each append node computes one step of the append recurrence, in both bit branches. -/
theorem level_outputG (A : Trace K) (i : Fin 20) :
    digestOf (poseidonState (traceG g A) ⟨34+i.val, by omega⟩ 11) = currentG g (i.val+1) := by
  rw [traceG, HonestNodeTrace.output _ _ _ _ _ (node34 i), current_stepG, leftG_level, rightG_level,
    AppendPath.step]
  split_ifs <;> rfl

/-- Every append endpoint, including the carry, has one recurrence. -/
theorem prefix_outputG (A : Trace K) (i : Fin 21) :
    digestOf (poseidonState (traceG g A) ⟨33+i.val, by omega⟩ 11) = currentG g i.val := by
  by_cases hz : i.val = 0
  · have he : i = 0 := Fin.ext hz
    subst i
    exact pair_outputG g A
  · have h := level_outputG g A ⟨i.val-1, by omega⟩
    have he : 34+(i.val-1) = 33+i.val := by omega
    have hn : i.val-1+1 = i.val := by omega
    simpa only [he, hn] using h

/-- The public next-root field is the actual last append output. -/
theorem next_rootG (A : Trace K) (i : Fin 8) :
    traceG g A (i.castAdd 21) 859 = (statementG g).nextRoot i := by
  exact congrFun (prefix_outputG g A 20) i

/-- The carry output at the index's own carry level. -/
theorem carry_outputG (A : Trace K) (hc : digestCarry g.index < 20) :
    digestOf (poseidonState (traceG g A) ⟨33+digestCarry g.index, by omega⟩ 11) =
      (statementG g).nextFrontier ⟨digestCarry g.index, hc⟩ := by
  have h := prefix_outputG g A ⟨digestCarry g.index, by omega⟩
  rw [h]
  change currentG g (digestCarry g.index) =
    (if digestCarry g.index = digestCarry g.index then currentG g (digestCarry g.index) else _)
  rw [if_pos rfl]

/-- The left input of an append node, read from its absorption row. -/
theorem left_readG (A : Trace K) (i : Fin 20) :
    AppendNode.left (traceG g A) ⟨34+i.val, by omega⟩ = leftG g ⟨34+i.val, by omega⟩ := by
  funext j
  have h := congrFun (HonestNodeTrace.absorption_read (statementG g) A (leftG g) (rightG g)
    ⟨34+i.val, by omega⟩ (node34 i)) ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at h
  exact h

/-- The right input of an append node, read from its capacity half with the inverse tweak. -/
theorem right_readG (A : Trace K) (i : Fin 20) :
    AppendNode.right (traceG g A) ⟨34+i.val, by omega⟩ = rightG g ⟨34+i.val, by omega⟩ := by
  funext j
  have hi := congrFun (HonestNodeTrace.initial_read (statementG g) A (leftG g) (rightG g)
    ⟨34+i.val, by omega⟩ (node34 i)) ⟨8+j.val, by omega⟩
  change poseidonState (traceG g A) ⟨34+i.val, by omega⟩ 0 ⟨8+j.val, by omega⟩ +
    (if j.val = 7 then (1051521018 : K) else 0) = _
  change poseidonState (traceG g A) ⟨34+i.val, by omega⟩ 0 ⟨8+j.val, by omega⟩ = _ at hi
  rw [hi]
  exact HonestDigestBindings.initial_untweak _ j

/-- Bit zero: the previous output is the next node's left input. -/
theorem output_copy_zeroG (A : Trace K) (i : Fin 20) (hz : digestBitZero (seedG g) i) :
    digestOf (poseidonState (traceG g A) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (traceG g A) ⟨34+i.val, by omega⟩ := by
  have hp := prefix_outputG g A i.castSucc
  simp only [Fin.val_castSucc] at hp
  rw [hp, left_readG, leftG_level, if_pos hz]

/-- Bit one: the previous output is the next node's right input. -/
theorem output_copy_oneG (A : Trace K) (i : Fin 20) (hz : ¬ digestBitZero (seedG g) i) :
    digestOf (poseidonState (traceG g A) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.right (traceG g A) ⟨34+i.val, by omega⟩ := by
  have hp := prefix_outputG g A i.castSucc
  simp only [Fin.val_castSucc] at hp
  rw [hp, right_readG, rightG_level, if_neg hz]

/-- Bit one: the left input is the snapshot frontier cell of that level. -/
theorem frontier_leftG (A : Trace K) (i : Fin 20) (hz : ¬ digestBitZero (seedG g) i) :
    AppendNode.left (traceG g A) ⟨34+i.val, by omega⟩ = g.frontier i := by
  rw [left_readG, leftG_level, if_neg hz]

/-- Bit zero: the right input is the frozen empty root of that level. -/
theorem empty_rightG (A : Trace K) (i : Fin 20) (hz : digestBitZero (seedG g) i) :
    AppendNode.right (traceG g A) ⟨34+i.val, by omega⟩ = AppendNode.frozenEmpty i.castSucc := by
  rw [right_readG, rightG_level, if_pos hz]

end general

#print axioms current_stepG
#print axioms pair_outputG
#print axioms level_outputG
#print axioms prefix_outputG
#print axioms next_rootG
#print axioms carry_outputG
#print axioms left_readG
#print axioms right_readG
#print axioms output_copy_zeroG
#print axioms output_copy_oneG
#print axioms frontier_leftG
#print axioms empty_rightG
end AspisRefine.HonestAppendTrace
