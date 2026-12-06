import AspisHonestNodeTrace
import AspisHonestSpend

/-! Forward placement of the chosen output pair and twenty append nodes.
The frozen empty table stays opaque. No copy-balance, digest-binding or
acceptance hypothesis supplies the endpoints. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAppendTrace
open R0P AspisR1
abbrev K := HonestSpend.M31
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

def current (d : HonestSpend.Data) (n : Nat) : Digest K :=
  AppendPath.pathPrefix (HonestSpend.seed d) (HonestSpend.outputPair d) n

def left (d : HonestSpend.Data) (b : Fin 57) : Digest K :=
  if b.val = 33 then HonestSpend.change d else current d (b.val-34)

def right (b : Fin 57) : Digest K :=
  if h : 34 ≤ b.val ∧ b.val < 54 then
    AppendNode.frozenEmpty ⟨b.val-34, by omega⟩ else fun _ => 0

def trace (d : HonestSpend.Data) (A : Trace K) : Trace K :=
  HonestNodeTrace.trace (HonestSpend.statement d) A (left d) right

theorem bit_zero (d : HonestSpend.Data) (i : Fin 20) :
    digestBitZero (HonestSpend.seed d) i := by
  simp [digestBitZero, HonestSpend.seed]

theorem current_step (d : HonestSpend.Data) (i : Fin 20) :
    current d (i.val+1) = nodeCompress (current d i.val) (AppendNode.frozenEmpty i.castSucc) := by
  rw [current, AppendPath.pathPrefix, dite_eq_left i.isLt, AppendPath.step,
    if_pos (bit_zero d i)]
  rfl

/-- The actual block 33 output is the chosen output-pair hash. -/
theorem pair_output (d : HonestSpend.Data) (A : Trace K) :
    digestOf (poseidonState (trace d A) 33 11) = HonestSpend.outputPair d := by
  rw [trace, HonestNodeTrace.output _ _ _ _ _ (by
    change (4 ≤ 33 ∧ 33 < 25) ∨ (33 ≤ 33 ∧ 33 < 57); omega)]
  simp only [left, Fin.val_ofNat, if_pos rfl, right,
    dite_eq_right (show ¬ (34 ≤ 33 ∧ 33 < 54) by omega)]
  rfl

theorem level_output (d : HonestSpend.Data) (A : Trace K) (i : Fin 20) :
    digestOf (poseidonState (trace d A) ⟨34+i.val, by omega⟩ 11) = current d (i.val+1) := by
  rw [trace, HonestNodeTrace.output _ _ _ _ _ (by
    change (4 ≤ 34+i.val ∧ 34+i.val < 25) ∨ (33 ≤ 34+i.val ∧ 34+i.val < 57); omega)]
  rw [current_step]
  congr 1
  · simp only [left, Fin.val_mk, if_neg (show 34+i.val ≠ 33 by omega)]
    congr 1
    omega
  · simp only [right, Fin.val_mk, dite_eq_left (show 34 ≤ 34+i.val ∧ 34+i.val < 54 by omega)]
    congr 1
    apply Fin.ext
    change 34+i.val-34 = i.val
    omega

/-- Every append endpoint, including the carry at zero, has one recurrence. -/
theorem prefix_output (d : HonestSpend.Data) (A : Trace K) (i : Fin 21) :
    digestOf (poseidonState (trace d A) ⟨33+i.val, by omega⟩ 11) = current d i.val := by
  by_cases hz : i.val = 0
  · have he : i = 0 := Fin.ext hz
    subst i
    exact pair_output d A
  · have h := level_output d A ⟨i.val-1, by omega⟩
    have he : 34+(i.val-1) = 33+i.val := by omega
    have hn : i.val-1+1 = i.val := by omega
    simpa only [he, hn] using h

/-- The public next-root field is the actual last append output. -/
theorem next_root (d : HonestSpend.Data) (A : Trace K) (i : Fin 8) :
    trace d A (i.castAdd 21) 859 = (HonestSpend.statement d).nextRoot i := by
  exact congrFun (prefix_output d A 20) i

/-- The actual carry row at the chosen index zero. -/
theorem carry (d : HonestSpend.Data) (A : Trace K) (i : Fin 8) :
    trace d A (i.castAdd 21) 539 = (HonestSpend.statement d).nextFrontier 0 i := by
  have h := congrFun (pair_output d A) i
  have hz : digestCarry 0 = 0 := by
    unfold digestCarry
    rw [digestTrailingOnes, ite_eq_left (show 0 &&& 1 = 0 from rfl)]
  simp only [HonestSpend.statement, HonestAppend.finish, HonestSpend.seed, hz,
    Fin.val_zero, ite_eq_left rfl, AppendPath.pathPrefix]
  exact h

/-- Consecutive append outputs are copied to the next node's left input. -/
theorem output_copy (d : HonestSpend.Data) (A : Trace K) (i : Fin 20) :
    digestOf (poseidonState (trace d A) ⟨33+i.val, by omega⟩ 11) =
      AppendNode.left (trace d A) ⟨34+i.val, by omega⟩ := by
  have hp := prefix_output d A i.castSucc
  simp only [Fin.val_castSucc] at hp
  rw [hp]
  funext j
  have h := congrFun (HonestNodeTrace.absorption_read (HonestSpend.statement d) A
    (left d) right ⟨34+i.val, by omega⟩ (by
      change (4 ≤ 34+i.val ∧ 34+i.val < 25) ∨ (33 ≤ 34+i.val ∧ 34+i.val < 57); omega))
    ⟨j.val, by omega⟩
  rw [dite_eq_left j.isLt] at h
  change current d i.val j = poseidonState (trace d A) ⟨34+i.val, by omega⟩ 12 ⟨j.val, by omega⟩
  change poseidonState (trace d A) _ 12 _ = _ at h
  rw [h]
  simp only [left, Fin.val_mk, if_neg (show 34+i.val ≠ 33 by omega)]
  congr 2
  omega

#print axioms bit_zero
#print axioms current_step
#print axioms pair_output
#print axioms level_output
#print axioms prefix_output
#print axioms next_root
#print axioms carry
#print axioms output_copy
end AspisRefine.HonestAppendTrace
