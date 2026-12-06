import AspisMerkleAllLevels

/-! Exact source scan for nonempty, ordered, in-range merged indices. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
attribute [local instance] Classical.propDecidable

def suffixIndicesGood (indices : Slice U32) (start : Nat) : Prop :=
  ∀ j, start ≤ j → j < indices.val.length →
    indices.val[j-1]!.val < indices.val[j]!.val ∧ indices.val[j]!.val < 262144

theorem suffixIndicesGood_step (indices : Slice U32) (i : Nat) (active : i < indices.val.length) :
    suffixIndicesGood indices i ↔
      (indices.val[i-1]!.val < indices.val[i]!.val ∧ indices.val[i]!.val < 262144) ∧
        suffixIndicesGood indices (i+1) := by
  constructor
  · intro good
    exact ⟨good i (by omega) active, fun j hj hb => good j (by omega) hb⟩
  · rintro ⟨here,tail⟩ j hj hb
    by_cases eq : j = i
    · simpa only [eq] using here
    · exact tail j (by omega) hb

theorem leaf_limit_val :
    (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val = 262144 := by
  simp only [aspis_r1_cost_probe.multiproof.LEAF_BITS]
  decide

theorem validation_loop_unfold (indices : Slice U32) (good : Bool) (i : Usize) :
    aspis_r1_cost_probe.multiproof.well_formed_merged_loop indices good i = (do
      let flow ← aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices good i
      match flow with
      | .done out => .ok out
      | .cont (ok',i') => aspis_r1_cost_probe.multiproof.well_formed_merged_loop indices ok' i') := by
  unfold aspis_r1_cost_probe.multiproof.well_formed_merged_loop
  rw [loop]
  apply congrArg (fun k => Std.bind
    (aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices good i) k)
  funext flow
  cases flow with
  | done out => rfl
  | cont state => rcases state with ⟨ok',i'⟩; rfl

theorem validation_body_active (indices : Slice U32) (good : Bool) (i : Usize)
    (positive : 1 ≤ i.val) (active : i.val < indices.val.length) :
    aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices good i =
      .ok (.cont (decide (good = true ∧
        indices.val[i.val-1]!.val < indices.val[i.val]!.val ∧ indices.val[i.val]!.val < 262144),
        Usize.wrapping_add i 1#usize)) := by
  have sub := insertion_decrement i (by omega)
  have prev : i.val-1 < indices.val.length := by omega
  have readPrev : Slice.index_usize indices (Usize.wrapping_sub i 1#usize) =
      .ok indices.val[i.val-1]! := by
    simp [Slice.index_usize, sub, prev, getElem!_pos]
  have readHere : Slice.index_usize indices i = .ok indices.val[i.val]! := by
    simp [Slice.index_usize, active, getElem!_pos]
  unfold aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body
  cases good <;>
    by_cases order : indices.val[i.val-1]!.val < indices.val[i.val]!.val
  all_goals
    simp only [Slice.length, Slice.len_val, UScalar.lt_equiv, active, ↓reduceIte, lift, bind_ok,
      readPrev, readHere, leaf_limit_val, order, Bool.false_eq_true,
      true_and, false_and, decide_true, decide_false, Bool.false_and, Bool.true_and]

theorem validation_loop_model (fuel : Nat) (indices : Slice U32) (good : Bool) (i : Usize)
    (positive : 1 ≤ i.val) (enoughFuel : indices.val.length-i.val ≤ fuel) :
    aspis_r1_cost_probe.multiproof.well_formed_merged_loop indices good i =
      .ok (decide (good = true ∧ suffixIndicesGood indices i.val)) := by
  induction fuel generalizing good i with
  | zero =>
    have finished : ¬ i.val < indices.val.length := by omega
    rw [validation_loop_unfold]
    simp [aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body,
      UScalar.lt_equiv, Slice.length, finished, suffixIndicesGood, Bind.bind, bind_ok]
    omega
  | succ fuel ih =>
    by_cases active : i.val < indices.val.length
    · have step := read_step_no_wrap i indices.len (by simpa using active)
      rw [validation_loop_unfold, validation_body_active indices good i positive active]
      simp only [Bind.bind, bind_ok]
      rw [ih _ _ (by rw [step]; omega) (by rw [step]; omega)]
      simp only [step, decide_eq_true_eq, suffixIndicesGood_step indices i.val active]
      congr 2
      apply propext
      tauto
    · rw [validation_loop_unfold]
      simp [aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body,
        UScalar.lt_equiv, Slice.length, active, suffixIndicesGood, Bind.bind, bind_ok]
      omega

#print axioms suffixIndicesGood_step
#print axioms leaf_limit_val
#print axioms validation_loop_unfold
#print axioms validation_body_active
#print axioms validation_loop_model
end AspisRefine.Merkle
end
