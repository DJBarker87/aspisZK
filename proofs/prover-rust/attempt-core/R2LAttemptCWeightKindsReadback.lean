import R2LAttemptCWeightCanonical

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Pure four-limb block arithmetic, checked over arbitrary natural numbers. -/
theorem weight_block_coordinates (kind k : Nat) (positive : 1 ≤ kind)
    (inside : 4*(kind-1) ≤ k ∧ k<4*(kind-1)+4) :
    k/4+1=kind ∧ k-4*(kind-1)=k%4 := by
  omega

/-- Symbolic native kind traversal. Every installed limb is read back, and all
other cells retain their input. The raw-function equations remain explicit
leaf premises here; the early-weight constructor supplies them separately. -/
theorem weight_kinds_model_readback (platform : I1.PlatformWord64)
    (w : weights.Weights) (j last : Usize) (values : Nat → aspis_core.field.QM31)
    (upper : last.val ≤ 29)
    (raw : ∀ k : Usize,1 ≤ k.val → k.val<last.val →
      weights.Weights.raw w k j=ok (values k.val) ∧ CanonQM31 (values k.val))
    (fuel : Nat) (kind : Usize) (column : WeightColumn)
    (lower : 1 ≤ kind.val) (order : kind.val ≤ last.val)
    (budget : last.val ≤ kind.val+fuel)
    (cc : ∀ k,k<112 → CanonM31 column[k]!) :
    ∃ out, indexedModel last.val (fun k : Usize => k.val)
      (fun k => Usize.wrapping_add k 1#usize) (weightKindAction w j) fuel column kind=ok out ∧
      (∀ k,k<112 → CanonM31 out[k]!) ∧
      (∀ k,k<112 → out[k]! =
        if 4*(kind.val-1) ≤ k ∧ k<4*(last.val-1)
        then weightLimb (values (k/4+1)) (k%4) else column[k]!) := by
  induction fuel generalizing kind column with
  | zero =>
    refine ⟨column,rfl,cc,?_⟩
    intro k hk
    have outside : ¬(4*(kind.val-1) ≤ k ∧ k<4*(last.val-1)) := by omega
    rw [if_neg outside]
  | succ fuel ih =>
    by_cases entered : kind.val<last.val
    · obtain ⟨hr,cv⟩ := raw kind lower entered
      obtain ⟨column1,step,cc1,frame⟩ := weight_kind_action_readback platform w j kind column
        (values kind.val) lower (by omega) hr cv cc
      have next := usize_successor_below kind last entered
      obtain ⟨out,tail,co,post⟩ := ih (Usize.wrapping_add kind 1#usize) column1
        (by rw [next];omega) (by rw [next];omega) (by rw [next];omega) cc1
      refine ⟨out,?_,co,?_⟩
      · simp only [indexedModel,entered,ite_true,step,bind_ok,tail]
      · intro k hk
        rw [post k hk]
        simp only [next,Nat.add_sub_cancel]
        by_cases later : 4*kind.val ≤ k ∧ k<4*(last.val-1)
        · have all : 4*(kind.val-1) ≤ k ∧ k<4*(last.val-1) := by omega
          rw [if_pos later,if_pos all]
        · rw [if_neg later,frame k hk]
          by_cases current : 4*(kind.val-1) ≤ k ∧ k<4*(kind.val-1)+4
          · have all : 4*(kind.val-1) ≤ k ∧ k<4*(last.val-1) := by omega
            obtain ⟨block,limb⟩ := weight_block_coordinates kind.val k lower current
            rw [if_pos current,if_pos all,block,limb]
          · have outside : ¬(4*(kind.val-1) ≤ k ∧ k<4*(last.val-1)) := by omega
            rw [if_neg current,if_neg outside]
    · have same : kind.val=last.val := by omega
      refine ⟨column,?_,cc,?_⟩
      · simp only [indexedModel,entered,ite_false]
      · intro k hk
        have outside : ¬(4*(kind.val-1) ≤ k ∧ k<4*(last.val-1)) := by omega
        rw [if_neg outside]

/-- Full exact emitted inner loop at its actual initial kind one. -/
theorem weight_kinds_readback (platform : I1.PlatformWord64)
    (w : weights.Weights) (j last : Usize) (values : Nat → aspis_core.field.QM31)
    (lower : 1 ≤ last.val) (upper : last.val ≤ 29)
    (raw : ∀ k : Usize,1 ≤ k.val → k.val<last.val →
      weights.Weights.raw w k j=ok (values k.val) ∧ CanonQM31 (values k.val))
    (column : WeightColumn) (cc : ∀ k,k<112 → CanonM31 column[k]!) :
    ∃ out, prover.guard_weight_columns_loop0_loop0 w last j column 1#usize=ok out ∧
      (∀ k,k<112 → CanonM31 out[k]!) ∧
      (∀ k,k<112 → out[k]! = if k<4*(last.val-1)
        then weightLimb (values (k/4+1)) (k%4) else column[k]!) := by
  obtain ⟨out,success,co,post⟩ := weight_kinds_model_readback platform w j last values upper raw
    (last.val-1) 1#usize column (by decide) lower (by change last.val ≤ 1+(last.val-1);omega) cc
  refine ⟨out,?_,co,?_⟩
  · rw [guard_weight_kinds_spec]
    exact success
  · intro k hk
    simpa only [show (1#usize).val=1 from rfl,Nat.sub_self,Nat.mul_zero,Nat.zero_le,true_and] using post k hk

#print axioms weight_block_coordinates
#print axioms weight_kinds_model_readback
#print axioms weight_kinds_readback
end PTOP.R2L.C
end
