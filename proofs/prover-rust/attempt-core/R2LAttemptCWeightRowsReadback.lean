import R2LAttemptCWeightRowReadback

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Full coefficient traversal with an inverse-row indexed history. Since S2
is a permutation, each physical row is written once and no row is omitted. -/
theorem weight_rows_model_readback (platform : I1.PlatformWord64)
    (w : weights.Weights) (last : Usize) (values : Nat → Nat → aspis_core.field.QM31)
    (lower : 1 ≤ last.val) (upper : last.val ≤ 29)
    (rawValues : ∀ j : Usize,j.val<1024 → ∀ k : Usize,1 ≤ k.val → k.val<last.val →
      weights.Weights.raw w k j=ok (values j.val k.val) ∧ CanonQM31 (values j.val k.val))
    (fuel : Nat) (j : Usize) (raw : GuardRaw)
    (bound : j.val ≤ 1024) (budget : 1024 ≤ j.val+fuel)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, indexedModel 1024 (fun k : Usize => k.val)
      (fun k => Usize.wrapping_add k 1#usize) (weightRowAction w last) fuel raw j=ok out ∧
      (∀ r,r<1024 → ∀ k,k<112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r,r<1024 → ∀ k,k<112 → (out[r]!)[k]! =
        if j.val ≤ PVSim.Guard.inverseRow r ∧ k<4*(last.val-1)
        then weightLimb (values (PVSim.Guard.inverseRow r) (k/4+1)) (k%4) else (raw[r]!)[k]!) := by
  induction fuel generalizing j raw with
  | zero =>
    refine ⟨raw,rfl,canonical,?_⟩
    intro r hr k hk
    have ib := inverseRow_bound r
    have outside : ¬(j.val ≤ PVSim.Guard.inverseRow r ∧ k<4*(last.val-1)) := by omega
    rw [if_neg outside]
  | succ fuel ih =>
    by_cases entered : j.val<1024
    · obtain ⟨raw1,step,co1,frame⟩ := weight_row_action_readback platform w j last
        (values j.val) entered lower upper (rawValues j entered) raw canonical
      have next := indexed_usize_progress platform 1024 (by decide) j entered
      obtain ⟨out,tail,co,post⟩ := ih (Usize.wrapping_add j 1#usize) raw1
        (by rw [next];omega) (by rw [next];omega) co1
      refine ⟨out,?_,co,?_⟩
      · simp only [indexedModel,entered,ite_true,step,bind_ok,tail]
      · intro r hr k hk
        rw [post r hr k hk,next]
        by_cases later : j.val+1 ≤ PVSim.Guard.inverseRow r ∧ k<4*(last.val-1)
        · have all : j.val ≤ PVSim.Guard.inverseRow r ∧ k<4*(last.val-1) := by omega
          rw [if_pos later,if_pos all]
        · rw [if_neg later,frame r hr k hk]
          by_cases current : PVSim.Guard.inverseRow r=j.val ∧ k<4*(last.val-1)
          · have all : j.val ≤ PVSim.Guard.inverseRow r ∧ k<4*(last.val-1) := by omega
            rw [if_pos current,if_pos all,current.1]
          · have outside : ¬(j.val ≤ PVSim.Guard.inverseRow r ∧ k<4*(last.val-1)) := by omega
            rw [if_neg current,if_neg outside]
    · refine ⟨raw,?_,canonical,?_⟩
      · simp only [indexedModel,entered,ite_false]
      · intro r hr k hk
        have ib := inverseRow_bound r
        have outside : ¬(j.val ≤ PVSim.Guard.inverseRow r ∧ k<4*(last.val-1)) := by omega
        rw [if_neg outside]

/-- The exact emitted whole weight-column builder, with all physical cells
read back and canonicality preserved. No builder-return premise is retained. -/
theorem weight_columns_readback (platform : I1.PlatformWord64)
    (w : weights.Weights) (last : Usize) (values : Nat → Nat → aspis_core.field.QM31)
    (lower : 1 ≤ last.val) (upper : last.val ≤ 29)
    (rawValues : ∀ j : Usize,j.val<1024 → ∀ k : Usize,1 ≤ k.val → k.val<last.val →
      weights.Weights.raw w k j=ok (values j.val k.val) ∧ CanonQM31 (values j.val k.val))
    (raw : GuardRaw) (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, prover.guard_weight_columns raw w last=ok out ∧
      (∀ r,r<1024 → ∀ k,k<112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r,r<1024 → ∀ k,k<112 → (out[r]!)[k]! =
        if k<4*(last.val-1)
        then weightLimb (values (PVSim.Guard.inverseRow r) (k/4+1)) (k%4) else (raw[r]!)[k]!) := by
  obtain ⟨out,success,co,post⟩ := weight_rows_model_readback platform w last values lower upper
    rawValues 1024 0#usize raw (by decide) (by decide) canonical
  refine ⟨out,?_,co,?_⟩
  · rw [guard_weight_columns_spec platform]
    exact success
  · intro r hr k hk
    simpa only [show (0#usize).val=0 from rfl,Nat.zero_le,true_and] using post r hr k hk

#print axioms weight_rows_model_readback
#print axioms weight_columns_readback
end PTOP.R2L.C
end
