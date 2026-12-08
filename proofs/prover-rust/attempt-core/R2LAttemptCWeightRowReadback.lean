import R2LAttemptCWeightKindsReadback
import SourceRow

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Bounded inverse transport of the actual five-digit S2 row permutation. -/
theorem weight_row_inverse_iff (j r : Nat) (hj : j<1024) (hr : r<1024) :
    r=rowPerm j ↔ PVSim.Guard.inverseRow r=j := by
  constructor
  · intro h
    rw [h,inverse_rowPerm j hj]
  · intro h
    rw [←h,rowPerm_inverse r hr]

theorem weight_raw_set_readback (raw : GuardRaw) (row : Usize) (column : WeightColumn)
    (r : Nat) (hr : r<1024) :
    (raw.set row column)[r]! = if r=row.val then column else raw[r]! := by
  by_cases same : r=row.val
  · rw [if_pos same]
    exact Array.getElem!_Nat_set_eq raw row r column ⟨same.symm,by
      simpa only [Array.length,Array.property,show (1024#usize).val=1024 from rfl] using hr⟩
  · rw [if_neg same]
    exact Array.getElem!_Nat_set_ne raw row r column (Ne.symm same)

/-- One entire native coefficient-row write, including the actual S2
permutation, all four-limb kind writes, and the frame on every other cell. -/
theorem weight_row_action_readback (platform : I1.PlatformWord64)
    (w : weights.Weights) (j last : Usize) (values : Nat → aspis_core.field.QM31)
    (hj : j.val<1024) (lower : 1 ≤ last.val) (upper : last.val ≤ 29)
    (rawValues : ∀ k : Usize,1 ≤ k.val → k.val<last.val →
      weights.Weights.raw w k j=ok (values k.val) ∧ CanonQM31 (values k.val))
    (raw : GuardRaw) (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) :
    ∃ out, weightRowAction w last raw j=ok out ∧
      (∀ r,r<1024 → ∀ k,k<112 → CanonM31 (out[r]!)[k]!) ∧
      (∀ r,r<1024 → ∀ k,k<112 → (out[r]!)[k]! =
        if PVSim.Guard.inverseRow r=j.val ∧ k<4*(last.val-1)
        then weightLimb (values (k/4+1)) (k%4) else (raw[r]!)[k]!) := by
  obtain ⟨row,returned,rowEq⟩ := source_row platform j
  have rowBound : row.val<1024 := by rw [rowEq];exact rowPerm_bound _
  obtain ⟨column,kinds,cc,post⟩ := weight_kinds_readback platform w j last values lower upper
    rawValues raw[row.val]! (canonical row.val rowBound)
  have kindsModel : weightKinds w last j raw[row.val]! 1#usize=ok column := by
    rw [←guard_weight_kinds_spec]
    exact kinds
  refine ⟨raw.set row column,?_,?_,?_⟩
  · simp only [weightRowAction,returned,bind_ok,I2.idx_ok29 raw row rowBound,kindsModel,
      guard_update_ok raw row column rowBound]
  · intro r hr k hk
    rw [weight_raw_set_readback raw row column r hr]
    split
    · exact cc k hk
    · exact canonical r hr k hk
  · intro r hr k hk
    rw [weight_raw_set_readback raw row column r hr]
    have inverse : r=row.val ↔ PVSim.Guard.inverseRow r=j.val := by
      rw [rowEq]
      exact weight_row_inverse_iff j.val r hj hr
    by_cases same : r=row.val
    · rw [if_pos same]
      have selected : PVSim.Guard.inverseRow row.val=j.val := by
        rw [rowEq]
        exact inverse_rowPerm j.val hj
      simpa only [same,selected,true_and] using post k hk
    · have other : ¬PVSim.Guard.inverseRow r=j.val := fun h => same (inverse.mpr h)
      simp only [same,other,ite_false,false_and]

#print axioms weight_row_inverse_iff
#print axioms weight_raw_set_readback
#print axioms weight_row_action_readback
end PTOP.R2L.C
end
