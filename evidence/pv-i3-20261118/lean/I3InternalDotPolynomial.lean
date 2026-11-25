import I3InternalMapCanonical
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

theorem internal_dot_polynomial (platform : I1.PlatformWord64)
    (localSelectors : SixteenQ) (weights : SevenQ) (values : SevenM) (out : aspis_core.field.QM31)
    (cl : ∀ q ∈ localSelectors.val, CanonQM31 q) (parity : Nat) (hp : parity ≤ 1)
    (ew : ∀ k : Fin 7, weights[k.val]! = localSelectors[k.val+2]!)
    (ev : ∀ k : Fin 7, values[k.val]! = aspis_statement.poseidon2.INTERNAL[2*k.val+parity]!)
    (low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (el : ∀ i, i < 16 → (low i).eval x=absQM31 localSelectors[i]!)
    (success : aspis_core.field.qm31_m31_dot weights.to_slice values.to_slice=ok out) :
    CanonQM31 out ∧ absQM31 out=(internalConstantPolynomial low parity).eval x := by
  have cw : ∀ q ∈ weights.val, CanonQM31 q := by
    apply array_all_from_read weights CanonQM31
    intro k
    change Fin 7 at k
    rw [ew k]
    have hk := k.isLt
    simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 localSelectors.val cl (k.val+2)
      (by simp only [Array.property,show (16#usize).val=16 from rfl]; omega)
  have cv : ∀ m ∈ values.val, CanonM31 m := by
    apply array_all_from_read values CanonM31
    intro k
    change Fin 7 at k
    rw [ev k]
    exact internal_table_cell_canonical k parity hp
  obtain ⟨co,eo⟩ := qm31_dot_seven platform weights.to_slice values.to_slice out (by simpa only [Array.to_slice,Slice.from_val] using cw) (by simpa only [Array.to_slice,Slice.from_val] using cv)
    (by simp [Array.to_slice,Array.property,Slice.from_val])
    (by simp [Array.to_slice,Array.property,Slice.from_val]) success
  refine ⟨co,?_⟩
  rw [eo]
  unfold dotFieldSum internalConstantPolynomial
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt := Finset.mem_range.mp hk
  have ew' := ew ⟨k,hklt⟩
  have ev' := ev ⟨k,hklt⟩
  simp only [Array.to_slice,Slice.from_val]
  have el' := el (k+2) (by omega)
  simp only [Array.getElem!_Nat_eq] at ew' ev' el' ⊢
  rw [ew',ev',el']

#print axioms internal_dot_polynomial
end I3
