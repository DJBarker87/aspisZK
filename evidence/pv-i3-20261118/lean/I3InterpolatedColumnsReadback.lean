import I3InterpolatedFullModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem interpolated_columns_from_low (platform : I1.PlatformWord64)
    (localSelectors out : Array aspis_core.field.QM31 16#usize) (a b c : Array U32 16#usize)
    (cl : ∀ q ∈ localSelectors.val, CanonQM31 q)
    (ca : ∀ q ∈ a.val, CanonM31 q) (cb : ∀ q ∈ b.val, CanonM31 q) (cc : ∀ q ∈ c.val, CanonM31 q)
    (low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (el : ∀ i, i<16 → (low i).eval x=absQM31 localSelectors[i]!)
    (success : aspis_statement.state_only_poseidon.interpolate_three_constant_columns
      (Array.make 3#usize [localSelectors[1]!,localSelectors[9]!,localSelectors[10]!]) a b c=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, i<16 →
      absQM31 out[i]! =(interpolatedColumnPolynomial a b c low i).eval x := by
  have c1 : CanonQM31 localSelectors[1]! := by
    simpa only [Array.getElem!_Nat_eq] using
      list_get_preserves CanonQM31 localSelectors.val cl 1 (by simp [Array.property])
  have c9 : CanonQM31 localSelectors[9]! := by
    simpa only [Array.getElem!_Nat_eq] using
      list_get_preserves CanonQM31 localSelectors.val cl 9 (by simp [Array.property])
  have c10 : CanonQM31 localSelectors[10]! := by
    simpa only [Array.getElem!_Nat_eq] using
      list_get_preserves CanonQM31 localSelectors.val cl 10 (by simp [Array.property])
  have cw : ∀ q ∈ (Array.make 3#usize [localSelectors[1]!,localSelectors[9]!,localSelectors[10]!]).val, CanonQM31 q := by
    simpa only [Array.make_val,List.forall_mem_cons,List.forall_mem_singleton,List.not_mem_nil,false_implies,implies_true,and_true] using And.intro c1 (And.intro c9 c10)
  obtain ⟨co,eo⟩ := constant_columns_polynomial platform _ a b c out cw ca cb cc
    (fun i : Fin 3 => if i.val=0 then low 1 else if i.val=1 then low 9 else low 10) x (by
      intro i
      fin_cases i
      · simpa [Array.getElem!_Nat_eq] using el 1 (by decide)
      · simpa [Array.getElem!_Nat_eq] using el 9 (by decide)
      · simpa [Array.getElem!_Nat_eq] using el 10 (by decide)) success
  exact ⟨co,fun i hi => eo ⟨i,hi⟩⟩

#print axioms interpolated_columns_from_low
end I3
