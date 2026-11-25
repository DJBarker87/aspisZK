import I3StdMapAddSum
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem list_property_from_indices {T : Type} [Inhabited T] (P : T → Prop) (xs : List T)
    (hp : ∀ i, i<xs.length → P xs[i]!) : ∀ q ∈ xs, P q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp 0 (by simp)
    · apply ih (fun i hi => hp (i+1) (by simp only [List.length_cons]; omega)) q hq

theorem array_property_from_indices {T : Type} [Inhabited T] (P : T → Prop) {n : Usize}
    (a : Array T n) (hp : ∀ i, i<n.val → P a[i]!) : ∀ q ∈ a.val, P q := by
  apply list_property_from_indices P a.val
  intro i hi
  simpa only [Array.getElem!_Nat_eq] using hp i (by rw [a.property] at hi; exact hi)

theorem mapped_add_sum_polynomial (row : StdArrayMapAddSum19)
    (input output : FourQ) (sum : aspis_core.field.QM31)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (cs : CanonQM31 sum)
    (p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<4 → (p i).eval x=absQM31 input[i]!) (es : s.eval x=absQM31 sum)
    (mapped : core.array.Array.map
      aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 input sum=ok output) :
    (∀ q ∈ output.val, CanonQM31 q) ∧ ∀ j : Fin 4,
      absQM31 output[j.val]! =(p j.val+s).eval x := by
  have pointwise : ∀ j : Fin 4, CanonQM31 output[j.val]! ∧ absQM31 output[j.val]! =(p j.val+s).eval x := by
    intro j
    have cij : CanonQM31 input[j.val]! := by
      simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 input.val ci j.val (by rw [input.property]; exact j.isLt)
    obtain ⟨co,eo⟩ := returned_total (qm31_add_refines input[j.val]! sum cij cs) (row input sum output mapped j)
    exact ⟨co,by rw [eo,Polynomial.eval_add,ep j.val j.isLt,es]⟩
  refine ⟨array_property_from_indices CanonQM31 output (fun i hi => (pointwise ⟨i,hi⟩).1),fun j => (pointwise j).2⟩

#print axioms list_property_from_indices
#print axioms array_property_from_indices
#print axioms mapped_add_sum_polynomial
end I3
