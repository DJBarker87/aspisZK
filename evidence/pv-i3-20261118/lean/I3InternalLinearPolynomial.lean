import I3InternalLinearReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

theorem internalLinear_congr {F : Type*} [CommRing F] (p q : Nat → F) (i : Nat) (hi : i<16)
    (hp : ∀ j, j<16 → p j=q j) : internalLinear p i=internalLinear q i := by
  have ht : internalTail p=internalTail q := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hp (k+1) (by have h:=Finset.mem_range.mp hk; omega)
  unfold internalLinear
  rw [ht,hp 0 (by decide),hp i hi]

theorem internalLinear_eval (p : Nat → Polynomial QM31Exact) (i : Nat) (x : QM31Exact) :
    (internalLinear p i).eval x=internalLinear (fun j => (p j).eval x) i := by
  unfold internalLinear internalTail
  split_ifs <;> simp only [Polynomial.eval_sub,Polynomial.eval_finsetSum,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_natCast]

theorem internal_linear_lazy_polynomial (platform : I1.PlatformWord64)
    (state out : Array aspis_core.field.QM31 16#usize) (ci : ∀ q ∈ state.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 state[i]!)
    (success : aspis_statement.state_only_poseidon.internal_linear_lazy state=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(internalLinear p j.val).eval x := by
  obtain ⟨co,eo⟩ := internal_linear_lazy_readback platform state out ci success
  refine ⟨co,?_⟩
  intro j
  rw [eo j,internalLinear_eval]
  exact internalLinear_congr _ _ j.val j.isLt (fun i hi => (ep i hi).symm)

#print axioms internal_linear_lazy_polynomial
end I3
