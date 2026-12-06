import I3LeadingAbsorption
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def leadingAbsorptionPolynomial (p xor : Nat → Polynomial QM31Exact) (i : Nat) :=
  if i<8 then p i+xor i else p i

theorem leadingAbsorptionPolynomial_degree (p xor : Nat → Polynomial QM31Exact) (d i : Nat)
    (hp : (p i).natDegree≤d) (hx : (xor i).natDegree≤d) :
    (leadingAbsorptionPolynomial p xor i).natDegree≤d := by
  unfold leadingAbsorptionPolynomial
  split_ifs
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le hp hx)
  · exact hp

theorem leading_absorption_polynomial (platform : I1.PlatformWord64)
    (initial xor out : Array aspis_core.field.QM31 16#usize)
    (ci : ∀ q ∈ initial.val, CanonQM31 q) (cx : ∀ q ∈ xor.val, CanonQM31 q)
    (p px : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 initial[i]!)
    (ex : ∀ i, i<16 → (px i).eval x=absQM31 xor[i]!)
    (success : aspis_statement.state_only_poseidon.leading_pair_packed_loop {start:=0#usize,«end»:=8#usize} xor initial=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(leadingAbsorptionPolynomial p px j.val).eval x := by
  obtain ⟨co,eo⟩ := leading_absorption_readback platform initial xor out ci cx success
  refine ⟨co,?_⟩
  intro j
  rw [eo j]
  unfold leadingAbsorptionPolynomial
  split_ifs <;> simp only [Polynomial.eval_add,ep j.val j.isLt,ex j.val j.isLt]

#print axioms leadingAbsorptionPolynomial_degree
#print axioms leading_absorption_polynomial
end I3
