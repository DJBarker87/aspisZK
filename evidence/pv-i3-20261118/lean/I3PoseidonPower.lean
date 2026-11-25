import I3CopyAttachment
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem poseidon_pow5_refines (value : aspis_core.field.QM31) (hv : CanonQM31 value) :
    ∃ out, aspis_statement.state_only_poseidon.pow5 value=ok out ∧ CanonQM31 out ∧ absQM31 out=absQM31 value^5 := by
  obtain ⟨v2,h2,c2,e2⟩ := qm31_square_refines value hv
  obtain ⟨v4,h4,c4,e4⟩ := qm31_square_refines v2 c2
  obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines v4 value c4 hv
  refine ⟨out,?_,co,?_⟩
  · simp only [aspis_statement.state_only_poseidon.pow5,h2,h4,ho,bind_ok]
  · rw [eo,e4,e2]
    ring

theorem poseidon_pow5_polynomial (value out : aspis_core.field.QM31) (hv : CanonQM31 value)
    (p : Polynomial QM31Exact) (x : QM31Exact) (hp : p.eval x=absQM31 value)
    (success : aspis_statement.state_only_poseidon.pow5 value=ok out) :
    CanonQM31 out ∧ absQM31 out=(p^5).eval x := by
  obtain ⟨co,eo⟩ := returned_total (poseidon_pow5_refines value hv) success
  exact ⟨co,by simpa only [Polynomial.eval_pow,hp] using eo⟩

theorem poseidon_two_fifths_degree (p : Polynomial QM31Exact) (hp : p.natDegree≤1) :
    ((p^5)^5).natDegree≤25 := by
  have h0 := Polynomial.natDegree_pow_le (p:=p) (n:=5)
  have h1 := Polynomial.natDegree_pow_le (p:=p^5) (n:=5)
  omega

#print axioms poseidon_pow5_refines
#print axioms poseidon_pow5_polynomial
#print axioms poseidon_two_fifths_degree
end I3
