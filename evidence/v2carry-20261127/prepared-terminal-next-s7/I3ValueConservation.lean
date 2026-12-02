import I3ValuePackedModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem value_conservation_polynomial
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (fee : Polynomial QM31Exact) (z succ : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (es : ∀ j, j < 16 → (succ j).eval x=absQM31 openings.succ_z[j]!)
    (selector : aspis_core.field.QM31) (csel : CanonQM31 selector) (esel : absQM31 selector=s.eval x)
    (q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 : aspis_core.field.QM31)
    (h15 : Array.index_usize openings.z 0#usize=ok q15)
    (h16 : Array.index_usize openings.z 1#usize=ok q16)
    (h17 : aspis_core.field.QM31.sub q15 q16=ok q17)
    (h18 : Array.index_usize openings.z 2#usize=ok q18)
    (h19 : aspis_core.field.QM31.sub q17 q18=ok q19)
    (h20 : aspis_core.field.QM31.mul selector q19=ok q20)
    (h21 : Array.index_usize openings.succ_z 0#usize=ok q21)
    (h22 : Array.index_usize openings.succ_z 1#usize=ok q22)
    (h23 : aspis_core.field.QM31.sub q21 q22=ok q23)
    (cfee : CanonQM31 q24) (efee : fee.eval x=absQM31 q24)
    (h25 : aspis_core.field.QM31.sub q23 q24=ok q25)
    (h26 : aspis_core.field.QM31.mul selector q25=ok q26) :
    (∀ q ∈ (Array.make 2#usize [q20,q26]).val, CanonQM31 q) ∧ ∀ j, j < 2 →
      (s*(if j=0 then z 0-z 1-z 2 else succ 0-succ 1-fee)).eval x=absQM31 (Array.make 2#usize [q20,q26])[j]! := by
  obtain ⟨c15,e15⟩ := array_index_polynomial openings.z cz z x ez 0#usize (by decide) q15 h15
  obtain ⟨c16,e16⟩ := array_index_polynomial openings.z cz z x ez 1#usize (by decide) q16 h16
  obtain ⟨c17,e17⟩ := qm31_sub_polynomial q15 q16 q17 c15 c16 (z 0) (z 1) x e15 e16 h17
  obtain ⟨c18,e18⟩ := array_index_polynomial openings.z cz z x ez 2#usize (by decide) q18 h18
  obtain ⟨c19,e19⟩ := qm31_sub_polynomial q17 q18 q19 c17 c18 (z 0-z 1) (z 2) x e17 e18 h19
  obtain ⟨c20,e20⟩ := qm31_mul_polynomial selector q19 q20 csel c19 s (z 0-z 1-z 2) x esel e19 h20
  obtain ⟨c21,e21⟩ := array_index_polynomial openings.succ_z cs succ x es 0#usize (by decide) q21 h21
  obtain ⟨c22,e22⟩ := array_index_polynomial openings.succ_z cs succ x es 1#usize (by decide) q22 h22
  obtain ⟨c23,e23⟩ := qm31_sub_polynomial q21 q22 q23 c21 c22 (succ 0) (succ 1) x e21 e22 h23
  obtain ⟨c25,e25⟩ := qm31_sub_polynomial q23 q24 q25 c23 cfee (succ 0-succ 1) fee x e23 efee.symm h25
  obtain ⟨c26,e26⟩ := qm31_mul_polynomial selector q25 q26 csel c25 s (succ 0-succ 1-fee) x esel e25 h26
  refine ⟨array_all_from_read _ CanonQM31 (by intro j; fin_cases j; exact c20; exact c26),?_⟩
  intro j hj
  have he : j=0 ∨ j=1 := by omega
  rcases he with rfl | rfl
  · exact e20.symm
  · exact e26.symm

#print axioms value_conservation_polynomial
end I3
