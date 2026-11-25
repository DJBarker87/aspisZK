import I3ValueRangeModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem value_raw_updates_polynomial
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q) (cs : ∀ q ∈ openings.succ_z.val, CanonQM31 q)
    (cx : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (es : ∀ j, j < 16 → (succ j).eval x=absQM31 openings.succ_z[j]!)
    (ex : ∀ j, j < 16 → (xor j).eval x=absQM31 openings.xor12_z[j]!)
    (before middle last out : Array aspis_core.field.QM31 33#usize)
    (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 33 → (valueBooleanPolynomial z succ xor j).eval x=absQM31 before[j]!)
    (reconstructed q11 q12 q13 q14 : aspis_core.field.QM31)
    (cr : CanonQM31 reconstructed) (er : absQM31 reconstructed=(valueReconstructionPolynomial z succ xor).eval x)
    (h11 : Array.index_usize openings.z 10#usize=ok q11)
    (h12 : aspis_core.field.QM31.sub q11 reconstructed=ok q12)
    (hm : Array.update before 30#usize q12=ok middle)
    (h13 : Array.index_usize openings.succ_z 10#usize=ok q13)
    (hl : Array.update middle 31#usize q13=ok last)
    (h14 : Array.index_usize openings.xor12_z 10#usize=ok q14)
    (hout : Array.update last 32#usize q14=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 33 → (valueRawPolynomial z succ xor j).eval x=absQM31 out[j]! := by
  obtain ⟨c11,e11⟩ := array_index_polynomial openings.z cz z x ez 10#usize (by decide) q11 h11
  obtain ⟨c12,e12⟩ := qm31_sub_polynomial q11 reconstructed q12 c11 cr (z 10) (valueReconstructionPolynomial z succ xor) x e11 er h12
  obtain ⟨cm,em⟩ := array_update_polynomial before middle 30#usize (by decide) q12 cb c12
    (valueBooleanPolynomial z succ xor) (z 10-valueReconstructionPolynomial z succ xor) x eb e12.symm hm
  obtain ⟨c13,e13⟩ := array_index_polynomial openings.succ_z cs succ x es 10#usize (by decide) q13 h13
  obtain ⟨cl,el⟩ := array_update_polynomial middle last 31#usize (by decide) q13 cm c13
    (updatePolynomial (valueBooleanPolynomial z succ xor) 30 (z 10-valueReconstructionPolynomial z succ xor))
    (succ 10) x em e13.symm hl
  obtain ⟨c14,e14⟩ := array_index_polynomial openings.xor12_z cx xor x ex 10#usize (by decide) q14 h14
  exact array_update_polynomial last out 32#usize (by decide) q14 cl c14
    (updatePolynomial (updatePolynomial (valueBooleanPolynomial z succ xor) 30
      (z 10-valueReconstructionPolynomial z succ xor)) 31 (succ 10)) (xor 10) x el e14.symm hout

#print axioms value_raw_updates_polynomial
end I3
