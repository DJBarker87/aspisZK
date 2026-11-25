import I3PolynomialOperations
import I3ProjectedPoseidonModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

theorem poseidon_full_low_polynomial (input : SixteenQ) (ci : ∀ q ∈ input.val, CanonQM31 q)
    (low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (el : ∀ i, i < 16 → (low i).eval x=absQM31 input[i]!)
    (q1 q9 q10 : aspis_core.field.QM31)
    (s0 s1 s2 : aspis_core.field.QM31)
    (r1 : Array.index_usize input 1#usize=ok q1)
    (a0 : aspis_core.field.QM31.add aspis_core.field.QM31.ZERO q1=ok s0)
    (r9 : Array.index_usize input 9#usize=ok q9)
    (a1 : aspis_core.field.QM31.add s0 q9=ok s1)
    (r10 : Array.index_usize input 10#usize=ok q10)
    (a2 : aspis_core.field.QM31.add s1 q10=ok s2)
    : CanonQM31 s2 ∧ absQM31 s2=(poseidonLowWeights low 1).eval x := by
  obtain ⟨c1,e1⟩ := selector_index_polynomial input ci low x el 1#usize (by decide) q1 r1
  obtain ⟨c9,e9⟩ := selector_index_polynomial input ci low x el 9#usize (by decide) q9 r9
  obtain ⟨c10,e10⟩ := selector_index_polynomial input ci low x el 10#usize (by decide) q10 r10
  obtain ⟨cs0,es0⟩ := qm31_add_polynomial aspis_core.field.QM31.ZERO q1 s0 (by simp [aspis_core.field.QM31.ZERO,aspis_core.field.CM31.ZERO,CanonQM31,CanonCM31,CanonM31,P]) c1 (0) (low 1) x (by simp [absQM31_zero]) e1 a0
  obtain ⟨cs1,es1⟩ := qm31_add_polynomial s0 q9 s1 cs0 c9 ((0+low 1)) (low 9) x es0 e9 a1
  obtain ⟨cs2,es2⟩ := qm31_add_polynomial s1 q10 s2 cs1 c10 (((0+low 1)+low 9)) (low 10) x es1 e10 a2
  refine ⟨cs2,?_⟩
  simpa [poseidonLowWeights,Finset.sum_range_succ] using es2

#print axioms poseidon_full_low_polynomial

theorem poseidon_internal_low_polynomial (input : SixteenQ) (ci : ∀ q ∈ input.val, CanonQM31 q)
    (low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (el : ∀ i, i < 16 → (low i).eval x=absQM31 input[i]!)
    (q2 q3 q4 q5 q6 q7 q8 : aspis_core.field.QM31)
    (s0 s1 s2 s3 s4 s5 s6 : aspis_core.field.QM31)
    (r2 : Array.index_usize input 2#usize=ok q2)
    (a0 : aspis_core.field.QM31.add aspis_core.field.QM31.ZERO q2=ok s0)
    (r3 : Array.index_usize input 3#usize=ok q3)
    (a1 : aspis_core.field.QM31.add s0 q3=ok s1)
    (r4 : Array.index_usize input 4#usize=ok q4)
    (a2 : aspis_core.field.QM31.add s1 q4=ok s2)
    (r5 : Array.index_usize input 5#usize=ok q5)
    (a3 : aspis_core.field.QM31.add s2 q5=ok s3)
    (r6 : Array.index_usize input 6#usize=ok q6)
    (a4 : aspis_core.field.QM31.add s3 q6=ok s4)
    (r7 : Array.index_usize input 7#usize=ok q7)
    (a5 : aspis_core.field.QM31.add s4 q7=ok s5)
    (r8 : Array.index_usize input 8#usize=ok q8)
    (a6 : aspis_core.field.QM31.add s5 q8=ok s6)
    : CanonQM31 s6 ∧ absQM31 s6=(poseidonLowWeights low 2).eval x := by
  obtain ⟨c2,e2⟩ := selector_index_polynomial input ci low x el 2#usize (by decide) q2 r2
  obtain ⟨c3,e3⟩ := selector_index_polynomial input ci low x el 3#usize (by decide) q3 r3
  obtain ⟨c4,e4⟩ := selector_index_polynomial input ci low x el 4#usize (by decide) q4 r4
  obtain ⟨c5,e5⟩ := selector_index_polynomial input ci low x el 5#usize (by decide) q5 r5
  obtain ⟨c6,e6⟩ := selector_index_polynomial input ci low x el 6#usize (by decide) q6 r6
  obtain ⟨c7,e7⟩ := selector_index_polynomial input ci low x el 7#usize (by decide) q7 r7
  obtain ⟨c8,e8⟩ := selector_index_polynomial input ci low x el 8#usize (by decide) q8 r8
  obtain ⟨cs0,es0⟩ := qm31_add_polynomial aspis_core.field.QM31.ZERO q2 s0 (by simp [aspis_core.field.QM31.ZERO,aspis_core.field.CM31.ZERO,CanonQM31,CanonCM31,CanonM31,P]) c2 (0) (low 2) x (by simp [absQM31_zero]) e2 a0
  obtain ⟨cs1,es1⟩ := qm31_add_polynomial s0 q3 s1 cs0 c3 ((0+low 2)) (low 3) x es0 e3 a1
  obtain ⟨cs2,es2⟩ := qm31_add_polynomial s1 q4 s2 cs1 c4 (((0+low 2)+low 3)) (low 4) x es1 e4 a2
  obtain ⟨cs3,es3⟩ := qm31_add_polynomial s2 q5 s3 cs2 c5 ((((0+low 2)+low 3)+low 4)) (low 5) x es2 e5 a3
  obtain ⟨cs4,es4⟩ := qm31_add_polynomial s3 q6 s4 cs3 c6 (((((0+low 2)+low 3)+low 4)+low 5)) (low 6) x es3 e6 a4
  obtain ⟨cs5,es5⟩ := qm31_add_polynomial s4 q7 s5 cs4 c7 ((((((0+low 2)+low 3)+low 4)+low 5)+low 6)) (low 7) x es4 e7 a5
  obtain ⟨cs6,es6⟩ := qm31_add_polynomial s5 q8 s6 cs5 c8 (((((((0+low 2)+low 3)+low 4)+low 5)+low 6)+low 7)) (low 8) x es5 e8 a6
  refine ⟨cs6,?_⟩
  simpa [poseidonLowWeights,Finset.sum_range_succ] using es6

#print axioms poseidon_internal_low_polynomial
end I3
