/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientCM31InverseRefine
import ClientQM31MulRefine
import ClientQM31SquareRefine

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- Zero detection agrees with abstraction on canonical input. -/
theorem qm31_is_zero_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    aspis_core.field.QM31.is_zero x = Result.ok (decide (absQM31 x = 0)) := by
  have hi (a : aspis_core.field.M31) (ha : CanonM31 a) :
      a = 0#u32 ↔ absM31 a = 0 := by
    constructor
    · intro he
      subst a
      simp [absM31]
    · intro he
      have heq : a = aspis_core.field.M31.ZERO :=
        absM31_injective_on a aspis_core.field.M31.ZERO ha m31_zero_canon
          (by simpa only [absM31_zero] using he)
      simpa only [aspis_core.field.M31.ZERO] using heq
  have hz : absQM31 x = 0 ↔
      (x.c0.a = 0#u32 ∧ x.c0.b = 0#u32) ∧
      (x.c1.a = 0#u32 ∧ x.c1.b = 0#u32) := by
    simp [absQM31, absCM31, QuadraticAlgebra.ext_iff,
      ← hi x.c0.a hx.1.1, ← hi x.c0.b hx.1.2,
      ← hi x.c1.a hx.2.1, ← hi x.c1.b hx.2.2]
  by_cases h0 : x.c0.a = 0#u32 <;> by_cases h1 : x.c0.b = 0#u32 <;>
    by_cases h2 : x.c1.a = 0#u32 <;> by_cases h3 : x.c1.b = 0#u32 <;>
    simp [aspis_core.field.QM31.is_zero, aspis_core.field.CM31.is_zero,
      aspis_core.field.M31.is_zero, hz, h0, h1, h2, h3]

/-- Exact zero behavior of the partial optional inverse. `ok none` is a
successful Option result, not an abort; the nonzero branch is separate. -/
theorem qm31_try_inv_abs_zero_none (x : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hz : absQM31 x = 0) :
    aspis_core.field.QM31.try_inv x = Result.ok none := by
  simp only [aspis_core.field.QM31.try_inv, qm31_is_zero_refines x hx, hz,
    decide_true, bind_ok, ite_true]

/-- Pinned optional inverse returns a canonical inverse off zero.
The norm is proved nonzero in the existing field, so the CM31 partial
inverse cannot abort on this branch. No arbitrary-caller invariant is assumed. -/
theorem qm31_try_inv_refines (x : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hn : absQM31 x ≠ 0) :
    ∃ z, aspis_core.field.QM31.try_inv x = Result.ok (some z) ∧
      CanonQM31 z ∧ absQM31 z = (absQM31 x)⁻¹ := by
  obtain ⟨s0, hs0, cs0, es0⟩ := cm31_square_refines x.c0 hx.1
  obtain ⟨s1, hs1, cs1, es1⟩ := cm31_square_refines x.c1 hx.2
  obtain ⟨r, hr, cr, er⟩ := cm31_mul_by_r_refines s1 cs1
  obtain ⟨n, hnorm, cn, en⟩ := cm31_sub_refines s0 r cs0 cr
  have enmodel : absCM31 n = QuadraticAlgebra.norm (absQM31 x) := by
    rw [en, es0, er, es1]
    simp [QuadraticAlgebra.norm_def, absQM31, pow_two]
    ring
  have hnon : absCM31 n ≠ 0 := by
    rw [enmodel]
    exact mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hn
  obtain ⟨ni, hni, cni, eni⟩ := cm31_inv_refines n cn hnon
  obtain ⟨a, ha, ca, ea⟩ := cm31_mul_refines x.c0 ni hx.1 cni
  obtain ⟨nb, hnb, cnb, enb⟩ := cm31_neg_refines x.c1 hx.2
  obtain ⟨b, hb, cb, eb⟩ := cm31_mul_refines nb ni cnb cni
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp [aspis_core.field.QM31.try_inv, qm31_is_zero_refines x hx,
      hn, hs0, hs1, hr, hnorm, hni, ha, hnb, hb]
  · change absQM31 ⟨a,b⟩ =
      (QuadraticAlgebra.norm (absQM31 x))⁻¹ • star (absQM31 x)
    apply QuadraticAlgebra.ext
    · simp only [absQM31, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_star,
        zero_mul, add_zero, smul_eq_mul]
      rw [ea, eni, enmodel]
      exact mul_comm _ _
    · simp only [absQM31, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_star,
        smul_eq_mul]
      rw [eb, enb, eni, enmodel]
      exact mul_comm _ _

#print axioms cm31_mul_by_r_refines
#print axioms qm31_is_zero_refines
#print axioms qm31_try_inv_abs_zero_none
#print axioms qm31_try_inv_refines
end PVQM31
