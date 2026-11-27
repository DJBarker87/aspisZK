import AspisCM31MulRefine
import R0P.MaskValue
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_core.state_only_hiding

/-- The concrete imaginary generator of the existing quadratic model. -/
noncomputable def maskI : CM31Exact := ⟨0, 1⟩

 theorem mask_cm31_mul_i_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, cm31_mul_i x = .ok z ∧ CanonCM31 z ∧ absCM31 z = maskI * absCM31 x := by
  obtain ⟨b, hb, cb, eb⟩ := m31_neg_refines x.b hx.2
  refine ⟨⟨b, x.a⟩, ?_, ⟨cb, hx.1⟩, ?_⟩
  · simp only [cm31_mul_i, hb, bind_ok, aspis_core.field.CM31.new]
  · ext <;> simp [maskI, absCM31, eb]

 theorem mask_cm31_mul_r_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, cm31_mul_r x = .ok z ∧ CanonCM31 z ∧ absCM31 z = qm31R * absCM31 x := by
  obtain ⟨a2, ha2, ca2, ea2⟩ := m31_double_refines x.a hx.1
  obtain ⟨a, ha, ca, ea⟩ := m31_sub_refines a2 x.b ca2 hx.2
  obtain ⟨b2, hb2, cb2, eb2⟩ := m31_double_refines x.b hx.2
  obtain ⟨b, hb, cb, eb⟩ := m31_add_refines x.a b2 hx.1 cb2
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [cm31_mul_r, ha2, ha, hb2, hb, bind_ok, aspis_core.field.CM31.new]
  · ext <;> simp [absCM31, ea, eb, ea2, eb2, qm31R] <;> ring

/-- Literal tower basis (1,i,u,iu), inside the unchanged exact tower. -/
noncomputable def exactMaskBasis (j : Fin 4) : QM31Exact :=
  if j.val = 0 then 1 else if j.val = 1 then ⟨maskI,0⟩
  else if j.val = 2 then ⟨0,1⟩ else ⟨0,maskI⟩

 theorem mask_mul_tower_basis_refines (x : aspis_core.field.QM31) (j : Usize)
    (hx : CanonQM31 x) (hj : j.val < 4) :
    ∃ z, mul_tower_basis x j = .ok z ∧ CanonQM31 z ∧
      absQM31 z = exactMaskBasis ⟨j.val,hj⟩ * absQM31 x := by
  obtain ⟨a, ha, ca, ea⟩ := mask_cm31_mul_i_refines x.c0 hx.1
  obtain ⟨b, hb, cb, eb⟩ := mask_cm31_mul_i_refines x.c1 hx.2
  obtain ⟨r, hr, cr, er⟩ := mask_cm31_mul_r_refines x.c1 hx.2
  obtain ⟨ri, hri, cri, eri⟩ := mask_cm31_mul_i_refines r cr
  generalize he : j.val = k at *
  interval_cases k
  · exact ⟨x, by simp [mul_tower_basis, he], hx, by simp [exactMaskBasis]⟩
  · refine ⟨⟨a,b⟩, by simp [mul_tower_basis, he, ha, hb], ⟨ca,cb⟩, ?_⟩
    ext <;> simp [exactMaskBasis, absQM31, ea, eb]
  · refine ⟨⟨r,x.c0⟩, by simp [mul_tower_basis, he, hr], ⟨cr,hx.1⟩, ?_⟩
    ext <;> simp [exactMaskBasis, absQM31, er]
  · refine ⟨⟨ri,a⟩, by simp [mul_tower_basis, he, hr, hri, ha], ⟨cri,ca⟩, ?_⟩
    ext <;> simp [exactMaskBasis, absQM31, eri, er, ea] <;> ring

 theorem mask_mul_tower_basis_outside (x : aspis_core.field.QM31) (j : Usize)
    (hj : 4 ≤ j.val) : mul_tower_basis x j = Result.fail .panic := by
  simp only [mul_tower_basis]
  split <;> try omega
  rfl

#print axioms mask_cm31_mul_i_refines
#print axioms mask_cm31_mul_r_refines
#print axioms mask_mul_tower_basis_refines
#print axioms mask_mul_tower_basis_outside
end AspisRefine.Semantic
