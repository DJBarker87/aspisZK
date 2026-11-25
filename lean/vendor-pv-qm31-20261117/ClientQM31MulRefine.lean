import ClientCM31MulRefine
namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase
/-- The emitted multiplication by 2+i composes proved canonical additions. -/
theorem cm31_mul_by_r_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, aspis_core.field.mul_by_r x = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = absCM31 x * qm31R := by
  obtain ⟨a2, ha2, ca2, ea2⟩ := m31_double_refines x.a hx.1
  obtain ⟨a, ha, ca, ea⟩ := m31_sub_refines a2 x.b ca2 hx.2
  obtain ⟨b2, hb2, cb2, eb2⟩ := m31_double_refines x.b hx.2
  obtain ⟨b, hb, cb, eb⟩ := m31_add_refines x.a b2 hx.1 cb2
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.mul_by_r, ha2, ha, hb2, hb, bind_ok]
  · ext <;> simp [absCM31, ea, eb, ea2, eb2, qm31R] <;> ring

theorem cm31_double_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, aspis_core.field.CM31.double x = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = absCM31 x + absCM31 x := by
  exact cm31_add_refines x x hx hx

theorem qm31_mul_refines (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.QM31.mul x y = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x * absQM31 y := by
  obtain ⟨m0,h0,c0,e0⟩ := cm31_mul_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨m1,h1,c1,e1⟩ := cm31_mul_refines x.c1 y.c1 hx.2 hy.2
  obtain ⟨a,ha,ca,ea⟩ := cm31_add_refines x.c0 x.c1 hx.1 hx.2
  obtain ⟨b,hb,cb,eb⟩ := cm31_add_refines y.c0 y.c1 hy.1 hy.2
  obtain ⟨m2,h2,c2,e2⟩ := cm31_mul_refines a b ca cb
  obtain ⟨r,hr,cr,er⟩ := cm31_mul_by_r_refines m1 c1
  obtain ⟨z0,hz0,cz0,ez0⟩ := cm31_add_refines m0 r c0 cr
  obtain ⟨t,ht,ct,et⟩ := cm31_sub_refines m2 m0 c2 c0
  obtain ⟨z1,hz1,cz1,ez1⟩ := cm31_sub_refines t m1 ct c1
  refine ⟨⟨z0,z1⟩, ?_, ⟨cz0,cz1⟩, ?_⟩
  · simp only [aspis_core.field.QM31.mul,h0,h1,ha,hb,h2,hr,hz0,ht,hz1,bind_ok]
  · apply QuadraticAlgebra.ext
    · change absCM31 z0 = absCM31 x.c0 * absCM31 y.c0 + qm31R * absCM31 x.c1 * absCM31 y.c1
      rw [ez0,er,e0,e1]
      ring
    · change absCM31 z1 = absCM31 x.c0 * absCM31 y.c1 + absCM31 x.c1 * absCM31 y.c0 + 0 * absCM31 x.c1 * absCM31 y.c1
      rw [ez1,et,e2,ea,eb,e0,e1]
      ring
#print axioms cm31_mul_by_r_refines
#print axioms cm31_double_refines
#print axioms qm31_mul_refines
end PVQM31
