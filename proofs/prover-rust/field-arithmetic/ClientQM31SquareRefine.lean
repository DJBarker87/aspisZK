import ClientQM31MulRefine
namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase
theorem qm31_square_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, aspis_core.field.QM31.square x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x ^ 2 := by
  obtain ⟨s0,h0,c0,e0⟩ := cm31_square_refines x.c0 hx.1
  obtain ⟨s1,h1,c1,e1⟩ := cm31_square_refines x.c1 hx.2
  obtain ⟨r,hr,cr,er⟩ := cm31_mul_by_r_refines s1 c1
  obtain ⟨z0,hz0,cz0,ez0⟩ := cm31_add_refines s0 r c0 cr
  obtain ⟨m,hm,cm,em⟩ := cm31_mul_refines x.c0 x.c1 hx.1 hx.2
  obtain ⟨z1,hz1,cz1,ez1⟩ := cm31_double_refines m cm
  refine ⟨⟨z0,z1⟩, ?_, ⟨cz0,cz1⟩, ?_⟩
  · simp only [aspis_core.field.QM31.square,h0,h1,hr,hz0,hm,hz1,bind_ok]
  · rw [pow_two]
    apply QuadraticAlgebra.ext
    · change absCM31 z0 = absCM31 x.c0 * absCM31 x.c0 + qm31R * absCM31 x.c1 * absCM31 x.c1
      rw [ez0,er,e0,e1]
      ring
    · change absCM31 z1 = absCM31 x.c0 * absCM31 x.c1 + absCM31 x.c1 * absCM31 x.c0 + 0 * absCM31 x.c1 * absCM31 x.c1
      rw [ez1,em]
      ring
#print axioms qm31_square_refines
end PVQM31
