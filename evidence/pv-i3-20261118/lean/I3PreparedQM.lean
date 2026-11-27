import I3PreparedCM
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def PreparedQ (p : aspis_core.field.PreparedQm31Multiplier) (v : QM31Exact) : Prop :=
  PreparedC p.components[0]! v.re ∧ PreparedC p.components[1]! v.im ∧
    PreparedC p.components[2]! (v.re+v.im)

theorem prepare_qm31 (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ p, aspis_core.field.PreparedQm31Multiplier.new x=ok p ∧ PreparedQ p (absQM31 x) := by
  obtain ⟨a,ha,pa⟩ := prepare_cm31 x.c0 hx.1
  obtain ⟨b,hb,pb⟩ := prepare_cm31 x.c1 hx.2
  obtain ⟨sum,hs,cs,es⟩ := cm31_add_refines x.c0 x.c1 hx.1 hx.2
  obtain ⟨d,hd,pd⟩ := prepare_cm31 sum cs
  let p : aspis_core.field.PreparedQm31Multiplier := {components:=Array.make 3#usize [a,b,d]}
  refine ⟨p,?_,?_,?_,?_⟩
  · simp only [aspis_core.field.PreparedQm31Multiplier.new,ha,hb,hs,hd,bind_ok]
    rfl
  · simpa [p,Array.getElem!_Nat_eq,absQM31] using pa
  · simpa [p,Array.getElem!_Nat_eq,absQM31] using pb
  · simpa [p,Array.getElem!_Nat_eq,absQM31,es] using pd

theorem prepared_qm31_mul (p : aspis_core.field.PreparedQm31Multiplier) (v : QM31Exact)
    (hprep : PreparedQ p v) (right : aspis_core.field.QM31) (hr : CanonQM31 right) :
    ∃ out, aspis_core.field.PreparedQm31Multiplier.mul p right=ok out ∧ CanonQM31 out ∧
      absQM31 out=v*absQM31 right := by
  obtain ⟨pa,pb,pd⟩ := hprep
  have h0 := I2.array_index_known12 p.components 0#usize p.components[0]! (by simp [Array.length]) rfl
  have h1 := I2.array_index_known12 p.components 1#usize p.components[1]! (by simp [Array.length]) rfl
  have h2 := I2.array_index_known12 p.components 2#usize p.components[2]! (by simp [Array.length]) rfl
  obtain ⟨m0,hm0,cm0,em0⟩ := prepared_cm31_mul p.components[0]! v.re pa right.c0 hr.1
  obtain ⟨m1,hm1,cm1,em1⟩ := prepared_cm31_mul p.components[1]! v.im pb right.c1 hr.2
  obtain ⟨sum,hs,cs,es⟩ := cm31_add_refines right.c0 right.c1 hr.1 hr.2
  obtain ⟨m2,hm2,cm2,em2⟩ := prepared_cm31_mul p.components[2]! (v.re+v.im) pd sum cs
  obtain ⟨r,hr',cr,er⟩ := cm31_mul_by_r_refines m1 cm1
  obtain ⟨z0,hz0,cz0,ez0⟩ := cm31_add_refines m0 r cm0 cr
  obtain ⟨t,ht,ct,et⟩ := cm31_sub_refines m2 m0 cm2 cm0
  obtain ⟨z1,hz1,cz1,ez1⟩ := cm31_sub_refines t m1 ct cm1
  refine ⟨⟨z0,z1⟩,?_,⟨cz0,cz1⟩,?_⟩
  · simp only [aspis_core.field.PreparedQm31Multiplier.mul,h0,h1,h2,hm0,hm1,hs,hm2,hr',hz0,ht,hz1,bind_ok]
  · apply QuadraticAlgebra.ext
    · change absCM31 z0=v.re*absCM31 right.c0+qm31R*v.im*absCM31 right.c1
      rw [ez0,er,em0,em1]
      ring
    · change absCM31 z1=v.re*absCM31 right.c1+v.im*absCM31 right.c0+0*v.im*absCM31 right.c1
      rw [ez1,et,em2,es,em0,em1]
      ring

theorem prepared_new_mul (x right : aspis_core.field.QM31) (p : aspis_core.field.PreparedQm31Multiplier)
    (hx : CanonQM31 x) (hr : CanonQM31 right)
    (hnew : aspis_core.field.PreparedQm31Multiplier.new x=ok p) :
    ∃ out, aspis_core.field.PreparedQm31Multiplier.mul p right=ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 x*absQM31 right := by
  obtain ⟨p',hp',pp⟩ := prepare_qm31 x hx
  have he : p'=p := Result.ok_injective (hp'.symm.trans hnew)
  subst p'
  exact prepared_qm31_mul p (absQM31 x) pp right hr

#print axioms prepare_qm31
#print axioms prepared_qm31_mul
#print axioms prepared_new_mul
end I3
