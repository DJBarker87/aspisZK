import I3PreparedQM
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def complexI : CM31Exact := ⟨0,1⟩
def towerBasis (i : Nat) : QM31Exact := match i with
  | 0 => 1
  | 1 => ⟨complexI,0⟩
  | 2 => ⟨0,1⟩
  | 3 => ⟨0,complexI⟩
  | _ => 0

theorem cm_i_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ out, aspis_core.state_only_hiding.cm31_mul_i x=ok out ∧ CanonCM31 out ∧
      absCM31 out=absCM31 x*complexI := by
  obtain ⟨m,hm,cm,em⟩ := m31_neg_refines x.b hx.2
  refine ⟨⟨m,x.a⟩,?_,⟨cm,hx.1⟩,?_⟩
  · simp only [aspis_core.state_only_hiding.cm31_mul_i,hm,bind_ok,aspis_core.field.CM31.new]
  · ext <;> simp [absCM31,complexI,em]

theorem cm_r_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ out, aspis_core.state_only_hiding.cm31_mul_r x=ok out ∧ CanonCM31 out ∧
      absCM31 out=absCM31 x*qm31R := by
  have he : aspis_core.state_only_hiding.cm31_mul_r x=aspis_core.field.mul_by_r x := rfl
  rw [he]
  exact cm31_mul_by_r_refines x hx

theorem tower_basis_refines (x : aspis_core.field.QM31) (i : Usize)
    (hx : CanonQM31 x) (hi : i.val<4) :
    ∃ out, aspis_core.state_only_hiding.mul_tower_basis x i=ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 x*towerBasis i.val := by
  have cases4 : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases cases4 with h0 | h1 | h2 | h3
  · refine ⟨x,?_,hx,?_⟩
    · simp only [aspis_core.state_only_hiding.mul_tower_basis,h0]
    · simp only [h0,towerBasis,mul_one]
  · obtain ⟨a,ha,ca,ea⟩ := cm_i_refines x.c0 hx.1
    obtain ⟨b,hb,cb,eb⟩ := cm_i_refines x.c1 hx.2
    refine ⟨⟨a,b⟩,?_,⟨ca,cb⟩,?_⟩
    · simp only [aspis_core.state_only_hiding.mul_tower_basis,h1,ha,hb,bind_ok]
    · rw [h1]
      apply QuadraticAlgebra.ext
      · change absCM31 a=absCM31 x.c0*complexI+qm31R*absCM31 x.c1*0
        rw [ea]; ring
      · change absCM31 b=absCM31 x.c0*0+absCM31 x.c1*complexI+0*absCM31 x.c1*0
        rw [eb]; ring
  · obtain ⟨a,ha,ca,ea⟩ := cm_r_refines x.c1 hx.2
    refine ⟨⟨a,x.c0⟩,?_,⟨ca,hx.1⟩,?_⟩
    · simp only [aspis_core.state_only_hiding.mul_tower_basis,h2,ha,bind_ok]
    · rw [h2]
      apply QuadraticAlgebra.ext
      · change absCM31 a=absCM31 x.c0*0+qm31R*absCM31 x.c1*1
        rw [ea]; ring
      · change absCM31 x.c0=absCM31 x.c0*1+absCM31 x.c1*0+0*absCM31 x.c1*1
        ring
  · obtain ⟨r,hr,cr,er⟩ := cm_r_refines x.c1 hx.2
    obtain ⟨a,ha,ca,ea⟩ := cm_i_refines r cr
    obtain ⟨b,hb,cb,eb⟩ := cm_i_refines x.c0 hx.1
    refine ⟨⟨a,b⟩,?_,⟨ca,cb⟩,?_⟩
    · simp only [aspis_core.state_only_hiding.mul_tower_basis,h3,hr,ha,hb,bind_ok]
    · rw [h3]
      apply QuadraticAlgebra.ext
      · change absCM31 a=absCM31 x.c0*0+qm31R*absCM31 x.c1*complexI
        rw [ea,er]; ring
      · change absCM31 b=absCM31 x.c0*complexI+absCM31 x.c1*0+0*absCM31 x.c1*complexI
        rw [eb]; ring

#print axioms cm_i_refines
#print axioms cm_r_refines
#print axioms tower_basis_refines
end I3
