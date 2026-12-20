import Priv.P10.Helper

noncomputable section
namespace V2.ZK.Honest.Trial
open Sound Sound.RO PMF Concrete.Fibre MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/- The two tests over the same 18 draws may exchange degree allowances. -/
variable (e : Fin orderF ≃ F)

attribute [local irreducible] Concrete.traceMatrix Concrete.helperMatrix Concrete.maskW

def test (j : Fin 18) : F :=
  if j.val < 3 then 7 + (j.val : F)
  else if j.val < 13 then 17 + ((j.val-3 : ℕ) : F)^2
  else if j.val = 13 then 43 else if j.val = 14 then 23 else if j.val = 16 then 31 else 0

def passes :=
  Concrete.Dependence.Minor (Concrete.helperMatrix (artificial test)) 209 ∧
  Concrete.Dependence.Minor (Concrete.maskW (artificial test)) 91

theorem twoTests (h : passes) :
    ∃ g b : MvPolynomial (Fin 18) F, g ≠ 0 ∧ g.totalDegree ≤ 8192 ∧
      b ≠ 0 ∧ b.totalDegree ≤ 54176 ∧ ∀ i, circleOK e i →
      eval (Sampling.draw e i) g ≠ 0 → eval (Sampling.draw e i) b ≠ 0 →
      Concrete.Dependence.Minor (Concrete.helperMatrix (fixedPoints e i)) 209 ∧
      Concrete.Dependence.Minor (Concrete.maskW (fixedPoints e i)) 91 := by
  obtain ⟨g,hg,dg,eg⟩ := maskPolynomial e (.inr test) trivial h.2
  obtain ⟨b,hb,db,eb⟩ := helperPolynomial e (.inr test) trivial h.1
  exact ⟨g,b,hg,dg,hb,db,fun i c a z => ⟨eb (.inl i) c z,eg (.inl i) c a⟩⟩

theorem fromTests (T : TraceData e) (h : passes) :
    let d := model e Domain.node
    let μ := uniformOfFintype Pool
    9387089/10000000 < chance μ (fun i => guard d i = .inr (some i)) ∧
    yes (retry μ (guard d) noPublication 8 []) < 1992/10^13 := by
  obtain ⟨t,ht,dt,et⟩ := screen T
  obtain ⟨g,b,hg,dg,hb,db,both⟩ := twoTests e h
  apply fromSpecialisation e t g b ht dt hg (dg.trans (by decide)) hb (db.trans (by decide))
  exact fun i c a y z => ⟨fixedNodes,et i c a,both i c y z⟩

#print axioms twoTests
#print axioms fromTests
end V2.ZK.Honest.Trial
