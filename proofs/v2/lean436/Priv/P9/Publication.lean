import Priv.P9.Fibre

noncomputable section
namespace V2.ZK.Honest.Trial
open PMF Sound Sound.RO
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

open Concrete.Dependence MvPolynomial
variable (e : Fin orderF ≃ F)
local notation "μ" => uniformOfFintype Pool
local notation "node" => Domain.node
local notation "d" => model e node
local notation "c₀" => (V2.Sound.accepted : ℝ)
local notation "p₀" => (V2.Sound.base : ℝ)
local notation "b₀" => (Rate.density : ℝ)
local notation "w" => (fun i => pointsOf e node (remaining i))

def minors (p : Concrete.Points) := Minor (Concrete.traceMatrix p) 119 ∧
  Minor (Concrete.helperMatrix p) 209 ∧ Minor (Concrete.maskW p) 91

variable (trace : MvPolynomial (Fin 65) M) (helper mask : MvPolynomial (Fin 18) F)
local notation "T" => (fun i => eval (Sampling.coords e i) trace = 0)
local notation "H" => (fun i => eval (Sampling.draw e i) helper = 0)
local notation "B" => (fun i => eval (Sampling.draw e i) mask = 0)
def residual (i : Pool) := (d i).circle ≠ none ∧ (d i).scan ≠ none ∧
    ¬ T i ∧ ¬ H i ∧ ¬ B i ∧ ¬ minors (w i)
local notation "lineBad" => residual e trace helper mask

theorem fromPolynomials
    (ht : trace ≠ 0) (dt : trace.totalDegree ≤ 15870)
    (hh : helper ≠ 0) (dh : helper.totalDegree ≤ 47770)
    (hm : mask ≠ 0) (dm : mask.totalDegree ≤ 70386)
    (cert : ∀ y : Lines.Other, ∃ f : MvPolynomial (Fin 21) M,
      f ≠ 0 ∧ f.totalDegree ≤ 128520 ∧ ∀ v, lineBad (Lines.apart.symm (v,y)) →
        eval (Lines.values v) f = 0) :
    9387089/10000000 < chance μ (fun i => guard d i = .inr (some i)) ∧
    yes (retry μ (guard d) noPublication 8 []) < 1992/10^13 := by
  have hc : 0 ≤ c₀ := by exact_mod_cast V2.Sound.accepted_bound.1
  have hb : (0:ℝ) < p₀ := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 200) V2.Sound.base_lower
  have hd : 0 ≤ b₀ := by unfold Rate.density; push_cast; positivity
  let bad := fun i => lineBad i ∨ T i ∨
    H i ∨ B i ∨ Helpers.singular μ (helpers e) i
  have union : chance μ bad ≤ (Rate.delta : ℝ) := by
    have x := subdivide μ (bad := fun i => B i ∨ Helpers.singular μ (helpers e) i)
      (fun _ h => h) (Lines.rootCost (Sampling.predict18 e) hc mask hm dm) (determinant μ (helpers e))
    have y := subdivide μ (bad := fun i => H i ∨ B i ∨
      Helpers.singular μ (helpers e) i) (fun _ h => h) (Lines.rootCost (Sampling.predict18 e) hc helper hh dh) x
    have z := subdivide μ (bad := fun i => T i ∨ H i ∨
      B i ∨ Helpers.singular μ (helpers e) i)
      (fun _ h => h) (Lines.rootCost (Sampling.predict65 e) (div_nonneg hd hb.le) trace ht dt) y
    apply le_trans (subdivide μ (bad := bad) (fun _ h => h) (Lines.varying lineBad cert) z)
    unfold Rate.delta Rate.line Rate.trace
    push_cast
    exact le_of_eq (by ring)
  have same : trial e d = d := by
    funext z
    simp only [trial,model,Concrete.attempt]
  have circ := circle e d
  have scans := scan e d
  rw [same] at circ scans
  have other := subdivide μ (bad := fun i => (d i).circle = none ∨ (d i).scan = none)
    (fun _ h => h) circ scans
  have miss : chance μ (missed d) ≤ (Rate.failure : ℝ) := by
    unfold Rate.failure
    push_cast
    rw [add_assoc]
    refine subdivide μ ?_ union other
    intro i hi
    by_contra hn
    unfold bad at hn
    push Not at hn
    obtain ⟨⟨a,b,j,f,g⟩,h1,h2⟩ := hn
    have nz : minors (w i) := by_contra fun hn => a ⟨h1,h2,b,j,f,hn⟩
    obtain ⟨te,he,de⟩ := exactRanks _ nz.1 nz.2.1 nz.2.2
    exact hi ((publishes d i i).mpr ⟨ready e node i h1 h2 g (certified _ te he.ge de.ge),rfl⟩)
  refine ⟨?_,eightErrors μ d miss scans⟩
  have upper : chance μ (missed d) < 612911/10000000 :=
    miss.trans_lt (by have h := (Rat.cast_lt (K := ℝ)).mpr Rate.upper; push_cast at h; exact h)
  have complement : chance μ (fun i => guard d i = .inr (some i)) + chance μ (missed d) = 1 := by
    unfold chance avg missed
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← mass μ]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : guard d i = .inr (some i) <;> simp only [he,ne_eq,not_true_eq_false,if_true,if_false,ite_not,mul_one,mul_zero,add_zero,zero_add]
  linarith only [complement,upper]

#print axioms fromPolynomials
end V2.ZK.Honest.Trial
