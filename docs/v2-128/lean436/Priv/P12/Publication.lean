import Priv.P12.Fibre
import Priv.P11.Publication

noncomputable section
namespace V2.ZK.Honest.Trial.Four
open PMF Sound Sound.RO MvPolynomial Concrete.Fibre Concrete.Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
variable (e : Fin orderF ≃ F)
local notation "μ" => uniformOfFintype Pool
local notation "a" => model e Domain.node
local notation "g" => StrictRank.check e Domain.node
local notation "pt" => (fun i => pointsOf e Domain.node (remaining i))

def Tests := Base.passesTrace ∧ passes ∧
  ∃ x, Minor (Concrete.maskMatrix (artificial x)) 319

theorem failure (tests : Tests) :
    chance μ (fun i => g i ≠ .inr (some i)) ≤ (cost : ℝ) := by
  obtain ⟨tr,pair,x,fourth⟩ := tests
  obtain ⟨t,ht,dt,et⟩ := Base.tracePolynomial e tr
  obtain ⟨u,v,hu,du,hv,dv,both⟩ := twoTests e pair
  obtain ⟨w,hw,dw,ew⟩ := Concrete.Fibre.Four.polynomial e x fourth
  have hc : 0 ≤ (accepted : ℝ) := by exact_mod_cast accepted_bound.1
  have hb : (0:ℝ) < (base : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 200) base_lower
  have hd : 0 ≤ (Rate.density : ℝ) := by unfold Rate.density; push_cast; positivity
  let T := fun i => eval (Sampling.coords e i) t = 0
  let Z := fun b i => eval (Sampling.draw e i) b = 0
  let H := Helpers.singular μ (helpers e)
  have h₁ := subdivide μ (bad := fun i => Z w i ∨ H i) (fun _ h => h)
    (Lines.rootCost (Sampling.predict18 e) hc w hw dw) (determinant μ (helpers e))
  have h₂ := subdivide μ (bad := fun i => Z v i ∨ Z w i ∨ H i) (fun _ h => h)
    (Lines.rootCost (Sampling.predict18 e) hc v hv dv) h₁
  have h₃ := subdivide μ (bad := fun i => Z u i ∨ Z v i ∨ Z w i ∨ H i) (fun _ h => h)
    (Lines.rootCost (Sampling.predict18 e) hc u hu du) h₂
  have h₄ := subdivide μ (bad := fun i => T i ∨ Z u i ∨ Z v i ∨ Z w i ∨ H i)
    (fun _ h => h) (Lines.rootCost (Sampling.predict65 e) (div_nonneg hd hb.le) t ht dt) h₃
  have h₅ := subdivide μ (bad := fun i => miss e i ∨ T i ∨ Z u i ∨ Z v i ∨ Z w i ∨ H i)
    (fun _ h => h) (scanCost e) h₄
  have h₆ := subdivide μ (bad := fun i => (a i).circle = none ∨ (a i).scan = none)
    (fun _ h => h) (circle e a) (scan e a)
  apply le_trans (subdivide μ ?_ h₅ h₆)
  · unfold cost Rate.trace
    push_cast
    exact le_of_eq (by ring)
  intro i hi
  by_contra hn
  push Not at hn
  obtain ⟨⟨m,b,c,d,f,o⟩,j,k⟩ := hn
  have alive : Concrete.Fibre.Four.allFour (pt i) :=
    by_contra fun no => m ⟨k,⟨⟨et i j b,both i j c d⟩,ew i j f⟩,no⟩
  exact hi (Concrete.DOnly.publication e Domain.node i j k o
    alive.1.1 alive.1.2.1 alive.1.2.2 alive.2)

theorem publication (tests : Tests) :
    9102557/10000000 < chance μ (fun i => g i = .inr (some i)) ∧
    yes (retry μ g noPublication 8 []) < 4208/10^12 := by
  have up := (Rat.cast_lt (K := ℝ)).mpr upper
  push_cast at up
  have bound := (failure e tests).trans_lt up
  constructor
  · have comp : chance μ (fun i => g i = .inr (some i)) +
        chance μ (fun i => g i ≠ .inr (some i)) = 1 := by
      unfold chance avg
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← mass μ]
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : g i = .inr (some i) <;>
        simp only [he,ne_eq,not_true_eq_false,if_true,if_false,ite_not,mul_one,mul_zero,add_zero,zero_add]
    linarith only [comp,bound]
  have r : rejectRate μ g ≤ chance μ (fun i => g i ≠ .inr (some i)) := by
    unfold rejectRate chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | skip
    rename_i yes no
    rw [not_ne_iff.mp no] at yes
    exact False.elim (Bool.false_ne_true yes)
  have s : chance μ (fun i => g i = .inr none) ≤ (Rate.scan : ℝ) := by
    have early (i : Pool) (h : g i = .inr none) : (a i).scan = none := by
      simp only [StrictRank.check] at h
      split_ifs at h <;> first | assumption | cases h
    apply le_trans _ (scan e a)
    unfold chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | exact absurd (early _ (by assumption)) (by assumption)
  have tiny : (Rate.scan : ℝ) ≤ 1 / 2^70 := by
    unfold Rate.scan
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  exact lt_of_le_of_lt (allErrors μ g 8 [] (by norm_num) (by norm_num)
    (by positivity) (r.trans bound.le) (s.trans tiny)) (by norm_num)

#print axioms failure
#print axioms publication
end V2.ZK.Honest.Trial.Four
