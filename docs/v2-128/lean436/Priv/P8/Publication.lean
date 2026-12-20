import Priv.P8.Upper
import Priv.P7.Rank

noncomputable section
namespace V2.ZK.Honest.Trial
open PMF Sound Sound.RO
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
variable {E : Type} (e : Fin orderF ≃ F) (node : Line₁ → M)
local notation "μ" => uniformOfFintype Pool
local notation "d" => model e node

theorem predictWords {n : ℕ} (j : Fin n ↪ Fin 22) :
    Predict μ (fun i k => value e (j k) i.2) (V2.Sound.atom : ℝ) := by
  intro k f blind
  apply sections
  intro x
  simp_rw [eq_comm (a := f _)]
  exact predict e (j k) (fun t => f (x,t)) fun t u eq =>
    blind _ _ fun l h => congrArg (reduce e) (eq _ (fun a => h.ne (j.injective a.symm)))

def ranks (p : V2.ZK.Concrete.Points) :=
  (Concrete.traceMatrix p).rank = 119 ∧ 209 ≤ (Concrete.helperMatrix p).rank ∧
  91 ≤ (Concrete.maskW p).rank ∧ (Concrete.unrestricted p).rank ≤ 209

theorem ready (i : Pool) (hc : (d i).circle ≠ none) (hs : (d i).scan ≠ none)
    (ok : ¬Helpers.singular μ (helpers e) i) (r : ranks (pointsOf e node (remaining i))) :
    (d i).ready := by
  obtain ⟨t,h,m,u⟩ := r
  obtain ⟨lo,hi,_⟩ := Concrete.rankInterval _ (Concrete.helperPairOnto e node i ok) h m u
  exact Concrete.publish _ hc hs t lo hi

local notation "a₀" => (V2.Sound.atom : ℝ)
local notation "c₀" => (V2.Sound.accepted : ℝ)
local notation "p₀" => (V2.Sound.base : ℝ)
local notation "b₀" => (Rate.density : ℝ)

theorem fromRanks
    (lines : Screen μ M E 21 128520 (1/(2097152-20)))
    (trace : Screen μ M E 65 15870 (b₀/p₀))
    (helper : Screen μ F E 18 47770 c₀)
    (mask : Screen μ F E 18 70386 c₀)
    (hl : Chain lines) (ht : Chain trace) (hh : Chain helper) (hm : Chain mask)
    (cert : ∀ i, (d i).circle ≠ none → (d i).scan ≠ none →
      ¬Chain.fails lines i → ¬Chain.fails trace i → ¬Chain.fails helper i →
      ¬Chain.fails mask i → ranks (pointsOf e node (remaining i))) :
    9387089/10000000 < chance μ (fun i => guard d i = .inr (some i)) ∧
    yes (retry μ (guard d) noPublication 8 []) < 1992/10^13 := by
  have hc : 0 ≤ c₀ := by exact_mod_cast V2.Sound.accepted_bound.1
  have hb : (0:ℝ) < p₀ := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 200) V2.Sound.base_lower
  have hd : 0 ≤ b₀ := by unfold Rate.density; push_cast; positivity
  let bad := fun i => Screen.fails μ lines i ∨ Screen.fails μ trace i ∨
    Screen.fails μ helper i ∨ Screen.fails μ mask i ∨ Helpers.singular μ (helpers e) i
  have union : chance μ bad ≤ (Rate.delta : ℝ) := by
    have x := subdivide μ (bad := fun i => Screen.fails μ mask i ∨ Helpers.singular μ (helpers e) i)
      (fun _ h => h) (roots μ mask hc) (determinant μ (helpers e))
    have y := subdivide μ (bad := fun i => Screen.fails μ helper i ∨ Screen.fails μ mask i ∨
      Helpers.singular μ (helpers e) i) (fun _ h => h) (roots μ helper hc) x
    have z := subdivide μ (bad := fun i => Screen.fails μ trace i ∨ Screen.fails μ helper i ∨
      Screen.fails μ mask i ∨ Helpers.singular μ (helpers e) i)
      (fun _ h => h) (roots μ trace (div_nonneg hd hb.le)) y
    apply le_trans (subdivide μ (bad := bad) (fun _ h => h) (roots μ lines (by norm_num)) z)
    unfold Rate.delta Rate.line Rate.trace
    push_cast
    exact le_of_eq (by ring)
  have same : trial e d = d := by
    funext w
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
    exact hi ((publishes d i i).mpr ⟨ready e node i h1 h2 g
      (cert i h1 h2 (mt (hl.firstRoot i).mp a) (mt (ht.firstRoot i).mp b)
        (mt (hh.firstRoot i).mp j) (mt (hm.firstRoot i).mp f)),rfl⟩)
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

#print axioms predictWords
#print axioms ready
#print axioms fromRanks
end V2.ZK.Honest.Trial
