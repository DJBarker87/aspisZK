import privd1.Bounds

noncomputable section
namespace V2Model.PrivD1
open D1Route Redirect3 FG V2.Redirect2 V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k : ℕ} {I V : Type} (g : Game d1 I V h n r k)
  (W : D1Route.Wallet g) (μ : PMF (Keys h))
local notation "G" => good g W
local notation "δ" => sentinelAbortMass μ G
local notation "Test" => Keys h × Outcome I V → PMF Bool

private theorem cancel (T : Test) (ok : δ < 1) :
    let ν := posterior μ G ok
    yes ((run g W μ).bind T) - yes ((matched g W μ).bind T) =
      (1-δ) * (yes ((run g W ν).bind T) - yes ((matched g W ν).bind T)) := by
  intro ν
  rw [mul_sub, ← condition μ G ok (dist g W) T,
    ← condition μ G ok (fun x _ => Pin.simulated g x) T]
  unfold run D1Route.matched guarded
  simp only [PMF.bind_bind,yes_bind,V2.ZK3.avg,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G x
  · simp [hx,PMF.bind_map,Function.comp_def,isAbort]
  · simp [hx]

theorem matched_iff (ok : δ < 1) (b : ℝ) :
    let ν := posterior μ G ok
    Close (run g W μ) (matched g W μ) ((1-δ)*b) ↔
      Close (run g W ν) (matched g W ν) b := by
  intro ν
  unfold Close
  apply forall_congr'
  intro T
  rw [cancel g W μ T ok, abs_mul, abs_of_pos (sub_pos.mpr ok)]
  exact mul_le_mul_iff_right₀ (sub_pos.mpr ok)

/-- The joint law retains the keys. On failed keys a test can choose the
sign of the refusal contribution without affecting its behaviour elsewhere. -/
private def extendTest (T : Test) (a b : Bool) : Test :=
  fun z => if G z.1 then T z else PMF.pure (if isAbort z then a else b)

private theorem shift (T : Test) (a b : Bool) :
    let test := extendTest g W T a b
    yes ((run g W μ).bind test) - yes ((alwaysRun g μ).bind test) =
      (yes ((run g W μ).bind T) - yes ((matched g W μ).bind T)) +
        δ * (yes (PMF.pure a) - yes (PMF.pure b)) := by
  intro test
  unfold run D1Route.matched guarded alwaysRun
  simp only [PMF.bind_bind,yes_bind,V2.ZK3.avg,← Finset.sum_sub_distrib,
    refusalSum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G x
  · simp [hx,test,extendTest,PMF.bind_map,Function.comp_def]
  · simp [hx,test,extendTest,PMF.bind_map,Function.comp_def,isAbort,mul_sub]

theorem always_iff (b : ℝ) :
    Close (run g W μ) (alwaysRun g μ) (b+δ) ↔
      Close (run g W μ) (matched g W μ) b := by
  constructor
  · intro c T
    have upper := c (extendTest g W T true false)
    have lower := c (extendTest g W T false true)
    rw [shift] at upper lower
    have t : yes (PMF.pure true) = 1 := by simp [yes]
    have f : yes (PMF.pure false) = 0 := by simp [yes]
    rw [t,f,sub_zero,mul_one] at upper
    rw [t,f,zero_sub,mul_neg_one] at lower
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp upper).2,(abs_le.mp lower).1])
  · intro c
    apply c.trans
    have mix := mixture μ
      (fun x => if hx : G x then (Pin.simulated g x).map fun out => (x,Outcome.run out)
        else PMF.pure (x,Outcome.sentinelAbort))
      (fun x => (Pin.simulated g x).map fun out => (x,Outcome.run out))
      (fun x => if G x then 0 else 1) (fun x => by
        by_cases hx : G x
        · rw [dite_eq_left hx,ite_eq_left hx]
          exact Close.same _
        · rw [ite_eq_right hx]
          exact Close.one _ _)
    rw [splitCost,mul_zero,zero_add,mul_one] at mix
    exact mix

theorem distance (ok : δ < 1) (b : ℝ) :
    let ν := posterior μ G ok
    Close (run g W μ) (alwaysRun g μ) (δ + (1-δ)*b) ↔
      Close (run g W ν) (matched g W ν) b := by
  rw [add_comm δ,always_iff]
  exact matched_iff g W μ ok b

#print axioms matched_iff
#print axioms always_iff
#print axioms distance
end V2Model.PrivD1
