import d1route.Wallet

noncomputable section
namespace V2Model.PrivD1
open D1Route V2.Redirect2 V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable {h : ℕ} {I V : Type} (μ : PMF (Keys h)) (G : Keys h → Prop)

theorem refusalSum :
    sentinelAbortMass μ G = ∑ x, if G x then 0 else (μ x).toReal := by
  unfold sentinelAbortMass V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
    split_ifs <;> simp [PMF.apply_ne_top])]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G x <;> simp [hx]

theorem passSum :
    1 - sentinelAbortMass μ G = ∑ x, if G x then (μ x).toReal else 0 := by
  rw [refusalSum, ← V2.ZK3.mass μ, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

/-- Positive probability is necessary only for the conditional experiment. -/
theorem usable_iff :
    sentinelAbortMass μ G < 1 ↔ ∃ x ∈ {x | G x}, x ∈ μ.support := by
  rw [← sub_pos, passSum]
  constructor
  · intro pos
    by_contra! bad
    have zero : ∀ x, (if G x then (μ x).toReal else 0) = 0 := by
      intro x
      split
      · next hx => rw [show μ x = 0 from by_contra (bad x hx), ENNReal.toReal_zero]
      · rfl
    simp [zero] at pos
  · rintro ⟨x,hx,mem⟩
    apply Finset.sum_pos' (fun _ _ => by split <;> positivity)
    exact ⟨x,Finset.mem_univ x,by rw [ite_eq_left (show G x from hx)]
                                  exact ENNReal.toReal_pos mem (μ.apply_ne_top x)⟩

variable (ok : sentinelAbortMass μ G < 1)

def posterior : PMF (Keys h) :=
  μ.filter {x | G x} ((usable_iff μ G).mp ok)

theorem posterior_weight (x : Keys h) :
    (1 - sentinelAbortMass μ G) * (posterior μ G ok x).toReal =
      if G x then (μ x).toReal else 0 := by
  have weight : (∑' y, ({x | G x} : Set (Keys h)).indicator μ y).toReal =
      1 - sentinelAbortMass μ G := by
    rw [tsum_fintype, ENNReal.toReal_sum, passSum]
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hy : G y <;> simp [Set.indicator, hy]
    · intro y _
      by_cases hy : G y <;> simp [Set.indicator, hy, PMF.apply_ne_top]
  rw [posterior, PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, weight,
    mul_left_comm, mul_inv_cancel₀ (sub_pos.mpr ok).ne', mul_one]
  by_cases hx : G x <;> simp [Set.indicator, hx]

/-- Equality for every randomised test identifies the conditional law of the
whole transcript. The client need not reach any prescribed payment. -/
theorem condition (d : ∀ x, G x → PMF (Live.CampaignOut I V))
    (T : Keys h × Outcome I V → PMF Bool) :
    yes ((guarded μ G d).bind fun z => if isAbort z then PMF.pure false else T z) =
      (1 - sentinelAbortMass μ G) * yes ((guarded (posterior μ G ok) G d).bind T) := by
  unfold guarded
  rw [PMF.bind_bind, PMF.bind_bind, yes_bind, yes_bind]
  unfold V2.ZK3.avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, posterior_weight]
  by_cases hx : G x
  · simp [hx, PMF.bind_map, Function.comp_def, isAbort]
  · simp [hx, isAbort, yes]

theorem splitCost (a b : ℝ) :
    V2.ZK3.avg μ (fun x => if G x then a else b) =
      (1 - sentinelAbortMass μ G) * a + sentinelAbortMass μ G * b := by
  rw [passSum, refusalSum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G x <;> simp [hx]

#print axioms refusalSum
#print axioms passSum
#print axioms usable_iff
#print axioms posterior_weight
#print axioms condition
#print axioms splitCost
end V2Model.PrivD1
