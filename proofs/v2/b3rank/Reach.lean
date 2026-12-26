import Rank5.Priv.P11.Guard
import Rank5.Priv.P9.Nodes
import b3model.Coupling

noncomputable section
namespace V2Model.B3.Rank
open V2.Sound V2.Sound.RO V2.ZK3 V2.ZK3.Honest
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {T : Type} [Fintype T] [Nonempty T] {n r : ℕ}
abbrev Pool := V2.ZK5.Honest.Trial.Pool
abbrev Enumeration := Fin orderF ≃ F

def miss (e : Enumeration) (i : Pool) :=
  V2.ZK5.StrictRank.check e V2.ZK5.Honest.Trial.Domain.node i ≠ .inr (some i)

def probability (E : Pool → Prop) :=
  V2.ZK5.Honest.chance (V2.ZK5.uniformOfFintype Pool) E

/-- Each attempt that starts has a fresh pool. A scan abort may end a
payment early. The event of reaching the next attempt only implies a miss. -/
structure Trials (T : Type) [Fintype T] [Nonempty T] (n r : ℕ)
    (e : Enumeration) (bad : T → Prop) where
  fixed : T → Prop
  reach : Fin n → ℕ → T → Prop
  pool : Fin n → Fin 8 → T → Pool
  hit : Fin n → Fin 8 → T → Prop
  cover : ∀ t, bad t → fixed t ∨ ∃ j i, hit j i t
  fixedCost : chance (V2.ZK3.uniformOfFintype T) fixed ≤
    (((n : ℝ) * internalOfFree draws)^2 + 126 * n * r) / (radix : ℝ)
  fresh : ∀ j (i : Fin 8) (E : Pool → Prop),
    chance (V2.ZK3.uniformOfFintype T) (fun t => reach j i.val t ∧ E (pool j i t)) =
      chance (V2.ZK3.uniformOfFintype T) (reach j i.val) * probability E
  next : ∀ j (i : Fin 8) t, reach j (i.val + 1) t → reach j i.val t ∧ miss e (pool j i t)
  localCost : ∀ j i, chance (V2.ZK3.uniformOfFintype T) (hit j i) ≤
    chance (V2.ZK3.uniformOfFintype T) (reach j i.val) * (491 * r / (radix : ℝ))

omit [Nonempty T] in
theorem union {J : Type} [Fintype J] (p : PMF T) (E : J → T → Prop) :
    chance p (fun t => ∃ i, E i t) ≤ ∑ i, chance p (E i) := by
  unfold chance avg
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  apply Finset.sum_le_sum
  intro t _
  have nn (i : J) (_ : i ∈ Finset.univ) :
      0 ≤ (p t).toReal * (if E i t then 1 else 0) :=
    mul_nonneg ENNReal.toReal_nonneg (by split <;> simp)
  dsimp only
  split
  · next h =>
    obtain ⟨i,hi⟩ := h
    simpa only [ite_eq_left hi] using Finset.single_le_sum nn (Finset.mem_univ i)
  · rw [mul_zero]
    exact Finset.sum_nonneg nn

variable {e : Enumeration} {bad : T → Prop} (a : Trials T n r e bad)
include a

theorem reaches {c : ℝ} (bound : probability (miss e) ≤ c) (hc : 0 ≤ c)
    (j : Fin n) (i : ℕ) (hi : i < 8) : chance (V2.ZK3.uniformOfFintype T) (a.reach j i) ≤ c^i := by
  induction i with
  | zero =>
    rw [pow_zero, ← V2.ZK3.mass (V2.ZK3.uniformOfFintype T)]
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by dsimp only; split <;> simp)
  | succ i ih =>
    let k : Fin 8 := ⟨i,by omega⟩
    have lower : 0 ≤ chance (V2.ZK3.uniformOfFintype T) (a.reach j i) := by
      apply Finset.sum_nonneg
      intro t _
      exact mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> simp)
    rw [pow_succ]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound lower).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) hc))
    rw [show chance (V2.ZK3.uniformOfFintype T) (a.reach j i) * probability (miss e) = _ from (a.fresh j k (miss e)).symm]
    apply Finset.sum_le_sum
    intro t _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split
    · next h => exact le_of_eq (ite_eq_left (a.next j k t h)).symm
    · split <;> simp

theorem publish (bound : probability (miss e) ≤ (V2.ZK.Honest.Trial.Four.cost : ℝ)) :
    chance (V2.ZK3.uniformOfFintype T) bad ≤ publication n r := by
  let c : ℝ := V2.ZK.Honest.Trial.Four.cost
  have hc : 0 ≤ c := V2.ZK3.Campaign.Seeded.Online.Wire.Joint.four_cost_nonneg
  have per (j : Fin n) : chance (V2.ZK3.uniformOfFintype T) (fun t => ∃ i, a.hit j i t) ≤
      pin3RetryGeom * (491 * r / (radix : ℝ)) := by
    apply (union (V2.ZK3.uniformOfFintype T) (a.hit j)).trans
    unfold pin3RetryGeom
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (a.localCost j i).trans
      (mul_le_mul_of_nonneg_right (reaches a bound hc j i.val i.isLt) (by positivity))
  have both := (union (V2.ZK3.uniformOfFintype T) (fun j t => ∃ i, a.hit j i t)).trans
    (Finset.sum_le_sum fun j _ => per j)
  apply (subdivide (V2.ZK3.uniformOfFintype T) a.cover a.fixedCost both).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold publication
  apply le_of_eq
  ring

#print axioms reaches
#print axioms publish
end V2Model.B3.Rank
