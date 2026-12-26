import CollisionBound

/-!
# Honest path-collision probability (`CollisionMain`)
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.MultiRho3
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] gather

theorem avg_swap {A B : Type} [Fintype A] [Fintype B] (p : PMF A) (q : PMF B) (g : A → B → ℝ) :
    avg p (fun a => avg q (fun b => g a b)) = avg q (fun b => avg p (fun a => g a b)) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem yes_pure_bool (b : Bool) : yes (PMF.pure b) = if b then 1 else 0 := by
  cases b <;> simp [yes]

/-- Per fixed coins: PathCollision of the model outcome implies a log collision. -/
theorem fresh_fixed_coins (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    (c : Request) (U : Finset Bytes) (a : Coins)
    (hsc : scope (drive e c a (fun _ => (.done (PMF.pure ()) : Game Unit 0 0))
        (8 * widthAttempt) ⇑order.symm (fun _ => none)) ⊆ U) :
    avg (uniformOfFintype (Table U)) (fun u =>
      if PathCollision (resultOf e (Deferred.oracle U start u) c a) then (1 : ℝ) else 0) ≤
    (((8 * widthAttempt : ℕ) : ℝ) * (((8 * widthAttempt : ℕ) : ℝ) - 1) / 2) / (radix : ℝ) := by
  have hb := fill_birthday e c a U (8 * widthAttempt) ⇑order.symm start (fun _ => none) ∅ hsc
    (by intro k hk; simp [start] at hk) (by intro k k' v h1; simp [start] at h1)
    (by intro j k v h1; simp at h1)
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add] at hb
  refine le_trans ?_ hb
  unfold Honest.chance
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases hp : PathCollision (resultOf e (Deferred.oracle U start u) c a)
  · have := pathCollision_finish e a _ hp
    simp only [hp, if_true]
    rw [if_pos]
    exact this
  · simp only [hp, if_false]
    split_ifs <;> norm_num

/-- Coverage of the keys of `drive` for coins in the range of the batch emitter. -/
theorem drive_scope_sub (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    (c : Request) (U : Finset Bytes) (y : AllWords)
    (sub : scope (compileWith π e (flagCalls c)) ⊆ U) :
    scope (drive e c (coinsAt e y) (fun _ => (.done (PMF.pure ()) : Game Unit 0 0))
        (8 * widthAttempt) ⇑order.symm (fun _ => none)) ⊆ U := by
  obtain ⟨w, hw⟩ := exists_emit π e c.publicInput 0 y
  refine Finset.Subset.trans ?_ sub
  refine Finset.Subset.trans ?_ (scope_issue_sub_compile π e c
    (fun y' => restCalls c (decide (PathCollision y')) (nMax - 1)) 0 w)
  rw [hw]
  unfold Online.issue
  exact scope_drive_mono e c (coinsAt e y) _ _ (fun l => by intro x hx; simp [scope] at hx) (8 * widthAttempt) _ _

set_option maxHeartbeats 4000000 in
theorem path_collision_bound (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    (c : Request) (U : Finset Bytes) (sub : scope (compileWith π e (flagCalls c)) ⊆ U) :
    Honest.chance (coins U nMax) (fun z =>
      PathCollision (resultOf e (Deferred.oracle U start z.1) c
        (permSeed π e c.publicInput (Deferred.oracle U start z.1 (List.ofFn c.publicInput.bytes))
          (Deferred.oracle U start z.1) (z.2 0)))) ≤
    seedCost nMax 0 0 0 +
      (((8 * widthAttempt : ℕ) : ℝ) * (((8 * widthAttempt : ℕ) : ℝ) - 1) / 2) / (radix : ℝ) := by
  have hc := reorderCalls π e (flagCalls c) U sub (coins U nMax) rfl 0 0 0 (Nat.zero_le _)
  have h1 := hc (fun b => PMF.pure b)
  have hex : ∀ z : Randomness U nMax,
      executeWith π e (Deferred.oracle U start z.1) (flagCalls c) z.2 =
        PMF.pure (decide (PathCollision (resultOf e (Deferred.oracle U start z.1) c
          (permSeed π e c.publicInput (Deferred.oracle U start z.1 (List.ofFn c.publicInput.bytes))
            (Deferred.oracle U start z.1) (z.2 0))))) := by
    intro z
    unfold flagCalls
    rw [executeWith, visitEq]
    exact executeWith_rest π e _ c _ (nMax - 1) _
  have hreal : yes (((coins U nMax).bind fun z =>
      executeWith π e (Deferred.oracle U start z.1) (flagCalls c) z.2).bind PMF.pure) =
      Honest.chance (coins U nMax) (fun z =>
      PathCollision (resultOf e (Deferred.oracle U start z.1) c
        (permSeed π e c.publicInput (Deferred.oracle U start z.1 (List.ofFn c.publicInput.bytes))
          (Deferred.oracle U start z.1) (z.2 0)))) := by
    rw [PMF.bind_bind, yes_bind]
    unfold Honest.chance
    apply Finset.sum_congr rfl
    intro z _
    beta_reduce
    rw [hex z, PMF.pure_bind, yes_pure_bool]
    simp only [decide_eq_true_eq]
  have hfresh : yes (((uniformOfFintype (Table U)).bind fun u =>
      MultiRho3.independent e (Deferred.oracle U start u) (flagCalls c)).bind PMF.pure) ≤
      (((8 * widthAttempt : ℕ) : ℝ) * (((8 * widthAttempt : ℕ) : ℝ) - 1) / 2) / (radix : ℝ) := by
    have hind : ∀ u : Table U, MultiRho3.independent e (Deferred.oracle U start u) (flagCalls c) =
        (uniformOfFintype AllWords).bind fun y => PMF.pure
          (decide (PathCollision (resultOf e (Deferred.oracle U start u) c (coinsAt e y)))) := by
      intro u
      unfold flagCalls
      rw [MultiRho3.independent]
      congr 1
      funext y
      exact independent_rest _ _ _ _ _
    rw [PMF.bind_bind, yes_bind]
    have : ∀ u : Table U, yes ((MultiRho3.independent e (Deferred.oracle U start u) (flagCalls c)).bind PMF.pure) =
        avg (uniformOfFintype AllWords) (fun y =>
          if PathCollision (resultOf e (Deferred.oracle U start u) c (coinsAt e y)) then (1 : ℝ) else 0) := by
      intro u
      rw [hind u, PMF.bind_bind, yes_bind]
      unfold avg
      apply Finset.sum_congr rfl
      intro y _
      beta_reduce
      rw [PMF.pure_bind, yes_pure_bool]
      simp only [decide_eq_true_eq]
    simp only [this]
    rw [avg_swap]
    apply avg_uniform_le_const
    intro y
    exact fresh_fixed_coins π e c U (coinsAt e y) (drive_scope_sub π e c U y sub)
  have := (abs_le.mp (h1)).2
  rw [hreal] at this
  have hf : yes (((uniformOfFintype (Table U)).bind fun u =>
      MultiRho3.independent e (Deferred.oracle U start u) (flagCalls c)).bind fun b => PMF.pure b) ≤ _ := hfresh
  exact (sub_le_iff_le_add.mp this).trans (by gcongr)

end V2.Complete
