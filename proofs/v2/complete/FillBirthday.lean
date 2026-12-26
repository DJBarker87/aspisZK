import SeedBound

/-!
# Adaptive birthday bound for the honest log (`FillBirthday`)

`fill_birthday`: over a uniform table, the log produced by `fill` for fixed coins `a` and request
`c` contains two entries `(k, v)`, `(k', v)` with `k <> k'` with probability at most
`(m * |S| + m (m - 1) / 2) / radix`, where `m` is the number of events and `S` the keys already
stored. The argument is lazy sampling of each fresh read (`Deferred.read`) with the invariants
`StoreInj` (distinct stored keys have distinct stored values) and `LogIn` (every log entry is stored).
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

attribute [local irreducible] gather

/-- Two log entries with distinct keys and equal values. -/
def LogCollision (l : Log) : Prop :=
  ∃ j j' k k' v, l j = some (k, v) ∧ l j' = some (k', v) ∧ k ≠ k'

/-- Distinct stored keys have distinct stored values. -/
def StoreInj (h : Store) : Prop := ∀ k k' v, h k = some v → h k' = some v → k = k'

/-- Every log entry is stored with its value. -/
def LogIn (h : Store) (l : Log) : Prop := ∀ j k v, l j = some (k, v) → h k = some v

theorem not_logCollision {h : Store} {l : Log} (hi : StoreInj h) (hl : LogIn h l) :
    ¬ LogCollision l := by
  rintro ⟨j, j', k, k', v, h1, h2, hne⟩
  exact hne (hi k k' v (hl j k v h1) (hl j' k' v h2))

theorem chance_eq_yes {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    Honest.chance (uniformOfFintype A) P =
      yes ((uniformOfFintype A).bind fun a => PMF.pure (decide (P a))) := by
  rw [yes_bind]
  unfold Honest.chance
  congr 1
  funext a
  by_cases ha : P a <;> simp [ha, yes]

theorem chance_le_one' {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    Honest.chance (uniformOfFintype A) P ≤ 1 := by
  rw [chance_eq_yes]; exact SimSound3.yes_le_one _

theorem chance_nonneg' {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    0 ≤ Honest.chance (uniformOfFintype A) P := by
  rw [chance_eq_yes]; exact ENNReal.toReal_nonneg

theorem sum_uniform_toReal' {A : Type} [Fintype A] [Nonempty A] :
    ∑ a : A, (uniformOfFintype A a).toReal = 1 := by
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem avg_uniform_le_chance_add' {A : Type} [Fintype A] [Nonempty A]
    (P : A → Prop) (f : A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h1 : ∀ a, f a ≤ 1) (h0 : ∀ a, ¬ P a → f a ≤ C) :
    avg (uniformOfFintype A) f ≤ Honest.chance (uniformOfFintype A) P + C := by
  unfold avg Honest.chance
  have hpt : ∀ a : A, f a ≤ (if P a then (1 : ℝ) else 0) + C := by
    intro a
    by_cases hp : P a
    · rw [if_pos hp]; linarith [h1 a]
    · rw [if_neg hp, zero_add]; exact h0 a hp
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal', one_mul]
  apply le_of_eq
  apply congrArg (· + C)
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a <;> simp [hp]

theorem avg_uniform_le_const {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) (C : ℝ)
    (h : ∀ a, f a ≤ C) : avg (uniformOfFintype A) f ≤ C := by
  unfold avg
  calc ∑ a : A, (uniformOfFintype A a).toReal * f a
      ≤ ∑ a : A, (uniformOfFintype A a).toReal * C :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, sum_uniform_toReal', one_mul]

theorem chance_uniform_card {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    Honest.chance (uniformOfFintype A) P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card A : ℝ) := by
  unfold Honest.chance avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    zero_mul, add_zero, div_eq_mul_inv, mul_comm]

set_option maxRecDepth 100000 in
theorem scope_ask_sub {V : Type} {n r : ℕ} (k : Bytes) (t : Digest → Game V n r) (R : Finset Bytes)
    (h : scope (.ask k t : Game V n (r+1)) ⊆ R) : k ∈ R ∧ ∀ z, scope (t z) ⊆ R := by
  have hs : scope (.ask k t : Game V n (r+1)) = insert k (gather fun z => scope (t z)) := rfl
  rw [hs] at h
  refine ⟨h (Finset.mem_insert_self _ _), fun z x hx => h (Finset.mem_insert_of_mem ?_)⟩
  exact belongs (fun z => scope (t z)) z x hx

/-- Collision-free fresh reads: adaptive birthday for `fill` over a uniform table. -/
theorem fill_birthday (e : Fin orderF ≃ Sound.F) (c : Request) (a : Coins) (R : Finset Bytes) :
    ∀ (m : ℕ) (p : Fin m → Event) (h : Store) (l : Log) (S : Finset Bytes),
      scope (drive e c a (fun _ => (.done (PMF.pure ()) : Game Unit 0 0)) m p l) ⊆ R →
      (∀ k, h k ≠ none → k ∈ S) → StoreInj h → LogIn h l →
      Honest.chance (uniformOfFintype (Table R))
        (fun t => LogCollision (fill e c a (oracle R h t) m p l)) ≤
        ((m : ℝ) * S.card + (m : ℝ) * (m - 1) / 2) / (radix : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro p h l S _ _ hi hl
    have hno : ¬ LogCollision l := not_logCollision hi hl
    have h0 : Honest.chance (uniformOfFintype (Table R))
        (fun t => LogCollision (fill e c a (oracle R h t) 0 p l)) = 0 := by
      unfold Honest.chance avg
      apply Finset.sum_eq_zero
      intro t _
      have : ¬ LogCollision (fill e c a (oracle R h t) 0 p l) := hno
      simp [this]
    rw [h0]
    simp
  | succ m ih =>
    intro p h l S hsc hS hi hl
    let u := next e c a l (p 0)
    let k := askKey c u
    have hdr : drive e c a (fun _ => (.done (PMF.pure ()) : Game Unit 0 0)) (m+1) p l =
        (.ask k (fun z => drive e c a (fun _ => (.done (PMF.pure ()) : Game Unit 0 0)) m
          (Fin.tail p) (record l (p 0) u z)) : Game Unit 0 (0+m+1)) := rfl
    rw [hdr] at hsc
    obtain ⟨hkR, hz⟩ := scope_ask_sub k _ R hsc
    have hrec : ∀ (h' : Store) (z : Digest), (h' k = some z) → LogIn h' l →
        LogIn h' (record l (p 0) u z) := by
      intro h' z hz' hl' j k0 v hj
      by_cases hjp : j = p 0
      · subst hjp
        simp only [record, Function.update_self] at hj
        cases hu : u with
        | none => rw [hu] at hj; simp at hj
        | some b =>
          rw [hu] at hj
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨hb, hv⟩ := hj
          have : k = k0 := by
            show askKey c u = k0
            rw [hu]
            simp only [askKey, Option.getD_some]
            exact hb
          rw [← this, ← hv]; exact hz'
      · simp only [record, Function.update_of_ne hjp] at hj
        exact hl' j k0 v hj
    have hrw : Honest.chance (uniformOfFintype (Table R))
        (fun t => LogCollision (fill e c a (oracle R h t) (m+1) p l)) =
        avg (uniformOfFintype Digest) (fun z => Honest.chance (uniformOfFintype (Table R))
          (fun t => LogCollision (fill e c a (oracle R (save R h k z) t) m (Fin.tail p)
            (record l (p 0) u (Deferred.response R h k z))))) := by
      rw [chance_eq_yes]
      have hr := Deferred.read R h k (fun d H' =>
        (PMF.pure (decide (LogCollision (fill e c a H' m (Fin.tail p) (record l (p 0) u d)))) : PMF Bool))
      refine (congrArg yes hr).trans ?_
      rw [yes_bind]
      unfold avg
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      exact (chance_eq_yes _).symm
    rw [hrw]
    rcases hkh : h k with _ | d0
    · have hresp : ∀ z, Deferred.response R h k z = z := by intro z; simp [Deferred.response, hkh, hkR]
      have hsave : ∀ z, save R h k z = Function.update h k (some z) := by
        intro z; simp [save, hresp]
      simp only [hresp, hsave]
      let C : ℝ := ((m : ℝ) * (S.card + 1) + (m : ℝ) * (m - 1) / 2) / (radix : ℝ)
      have hC : 0 ≤ C := by
        have : (1 : ℝ) ≤ m ∨ m = 0 := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · exact .inr h0
          · exact .inl (by exact_mod_cast h0)
        have hrad : (0 : ℝ) < radix := by unfold radix; positivity
        apply div_nonneg _ hrad.le
        rcases this with h1 | h1
        · have : (0 : ℝ) ≤ (m : ℝ) * (m - 1) := mul_nonneg (by linarith) (by linarith)
          have : (0 : ℝ) ≤ (m : ℝ) * (S.card + 1) := by positivity
          linarith
        · subst h1; simp
      have hbad : Honest.chance (uniformOfFintype Digest) (fun z => ∃ k', h k' = some z) ≤
          (S.card : ℝ) / (radix : ℝ) := by
        rw [chance_uniform_card]
        have hcard : (Finset.univ.filter (fun z : Digest => ∃ k', h k' = some z)).card ≤ S.card := by
          calc _ ≤ (S.image fun k' => (h k').getD 0).card := by
                apply Finset.card_le_card
                intro z hz'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
                obtain ⟨k', hk'⟩ := hz'
                refine Finset.mem_image.mpr ⟨k', hS k' (by simp [hk']), by simp [hk']⟩
            _ ≤ S.card := Finset.card_image_le
        have hfc : Fintype.card Digest = radix := by
          unfold Digest; exact Fintype.card_fin _
        rw [hfc]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by unfold radix; positivity)
      refine (avg_uniform_le_chance_add' (fun z => ∃ k', h k' = some z) _ C hC
        (fun z => chance_le_one' _) ?_).trans ?_
      · intro z hzb
        push_neg at hzb
        have hi' : StoreInj (Function.update h k (some z)) := by
          intro k1 k2 v h1 h2
          by_cases e1 : k1 = k <;> by_cases e2 : k2 = k
          · rw [e1, e2]
          · subst e1
            simp only [Function.update_self, Option.some.injEq] at h1
            rw [Function.update_of_ne e2] at h2
            exact absurd (h1 ▸ h2) (hzb k2)
          · subst e2
            simp only [Function.update_self, Option.some.injEq] at h2
            rw [Function.update_of_ne e1] at h1
            exact absurd (h2 ▸ h1) (hzb k1)
          · rw [Function.update_of_ne e1] at h1
            rw [Function.update_of_ne e2] at h2
            exact hi k1 k2 v h1 h2
        have hS' : ∀ k', Function.update h k (some z) k' ≠ none → k' ∈ insert k S := by
          intro k' hk'
          by_cases e1 : k' = k
          · rw [e1]; exact Finset.mem_insert_self _ _
          · rw [Function.update_of_ne e1] at hk'
            exact Finset.mem_insert_of_mem (hS k' hk')
        have hl0 : LogIn (Function.update h k (some z)) l := by
          intro j k0 v hj
          have := hl j k0 v hj
          have hne : k0 ≠ k := by
            intro hk0; rw [hk0, hkh] at this; cases this
          rw [Function.update_of_ne hne]; exact this
        have hl' := hrec (Function.update h k (some z)) z (by simp) hl0
        have := ih (Fin.tail p) (Function.update h k (some z)) (record l (p 0) u z) (insert k S)
          (hz z) hS' hi' hl'
        refine this.trans ?_
        apply div_le_div_of_nonneg_right _ (by unfold radix; positivity)
        have hc : ((insert k S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith
      · rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        have hrad : (0 : ℝ) < radix := by unfold radix; positivity
        have : (S.card : ℝ) / radix + C = (((m : ℝ) + 1) * S.card + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) / radix := by
          simp only [C]
          field_simp
          ring
        linarith [hbad]
    · have hresp : ∀ z, Deferred.response R h k z = d0 := by intro z; simp [Deferred.response, hkh]
      have hsave : ∀ z, save R h k z = h := by
        intro z
        simp only [save, hresp]
        exact Function.update_eq_self_iff.mpr hkh.symm
      simp only [hresp, hsave]
      have hl' := hrec h d0 hkh hl
      have := ih (Fin.tail p) h (record l (p 0) u d0) S (hz d0) hS hi hl'
      refine (avg_uniform_le_const _ _ (fun _ => this)).trans ?_
      apply div_le_div_of_nonneg_right _ (by unfold radix; positivity)
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith

end V2.Complete
