import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Fin

/-!
# F2IdealKeyRecovery — key recovery in the random-oracle model, proved

Job f2-restate, 10 December 2026.  Result record: `docs/end-to-end/F2-RESTATE-RESULT.md`.

This module is generic (Mathlib only).  It proves the key-recovery bound of assumption N1 part 1
(`E2EWitnessHardnessN1.N1KeyRecovery`) as a THEOREM in the random-oracle model for the key
derivation:

* the key-derivation function is a uniformly random function `F : K × Z → Y`
  (`ownerKey nk = F (nk, z_own)`, `nullifierHash nk s = F (nk, z_s)`; every input of the
  derivation carries the key in its key slot, `Z` is the rest of the input);
* the secret key `k` is uniform on the finite set `K`, independent of `F`;
* the algorithm is a query program (`QProg`) that receives the whole slice `fun z => F (k, z)`
  (that is: the owner key and the nullifier for EVERY salt, which is at least what N1 gives) and
  may query `F` adaptively at most `N` times;
* it wins if its output equals `k`.

`ideal_key_recovery_count`: the number of winning pairs `(k, F)` is at most `(N + 1) · |K × Z → Y|`,
so `ideal_key_recovery_prob`: the winning probability is at most `(N + 1)/|K|`.

Proof (the textbook argument, formalised): swap the values of `F` and of an independent uniform
`G` on the slice of `k`; the swap is a bijection of pairs, so the law is unchanged.  After the swap,
the challenge comes from `G` and the oracle agrees with `F` off the slice of `k`, so the run is the
same until the program queries a point of the slice of `k` (`run_agree`, `touch_transfer`).  In the
swapped world the challenge's law no longer depends on `k` (a second bijection, renaming the slice
of `k` to the slice of a fixed `k0`), and one run touches at most `N` keys by queries and one by its
output, so summing over `k` gives at most `N + 1`.

No assumption, no `sorry`, no `axiom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AspisE2E.IdealKeyRecovery

open Classical
open scoped BigOperators

/-! ## 1. Query programs -/

/-- A query program over an oracle `X → Y` that returns an `R`. -/
inductive QProg (X Y R : Type) where
  | ret : R → QProg X Y R
  | query : X → (Y → QProg X Y R) → QProg X Y R

variable {X Y R : Type}

/-- The result of running `p` against the oracle `F`. -/
def run (F : X → Y) : QProg X Y R → R
  | .ret r => r
  | .query x k => run F (k (F x))

/-- The points that `p` queries when run against `F`, in order. -/
def qs (F : X → Y) : QProg X Y R → List X
  | .ret _ => []
  | .query x k => x :: qs F (k (F x))

/-- Two oracles that agree off a set `S` give the same run, and the same queries, as long as the
run against the first oracle never queries a point of `S`. -/
theorem run_agree (F F' : X → Y) (S : X → Prop) (hagree : ∀ x, ¬ S x → F x = F' x) :
    ∀ p : QProg X Y R, (∀ x ∈ qs F p, ¬ S x) → run F p = run F' p ∧ qs F p = qs F' p := by
  intro p
  induction p with
  | ret r => intro _; exact ⟨rfl, rfl⟩
  | query x k ih =>
    intro h
    have hx : ¬ S x := h x (by simp [qs])
    have hF : F x = F' x := hagree x hx
    have hrest : ∀ y ∈ qs F (k (F x)), ¬ S y := fun y hy => h y (by simp [qs, hy])
    obtain ⟨h1, h2⟩ := ih (F x) hrest
    refine ⟨?_, ?_⟩
    · simp only [run]; rw [h1, hF]
    · simp only [qs]; rw [h2, hF]

/-- If the run against `F` queries a point of `S`, so does the run against any oracle that agrees
with `F` off `S`. -/
theorem touch_transfer (F F' : X → Y) (S : X → Prop) (hagree : ∀ x, ¬ S x → F x = F' x) :
    ∀ p : QProg X Y R, (∃ x ∈ qs F p, S x) → (∃ x ∈ qs F' p, S x) := by
  intro p
  induction p with
  | ret r => intro h; simp [qs] at h
  | query x k ih =>
    intro h
    by_cases hx : S x
    · exact ⟨x, by simp [qs], hx⟩
    · have hF : F x = F' x := hagree x hx
      obtain ⟨y, hy, hSy⟩ := h
      simp only [qs, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact (hx hSy).elim
      · obtain ⟨z, hz, hSz⟩ := ih (F x) ⟨y, hy, hSy⟩
        refine ⟨z, ?_, hSz⟩
        simp only [qs, List.mem_cons]
        rw [← hF]
        exact Or.inr hz

/-! ## 2. The key-recovery game in the random-oracle model -/

variable {K Z : Type}

/-- The slice of `F` at key `k`: everything the derivation reveals about `k`. -/
def slice (F : K × Z → Y) (k : K) : Z → Y := fun z => F (k, z)

/-- The key-recovery algorithm wins on key `k` and oracle `F`. -/
def Win (A : (Z → Y) → QProg (K × Z) Y K) (k : K) (F : K × Z → Y) : Prop :=
  run F (A (slice F k)) = k

/-- The run with oracle `F` and challenge `c` touches key `k`: it queries a point of the slice of
`k`, or it outputs `k`. -/
def Touch (A : (Z → Y) → QProg (K × Z) Y K) (k : K) (F : K × Z → Y) (c : Z → Y) : Prop :=
  (∃ x ∈ qs F (A c), x.1 = k) ∨ run F (A c) = k

/-- `F` with its slice at `k` replaced by `G`'s. -/
noncomputable def mix (k : K) (F G : K × Z → Y) : K × Z → Y := fun x => if x.1 = k then G x else F x

theorem mix_involutive (k : K) :
    Function.Involutive (fun p : (K × Z → Y) × (K × Z → Y) => (mix k p.1 p.2, mix k p.2 p.1)) := by
  intro p
  ext x <;> by_cases h : x.1 = k <;> simp only [mix, h, ite_true, ite_false]

/-- Pointwise step: a win in the real world (oracle `F`, challenge from `F`) is a touch in the
swapped world (oracle `mix k F G`, challenge from `mix k G F`). -/
theorem win_imp_touch_mix (A : (Z → Y) → QProg (K × Z) Y K) (k : K) (F G : K × Z → Y)
    (h : Win A k F) : Touch A k (mix k F G) (slice (mix k G F) k) := by
  have hc : slice (mix k G F) k = slice F k := by
    funext z; simp only [slice, mix, ite_true]
  rw [hc]
  have hagree : ∀ x : K × Z, ¬ (x.1 = k) → F x = mix k F G x := by
    intro x hx; simp only [mix, hx, ite_false]
  by_cases ht : ∃ x ∈ qs F (A (slice F k)), x.1 = k
  · exact Or.inl (touch_transfer F (mix k F G) (fun x => x.1 = k) hagree _ ht)
  · have hno : ∀ x ∈ qs F (A (slice F k)), ¬ (x.1 = k) := fun x hx hk => ht ⟨x, hx, hk⟩
    obtain ⟨hr, _⟩ := run_agree F (mix k F G) (fun x => x.1 = k) hagree _ hno
    exact Or.inr (hr ▸ h)

/-- Indicator as a natural number. -/
noncomputable def ind (P : Prop) : ℕ := if P then 1 else 0

theorem ind_le_of_imp {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]

variable [Fintype K] [Fintype Z] [Fintype Y]

/-- Renaming the slice of `k` to the slice of `k0` is a bijection of oracles. -/
noncomputable def renameEquiv (k k0 : K) : (K × Z → Y) ≃ (K × Z → Y) :=
  Equiv.arrowCongr ((Equiv.swap k k0).prodCongr (Equiv.refl Z)) (Equiv.refl Y)

theorem slice_rename (k k0 : K) (G : K × Z → Y) :
    slice ((renameEquiv k k0).symm G) k0 = slice G k := by
  funext z
  simp [slice, renameEquiv, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]

/-- Step (a)+(b)+(c): for each key, the real winning count times `|Ω|` is at most the number of
pairs `(F, G)` on which the run with oracle `F` and challenge from `G` touches the key. -/
theorem win_count_le_touch (A : (Z → Y) → QProg (K × Z) Y K) (k : K) :
    Fintype.card (K × Z → Y) * (∑ F : K × Z → Y, ind (Win A k F)) ≤
      ∑ p : (K × Z → Y) × (K × Z → Y), ind (Touch A k p.1 (slice p.2 k)) := by
  rw [Finset.mul_sum]
  have e1 : ∀ F : K × Z → Y, Fintype.card (K × Z → Y) * ind (Win A k F) =
      ∑ G : K × Z → Y, ind (Win A k F) := by
    intro F; simp [Finset.sum_const, Finset.card_univ]
  simp only [e1]
  rw [← Fintype.sum_prod_type' (f := fun F G => ind (Win A k F))]
  let σ : (K × Z → Y) × (K × Z → Y) → (K × Z → Y) × (K × Z → Y) :=
    fun p => (mix k p.1 p.2, mix k p.2 p.1)
  have hσ : Function.Involutive σ := mix_involutive k
  calc ∑ p : (K × Z → Y) × (K × Z → Y), ind (Win A k p.1)
      ≤ ∑ p : (K × Z → Y) × (K × Z → Y), ind (Touch A k (σ p).1 (slice (σ p).2 k)) := by
        apply Finset.sum_le_sum
        intro p _
        exact ind_le_of_imp (win_imp_touch_mix A k p.1 p.2)
    _ = ∑ p : (K × Z → Y) × (K × Z → Y), ind (Touch A k p.1 (slice p.2 k)) :=
        Fintype.sum_equiv hσ.toPerm _ _ (fun _ => rfl)

/-- Step (d): the touching count for key `k` equals the touching count with the challenge taken
from the slice of a fixed key `k0`. -/
theorem touch_count_rename (A : (Z → Y) → QProg (K × Z) Y K) (k k0 : K) :
    ∑ p : (K × Z → Y) × (K × Z → Y), ind (Touch A k p.1 (slice p.2 k)) =
      ∑ p : (K × Z → Y) × (K × Z → Y), ind (Touch A k p.1 (slice p.2 k0)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro F _
  refine Fintype.sum_equiv (renameEquiv k k0).symm _ _ ?_
  intro G
  show ind (Touch A k F (slice G k)) = ind (Touch A k F (slice ((renameEquiv k k0).symm G) k0))
  rw [slice_rename]

/-- Step (e): one run touches at most `N + 1` keys. -/
theorem touch_keys_le (A : (Z → Y) → QProg (K × Z) Y K) (F : K × Z → Y) (c : Z → Y) (N : Nat)
    (hN : (qs F (A c)).length ≤ N) :
    ∑ k : K, ind (Touch A k F c) ≤ N + 1 := by
  let S : Finset K := ((qs F (A c)).map Prod.fst).toFinset ∪ {run F (A c)}
  have hsub : ∀ k : K, ind (Touch A k F c) ≤ ind (k ∈ S) := by
    intro k
    apply ind_le_of_imp
    rintro (⟨x, hx, rfl⟩ | h)
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h.symm)
  calc ∑ k : K, ind (Touch A k F c) ≤ ∑ k : K, ind (k ∈ S) := Finset.sum_le_sum (fun k _ => hsub k)
    _ = ∑ k ∈ S, ind (k ∈ S) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro k _ hk
        simp only [ind, hk, ite_false]
    _ = ∑ k ∈ S, 1 := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [ind, hk, ite_true]
    _ = S.card := by simp
    _ ≤ ((qs F (A c)).map Prod.fst).toFinset.card + ({run F (A c)} : Finset K).card :=
        Finset.card_union_le _ _
    _ ≤ (qs F (A c)).length + 1 := by
        have := List.toFinset_card_le ((qs F (A c)).map Prod.fst)
        simp only [List.length_map] at this
        simp only [Finset.card_singleton]
        omega
    _ ≤ N + 1 := by omega

/-- **Key recovery in the random-oracle model (counting form).**  For every query program that
makes at most `N` oracle queries on every oracle and every challenge, the number of pairs
`(k, F)` on which it recovers `k` from the slice of `F` at `k` is at most `(N + 1) |K × Z → Y|`. -/
theorem ideal_key_recovery_count (A : (Z → Y) → QProg (K × Z) Y K) (N : Nat)
    (hN : ∀ (c : Z → Y) (F : K × Z → Y), (qs F (A c)).length ≤ N) :
    ∑ k : K, ∑ F : K × Z → Y, ind (Win A k F) ≤ (N + 1) * Fintype.card (K × Z → Y) := by
  set Ω := K × Z → Y
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k0⟩⟩
  · simp
  have hmul : Fintype.card Ω * (∑ k : K, ∑ F : Ω, ind (Win A k F)) ≤
      Fintype.card Ω * ((N + 1) * Fintype.card Ω) := by
    rw [Finset.mul_sum]
    calc ∑ k : K, Fintype.card Ω * ∑ F : Ω, ind (Win A k F)
        ≤ ∑ k : K, ∑ p : Ω × Ω, ind (Touch A k p.1 (slice p.2 k0)) := by
          apply Finset.sum_le_sum
          intro k _
          rw [← touch_count_rename A k k0]
          exact win_count_le_touch A k
      _ = ∑ p : Ω × Ω, ∑ k : K, ind (Touch A k p.1 (slice p.2 k0)) := Finset.sum_comm
      _ ≤ ∑ p : Ω × Ω, (N + 1) :=
          Finset.sum_le_sum (fun p _ => touch_keys_le A p.1 (slice p.2 k0) N (hN _ _))
      _ = Fintype.card Ω * ((N + 1) * Fintype.card Ω) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]; ring
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h0
    simp
  · exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Key recovery in the random-oracle model (probability form).**  With `k` uniform on `K` and
`F` uniform on `K × Z → Y`, independent, the winning probability is at most `(N + 1)/|K|`. -/
theorem ideal_key_recovery_prob (A : (Z → Y) → QProg (K × Z) Y K) (N : Nat)
    (hN : ∀ (c : Z → Y) (F : K × Z → Y), (qs F (A c)).length ≤ N) :
    ((∑ k : K, ∑ F : K × Z → Y, ind (Win A k F) : ℕ) : ℚ) /
        ((Fintype.card K : ℚ) * (Fintype.card (K × Z → Y) : ℚ)) ≤
      ((N : ℚ) + 1) / (Fintype.card K : ℚ) := by
  have h := ideal_key_recovery_count A N hN
  have hq : ((∑ k : K, ∑ F : K × Z → Y, ind (Win A k F) : ℕ) : ℚ) ≤
      ((N : ℚ) + 1) * (Fintype.card (K × Z → Y) : ℚ) := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos (Fintype.card K) with hK | hK
  · simp [hK]
  rcases Nat.eq_zero_or_pos (Fintype.card (K × Z → Y)) with hO | hO
  · simp only [hO, Nat.cast_zero, mul_zero, div_zero]; positivity
  have hKq : (0 : ℚ) < (Fintype.card K : ℚ) := by exact_mod_cast hK
  have hOq : (0 : ℚ) < (Fintype.card (K × Z → Y) : ℚ) := by exact_mod_cast hO
  rw [div_le_div_iff₀ (mul_pos hKq hOq) hKq]
  nlinarith

/-- Non-vacuity of the counting hypothesis: the constant guess makes no query. -/
theorem constGuess_count (g : K) (c : Z → Y) (F : K × Z → Y) :
    (qs F ((fun _ => QProg.ret g : (Z → Y) → QProg (K × Z) Y K) c)).length ≤ 0 := by
  simp [qs]

end AspisE2E.IdealKeyRecovery

#print axioms AspisE2E.IdealKeyRecovery.run_agree
#print axioms AspisE2E.IdealKeyRecovery.touch_transfer
#print axioms AspisE2E.IdealKeyRecovery.ideal_key_recovery_count
#print axioms AspisE2E.IdealKeyRecovery.ideal_key_recovery_prob
