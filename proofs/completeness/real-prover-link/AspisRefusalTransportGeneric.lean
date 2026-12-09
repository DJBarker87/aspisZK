import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Generic Transport Lemmas for Completeness Random-Oracle Transport

Mathlib-only module providing:
1. Finite uniform expectation `uMean` and pointwise density-ratio transport (`uMean_comp_le_of_density`).
2. Exact modulo-reduction fiber bounds and exact `pin3` multiplicative bias constants:
   - `cQ_pin3 = P^4 * (2^256 / P^4 + 1) / 2^256 ≤ 1 + 1 / 2^132` (per `QM31` challenge)
   - `cE_pin3 = 257 * P^8 / 2^256 ≤ 257 / 256` (per `WideE` challenge, both `ordinary` and `gamma`)
   - `transportC_pin3 = cQ_pin3 ^ 14 * cE_pin3 ^ 4 ≤ 127 / 125`
3. Permutation-symmetry proof for 64-word → 22-distinct-index query scanning:
   exact uniformity conditioned on non-exhaustion (`c_queries = 1`).
4. Rejection-sampler stream exhaustion recurrence and exact uniform word-tape bound:
   `≤ n / 2^496` (`21345 / 2^496` for masks, `4096 / 2^496 = 1 / 2^484` for zero-factor `d`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
open scoped BigOperators
open Finset

namespace AspisCPT.Generic

attribute [local instance] Classical.propDecidable

/-! ## 1. Finite Uniform Mean and Density-Ratio Transport -/

def ind (P : Prop) : ℚ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind
  split_ifs with hp hq
  · exact le_rfl
  · exact absurd (h hp) hq
  · norm_num
  · exact le_rfl

theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  unfold ind
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

def uMean {α : Type*} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ x : α, f x) / (Fintype.card α : ℚ)

theorem uMean_congr {α : Type*} [Fintype α] {f g : α → ℚ} (h : ∀ x, f x = g x) :
    uMean f = uMean g := by
  unfold uMean; congr 1; exact Finset.sum_congr rfl (fun x _ => h x)

theorem uMean_nonneg {α : Type*} [Fintype α] {f : α → ℚ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ uMean f := by
  unfold uMean
  exact div_nonneg (Finset.sum_nonneg (fun x _ => h x)) (Nat.cast_nonneg _)

theorem uMean_mono {α : Type*} [Fintype α] {f g : α → ℚ} (h : ∀ x, f x ≤ g x) :
    uMean f ≤ uMean g := by
  unfold uMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem uMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℚ) :
    uMean (fun _ : α => c) = c := by
  unfold uMean
  have hne : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hne]

theorem uMean_add {α : Type*} [Fintype α] (f g : α → ℚ) :
    uMean (fun x => f x + g x) = uMean f + uMean g := by
  unfold uMean
  rw [Finset.sum_add_distrib, add_div]

theorem uMean_const_mul {α : Type*} [Fintype α] (c : ℚ) (f : α → ℚ) :
    uMean (fun x => c * f x) = c * uMean f := by
  unfold uMean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem uMean_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    uMean (fun x => f (e x)) = uMean f := by
  unfold uMean
  rw [Equiv.sum_comp e, Fintype.card_congr e]

theorem uMean_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    uMean (fun p : α × β => f p.1 p.2) = uMean (fun a => uMean (f a)) := by
  simp only [uMean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.sum_div, div_div]
  congr 1; ring

theorem uMean_ind_eq_card_div {α : Type*} [Fintype α] (P : α → Prop) :
    uMean (fun x => ind (P x)) = ((Finset.univ.filter P).card : ℚ) / (Fintype.card α : ℚ) := by
  unfold uMean ind
  congr 1
  simp [Finset.sum_boole]

/-- Core density-ratio transport: if `f : A → X` hits every point `y : X` with probability
at most `c / |X|`, then for every non-negative `g : X → ℚ`, `E[g (f a)] ≤ c * E[g y]`. -/
theorem uMean_comp_le_of_density {A X : Type*} [Fintype A] [Fintype X]
    (f : A → X) (c : ℚ)
    (hdens : ∀ y : X, uMean (fun a => ind (f a = y)) ≤ c / (Fintype.card X : ℚ))
    (g : X → ℚ) (hg : ∀ y, 0 ≤ g y) :
    uMean (fun a => g (f a)) ≤ c * uMean g := by
  have hsum : ∀ a : A, g (f a) = ∑ y : X, g y * ind (f a = y) := by
    intro a
    rw [Finset.sum_eq_single (f a)]
    · simp [ind]
    · intro y _ hy
      simp [ind, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc uMean (fun a => g (f a))
      = (∑ a : A, ∑ y : X, g y * ind (f a = y)) / (Fintype.card A : ℚ) := by
          unfold uMean; congr 1; exact Finset.sum_congr rfl (fun a _ => hsum a)
    _ = (∑ y : X, ∑ a : A, g y * ind (f a = y)) / (Fintype.card A : ℚ) := by
          rw [Finset.sum_comm]
    _ = ∑ y : X, g y * uMean (fun a => ind (f a = y)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          unfold uMean
          rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ ∑ y : X, g y * (c / (Fintype.card X : ℚ)) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          exact mul_le_mul_of_nonneg_left (hdens y) (hg y)
    _ = c * uMean g := by
          unfold uMean
          rw [← Finset.sum_mul]
          ring

/-- Fiber-cardinality form of density-ratio transport. -/
theorem uMean_comp_le_of_fiber_card {A X : Type*} [Fintype A] [Fintype X] [Nonempty X]
    (f : A → X) (K : ℕ)
    (hcard : ∀ y : X, (Finset.univ.filter (fun a : A => f a = y)).card ≤ K)
    (g : X → ℚ) (hg : ∀ y, 0 ≤ g y) :
    uMean (fun a => g (f a)) ≤
      (((Fintype.card X : ℚ) * (K : ℚ)) / (Fintype.card A : ℚ)) * uMean g := by
  apply uMean_comp_le_of_density f (((Fintype.card X : ℚ) * (K : ℚ)) / (Fintype.card A : ℚ))
  · intro y
    rw [uMean_ind_eq_card_div]
    have hX : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hdiv : ((Fintype.card X : ℚ) * (K : ℚ)) / (Fintype.card A : ℚ) / (Fintype.card X : ℚ) =
        (K : ℚ) / (Fintype.card A : ℚ) := by
      field_simp [hX]
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard y) (Nat.cast_nonneg _)
  · exact hg

/-- Exact uniform pushforward: if every fiber of `f : A → X` has equal cardinality `K`
with `K * |X| = |A|`, then `uMean (g ∘ f) = uMean g`. -/
theorem uMean_comp_eq_of_regular {A X : Type*} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (f : A → X) (K : ℕ)
    (hcard : ∀ y : X, (Finset.univ.filter (fun a : A => f a = y)).card = K)
    (hKA : K * Fintype.card X = Fintype.card A)
    (g : X → ℚ) :
    uMean (fun a => g (f a)) = uMean g := by
  have hsum : ∀ a : A, g (f a) = ∑ y : X, g y * ind (f a = y) := by
    intro a
    rw [Finset.sum_eq_single (f a)]
    · simp [ind]
    · intro y _ hy; simp [ind, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hKAq : (K : ℚ) * (Fintype.card X : ℚ) = (Fintype.card A : ℚ) := by exact_mod_cast hKA
  calc uMean (fun a => g (f a))
      = (∑ y : X, g y * ((Finset.univ.filter (fun a : A => f a = y)).card : ℚ)) /
          (Fintype.card A : ℚ) := by
            unfold uMean; congr 1
            calc ∑ a : A, g (f a)
                = ∑ a : A, ∑ y : X, g y * ind (f a = y) :=
                    Finset.sum_congr rfl (fun a _ => hsum a)
              _ = ∑ y : X, ∑ a : A, g y * ind (f a = y) := Finset.sum_comm
              _ = ∑ y : X, g y * ((Finset.univ.filter (fun a : A => f a = y)).card : ℚ) := by
                    refine Finset.sum_congr rfl (fun y _ => ?_)
                    rw [← Finset.mul_sum]; congr 1; simp [ind, Finset.sum_boole]
    _ = (∑ y : X, g y * (K : ℚ)) / (Fintype.card A : ℚ) := by
          congr 1; exact Finset.sum_congr rfl (fun y _ => by rw [hcard y])
    _ = ((∑ y : X, g y) * (K : ℚ)) / ((K : ℚ) * (Fintype.card X : ℚ)) := by
          rw [← Finset.sum_mul, hKAq]
    _ = uMean g := by
          unfold uMean
          have hK0 : (K : ℚ) ≠ 0 := by
            intro hK; rw [hK, zero_mul] at hKAq; exact hA hKAq.symm
          field_simp [hK0, hX]

/-! ## 2. Modulo Reduction Fiber Bounds & Exact `pin3` Constants -/

theorem mod_fiber_card_le (B n : ℕ) (hn : 0 < n) (y : Fin n) :
    (Finset.univ.filter (fun x : Fin B => x.val % n = y.val)).card ≤ B / n + 1 := by
  let f : {x : Fin B // x.val % n = y.val} → Fin (B / n + 1) :=
    fun x => ⟨x.val.val / n, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt x.val.isLt))⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext; apply Fin.ext
    have hd : a.val.val / n = b.val.val / n := congrArg Fin.val hab
    calc a.val.val
        = n * (a.val.val / n) + a.val.val % n := (Nat.div_add_mod _ _).symm
      _ = n * (b.val.val / n) + b.val.val % n := by rw [hd, a.property, b.property]
      _ = b.val.val := Nat.div_add_mod _ _
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_subtype] using hc

theorem mod_exact_uniform_card (k n : ℕ) (hn : 0 < n) (y : Fin n) :
    (Finset.univ.filter (fun x : Fin (k * n) => x.val % n = y.val)).card = k := by
  let e : Fin k ≃ {x : Fin (k * n) // x.val % n = y.val} :=
    { toFun := fun q =>
        ⟨⟨q.val * n + y.val, by
          have hq : q.val + 1 ≤ k := q.isLt
          have h1 : (q.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hq
          have hy : y.val < n := y.isLt
          linarith⟩,
         by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]⟩
      invFun := fun x =>
        ⟨x.val.val / n, by
          rw [Nat.div_lt_iff_lt_mul hn]
          exact x.val.isLt⟩
      left_inv := fun q => by
        apply Fin.ext
        change (q.val * n + y.val) / n = q.val
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt y.isLt, add_zero]
      right_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        have hx : x.val.val % n = y.val := x.property
        have hdm := Nat.div_add_mod x.val.val n
        change (x.val.val / n) * n + y.val = x.val.val
        rw [Nat.mul_comm]
        linarith }
  have hc := Fintype.card_congr e
  simpa [Fintype.card_subtype] using hc.symm

def P_pin3 : ℕ := 2147483647

/-- Exact multiplicative density ratio per `QM31` challenge drawn via `rank s % P^4`. -/
def cQ_pin3 : ℚ :=
  ((P_pin3 ^ 4 : ℕ) : ℚ) * ((2 ^ 256 / P_pin3 ^ 4 + 1 : ℕ) : ℚ) / ((2 ^ 256 : ℕ) : ℚ)

/-- Exact multiplicative density ratio per `WideE` challenge drawn via `rank s % P^8` or
`rank s % (P^8 - 1) + 1`. Since `⌊2^256 / P^8⌋ = ⌊2^256 / (P^8 - 1)⌋ = 256`, every atom
has probability at most `257 / 2^256 = cE_pin3 / P^8`. -/
def cE_pin3 : ℚ :=
  (257 : ℚ) * ((P_pin3 ^ 8 : ℕ) : ℚ) / ((2 ^ 256 : ℕ) : ℚ)

/-- Combined multiplicative transport constant across all 14 `QM31` challenges
(`lam, chi, alpha[0..9], t0, t1`) and 4 `WideE` challenges (`gamma, kappa, alpha0, alpha1`).
The 22-query draw has exact ratio `1` conditioned on non-exhaustion. -/
def transportC_pin3 : ℚ := cQ_pin3 ^ 14 * cE_pin3 ^ 4

theorem div_256_P8 : 2 ^ 256 / P_pin3 ^ 8 = 256 := by
  unfold P_pin3; norm_num

theorem div_256_P8_sub_one : 2 ^ 256 / (P_pin3 ^ 8 - 1) = 256 := by
  unfold P_pin3; norm_num

theorem one_le_cQ_pin3 : (1 : ℚ) ≤ cQ_pin3 := by
  unfold cQ_pin3 P_pin3
  norm_num

theorem cQ_pin3_le : cQ_pin3 ≤ 1 + 1 / (2 : ℚ) ^ 132 := by
  unfold cQ_pin3 P_pin3
  norm_num

theorem one_le_cE_pin3 : (1 : ℚ) ≤ cE_pin3 := by
  unfold cE_pin3 P_pin3
  norm_num

theorem cE_pin3_le : cE_pin3 ≤ (257 : ℚ) / 256 := by
  unfold cE_pin3 P_pin3
  norm_num

theorem one_le_transportC_pin3 : (1 : ℚ) ≤ transportC_pin3 := by
  unfold transportC_pin3
  have hq : (1 : ℚ) ≤ cQ_pin3 ^ 14 := one_le_pow₀ one_le_cQ_pin3
  have he : (1 : ℚ) ≤ cE_pin3 ^ 4 := one_le_pow₀ one_le_cE_pin3
  nlinarith

theorem transportC_pin3_le : transportC_pin3 ≤ (127 : ℚ) / 125 := by
  unfold transportC_pin3
  have hq1 : cQ_pin3 ^ 14 ≤ (1 + 1 / (2 : ℚ) ^ 132) ^ 14 :=
    pow_le_pow_left₀ (le_trans zero_le_one one_le_cQ_pin3) cQ_pin3_le 14
  have he1 : cE_pin3 ^ 4 ≤ ((257 : ℚ) / 256) ^ 4 :=
    pow_le_pow_left₀ (le_trans zero_le_one one_le_cE_pin3) cE_pin3_le 4
  have hq0 : (0 : ℚ) ≤ cQ_pin3 ^ 14 := pow_nonneg (le_trans zero_le_one one_le_cQ_pin3) 14
  have hbound : (1 + 1 / (2 : ℚ) ^ 132) ^ 14 * ((257 : ℚ) / 256) ^ 4 ≤ (127 : ℚ) / 125 := by
    have hq2 : (1 + 1 / (2 : ℚ) ^ 132) ^ 14 ≤ (1000001 : ℚ) / 1000000 := by
      have hsmall : (1 : ℚ) + 1 / (2 : ℚ) ^ 132 ≤ (1 + 1 / (10 : ℚ) ^ 10) := by norm_num
      calc (1 + 1 / (2 : ℚ) ^ 132) ^ 14
          ≤ (1 + 1 / (10 : ℚ) ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) hsmall 14
        _ ≤ (1000001 : ℚ) / 1000000 := by norm_num
    have hnum : ((1000001 : ℚ) / 1000000) * ((257 : ℚ) / 256) ^ 4 ≤ (127 : ℚ) / 125 := by
      norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hq2 (by positivity)) hnum
  exact le_trans (mul_le_mul hq1 he1 (pow_nonneg (le_trans zero_le_one one_le_cE_pin3) 4)
    (by positivity)) hbound

/-! ## 3. Permutation Symmetry of 64-Word → 22-Distinct-Index Query Scan -/

/-- Generic distinct-element prefix scanner collecting up to `m` distinct values in order. -/
def scanDistinct {α : Type*} [DecidableEq α] (m : ℕ) : List α → List α → List α
  | [], acc => acc
  | w :: ws, acc =>
      if acc.length = m then acc
      else scanDistinct m ws (if w ∈ acc then acc else acc ++ [w])

theorem scanDistinct_nodup {α : Type*} [DecidableEq α] (m : ℕ) (ws acc : List α)
    (hnd : acc.Nodup) : (scanDistinct m ws acc).Nodup := by
  induction ws generalizing acc with
  | nil => exact hnd
  | cons w ws ih =>
    unfold scanDistinct
    split_ifs with hlen hmem
    · exact hnd
    · exact ih acc hnd
    · apply ih
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton w, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hmem (heq ▸ hx)⟩

theorem scanDistinct_length_le {α : Type*} [DecidableEq α] (m : ℕ) (ws acc : List α)
    (hle : acc.length ≤ m) : (scanDistinct m ws acc).length ≤ m := by
  induction ws generalizing acc with
  | nil => exact hle
  | cons w ws ih =>
    unfold scanDistinct
    split_ifs with hlen hmem
    · exact hle
    · exact ih acc hle
    · apply ih
      simp only [List.length_append, List.length_singleton]
      omega

theorem scanDistinct_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : ℕ) (f : α → β) (hf : Function.Injective f) (ws acc : List α) :
    scanDistinct m (ws.map f) (acc.map f) = (scanDistinct m ws acc).map f := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, scanDistinct, List.length_map]
    by_cases hlen : acc.length = m
    · simp [hlen]
    · simp only [hlen, ↓reduceIte]
      have hmem : (f w ∈ acc.map f) ↔ (w ∈ acc) := List.mem_map_of_injective hf
      by_cases hw : w ∈ acc
      · simp only [hmem.mpr hw, hw, ↓reduceIte]
        exact ih acc
      · have hfw : f w ∉ acc.map f := fun h => hw (hmem.mp h)
        simp only [hfw, hw, ↓reduceIte]
        have hcat : acc.map f ++ [f w] = (acc ++ [w]).map f := by simp
        rw [hcat]
        exact ih (acc ++ [w])

/-- Extract the accepted `Fin m ↪ Fin N` embedding from a word tuple `w : Fin n → Fin N`,
returning `none` iff fewer than `m` distinct values appear. -/
def scanEmbed {N n m : ℕ} (w : Fin n → Fin N) : Option (Fin m ↪ Fin N) :=
  let acc := scanDistinct m (List.ofFn w) []
  if h : acc.length = m then
    let hnd : acc.Nodup := scanDistinct_nodup m (List.ofFn w) [] List.nodup_nil
    some
      { toFun := fun i => acc[i.val]'(by omega)
        inj' := fun i j hij => by
          apply Fin.ext
          exact (List.Nodup.getElem_inj_iff hnd).mp hij }
  else none

theorem scanEmbed_perm {N n m : ℕ} (π : Equiv.Perm (Fin N)) (w : Fin n → Fin N) :
    scanEmbed (m := m) (fun i => π (w i)) =
      (scanEmbed (m := m) w).map (fun q => q.trans π.toEmbedding) := by
  have hof : List.ofFn (fun i => π (w i)) = (List.ofFn w).map π := by
    rw [List.map_ofFn]; rfl
  have hscan : scanDistinct m (List.ofFn (fun i => π (w i))) [] =
      (scanDistinct m (List.ofFn w) []).map π := by
    rw [hof]
    simpa using scanDistinct_map_inj m π π.injective (List.ofFn w) []
  unfold scanEmbed
  dsimp only
  simp only [hscan, List.length_map]
  by_cases hlen : (scanDistinct m (List.ofFn w) []).length = m
  · simp only [hlen, ↓reduceDIte, Option.map_some, Option.some.injEq]
    ext i
    simp [List.getElem_map, Function.Embedding.trans_apply]
    rfl
  · simp [hlen]

/-- `Equiv.Perm α` acts transitively on embeddings `Fin m ↪ α` for finite `α`. -/
theorem perm_exists_embedding {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (q₁ q₂ : Fin m ↪ α) :
    ∃ π : Equiv.Perm α, q₁.trans π.toEmbedding = q₂ := by
  let S₁ : Finset α := Finset.univ.image q₁
  let S₂ : Finset α := Finset.univ.image q₂
  have hcard1 : S₁.card = m := by
    rw [Finset.card_image_of_injective _ q₁.injective, Finset.card_fin]
  have hcard2 : S₂.card = m := by
    rw [Finset.card_image_of_injective _ q₂.injective, Finset.card_fin]
  have hcompl : (S₁ᶜ : Finset α).card = (S₂ᶜ : Finset α).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard1, hcard2]
  let e1 : Fin m ≃ S₁ :=
    Equiv.ofBijective (fun i : Fin m => (⟨q₁ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S₁))
      ⟨fun i j h => q₁.injective (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
         exact ⟨i, Subtype.ext hi⟩⟩
  let e2 : Fin m ≃ S₂ :=
    Equiv.ofBijective (fun i : Fin m => (⟨q₂ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S₂))
      ⟨fun i j h => q₂.injective (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
         exact ⟨i, Subtype.ext hi⟩⟩
  let eImg : S₁ ≃ S₂ := e1.symm.trans e2
  let eCompl : (S₁ᶜ : Finset α) ≃ (S₂ᶜ : Finset α) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcompl])
  let eSum : (↥S₁ ⊕ ↥(S₁ᶜ : Finset α)) ≃ (↥S₂ ⊕ ↥(S₂ᶜ : Finset α)) :=
    Equiv.sumCongr eImg eCompl
  let split1 : α ≃ (↥S₁ ⊕ ↥(S₁ᶜ : Finset α)) :=
    { toFun := fun a => if h : a ∈ S₁ then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, Finset.mem_compl.mpr h⟩
      invFun := fun s => match s with | Sum.inl x => x.val | Sum.inr x => x.val
      left_inv := fun a => by by_cases h : a ∈ S₁ <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.property]
        | inr x =>
          have hx : x.val ∉ S₁ := Finset.mem_compl.mp x.property
          simp [hx] }
  let split2 : α ≃ (↥S₂ ⊕ ↥(S₂ᶜ : Finset α)) :=
    { toFun := fun a => if h : a ∈ S₂ then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, Finset.mem_compl.mpr h⟩
      invFun := fun s => match s with | Sum.inl x => x.val | Sum.inr x => x.val
      left_inv := fun a => by by_cases h : a ∈ S₂ <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.property]
        | inr x =>
          have hx : x.val ∉ S₂ := Finset.mem_compl.mp x.property
          simp [hx] }
  refine ⟨split1.trans (eSum.trans split2.symm), ?_⟩
  ext i
  have hm : q₁ i ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have he1 : e1.symm ⟨q₁ i, hm⟩ = i := e1.symm_apply_apply i
  change split2.symm (eSum (split1 (q₁ i))) = q₂ i
  have hs1 : split1 (q₁ i) = Sum.inl ⟨q₁ i, hm⟩ := by simp [split1, hm]
  rw [hs1]
  have hs2 : eSum (Sum.inl ⟨q₁ i, hm⟩) = Sum.inl (eImg ⟨q₁ i, hm⟩) := rfl
  rw [hs2]
  change (eImg ⟨q₁ i, hm⟩).val = q₂ i
  simp only [eImg, Equiv.trans_apply, he1, e2, Equiv.ofBijective_apply]
  rfl

theorem scanEmbed_fiber_card_eq {N n m : ℕ} (q₁ q₂ : Fin m ↪ Fin N) :
    (Finset.univ.filter (fun w : Fin n → Fin N => scanEmbed w = some q₁)).card =
      (Finset.univ.filter (fun w : Fin n → Fin N => scanEmbed w = some q₂)).card := by
  obtain ⟨π, hπ⟩ := perm_exists_embedding q₁ q₂
  let Φ : (Fin n → Fin N) ≃ (Fin n → Fin N) :=
    { toFun := fun w i => π (w i)
      invFun := fun w i => π.symm (w i)
      left_inv := fun w => by funext i; simp
      right_inv := fun w => by funext i; simp }
  refine Finset.card_bij (fun w _ => Φ w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    change scanEmbed (fun i => π (w i)) = some q₂
    rw [scanEmbed_perm, hw, Option.map_some, hπ]
  · intro w₁ _ w₂ _ h
    exact Φ.injective h
  · intro w₂ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
    refine ⟨Φ.symm w₂, ?_, Φ.apply_symm_apply w₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hback := scanEmbed_perm (n := n) (m := m) π (Φ.symm w₂)
    have hcomp : (fun i => π (Φ.symm w₂ i)) = w₂ := by funext i; simp [Φ]
    rw [hcomp, hw₂] at hback
    cases hs : scanEmbed (m := m) (Φ.symm w₂) with
    | none => simp [hs] at hback
    | some q =>
      simp only [hs, Option.map_some, Option.some.injEq] at hback
      congr 1
      ext i
      have hi : π (q i) = π (q₁ i) := by
        calc π (q i) = (q.trans π.toEmbedding) i := rfl
          _ = q₂ i := by rw [← hback]
          _ = (q₁.trans π.toEmbedding) i := by rw [← hπ]
          _ = π (q₁ i) := rfl
      exact congrArg Fin.val (π.injective hi)

/-- Exact uniformity of `scanEmbed`: every `q : Fin m ↪ Fin N` has identical fiber weight
`≤ 1 / |Fin m ↪ Fin N|` (specifically `= (1 - Pr[exhausted]) / |Fin m ↪ Fin N|`). -/
theorem scanEmbed_density_le {N n m : ℕ} [Nonempty (Fin n → Fin N)] (q : Fin m ↪ Fin N) :
    uMean (fun w : Fin n → Fin N => ind (scanEmbed w = some q)) ≤
      1 / (Fintype.card (Fin m ↪ Fin N) : ℚ) := by
  rw [uMean_ind_eq_card_div]
  let c : ℕ := (Finset.univ.filter (fun w : Fin n → Fin N => scanEmbed w = some q)).card
  have hsum_le : Fintype.card (Fin m ↪ Fin N) * c ≤ Fintype.card (Fin n → Fin N) := by
    have hparts : ∑ q' : Fin m ↪ Fin N,
        (Finset.univ.filter (fun w : Fin n → Fin N => scanEmbed w = some q')).card ≤
        Fintype.card (Fin n → Fin N) := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m ↪ Fin N)) : Set (Fin m ↪ Fin N))
          (fun q' => Finset.univ.filter (fun w : Fin n → Fin N => scanEmbed w = some q')) := by
        intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (Option.some.inj (h1.symm.trans h2))
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    have hconst : ∑ q' : Fin m ↪ Fin N,
        (Finset.univ.filter (fun w : Fin n → Fin N => scanEmbed w = some q')).card =
        Fintype.card (Fin m ↪ Fin N) * c := by
      have heq : ∀ q' : Fin m ↪ Fin N,
          (Finset.univ.filter (fun w : Fin n → Fin N => scanEmbed w = some q')).card = c :=
        fun q' => scanEmbed_fiber_card_eq q' q
      simp [heq]
    omega
  have hApos : (0 : ℚ) < (Fintype.card (Fin n → Fin N) : ℚ) := by
    exact_mod_cast Fintype.card_pos
  have hQpos : (0 : ℚ) < (Fintype.card (Fin m ↪ Fin N) : ℚ) := by
    haveI : Nonempty (Fin m ↪ Fin N) := ⟨q⟩
    exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hApos hQpos]
  have hcast : (Fintype.card (Fin m ↪ Fin N) : ℚ) * (c : ℚ) ≤
      (Fintype.card (Fin n → Fin N) : ℚ) := by exact_mod_cast hsum_le
  rw [one_mul, mul_comm]
  refine le_trans (le_of_eq ?_) hcast
  congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Exact query-scan transport with multiplicative factor `1` (zero bias!). -/
theorem scanEmbed_transport_le {N n m : ℕ} [Nonempty (Fin n → Fin N)]
    (g : (Fin m ↪ Fin N) → ℚ) (hg : ∀ q, 0 ≤ g q) :
    uMean (fun w : Fin n → Fin N =>
      match scanEmbed w with
      | none => 0
      | some q => g q) ≤ uMean g := by
  have hsum : ∀ w : Fin n → Fin N,
      (match scanEmbed w with | none => 0 | some q => g q) =
      ∑ q : Fin m ↪ Fin N, g q * ind (scanEmbed w = some q) := by
    intro w
    cases h : scanEmbed w with
    | none => simp [ind]
    | some q₀ =>
      rw [Finset.sum_eq_single q₀]
      · simp [ind]
      · intro q _ hne; simp [ind, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  calc uMean (fun w : Fin n → Fin N => match scanEmbed w with | none => 0 | some q => g q)
      = (∑ w : Fin n → Fin N, ∑ q : Fin m ↪ Fin N, g q * ind (scanEmbed w = some q)) /
          (Fintype.card (Fin n → Fin N) : ℚ) := by
            unfold uMean; congr 1; exact Finset.sum_congr rfl (fun w _ => hsum w)
    _ = ∑ q : Fin m ↪ Fin N, g q * uMean (fun w => ind (scanEmbed w = some q)) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          unfold uMean; rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ ∑ q : Fin m ↪ Fin N, g q * (1 / (Fintype.card (Fin m ↪ Fin N) : ℚ)) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          exact mul_le_mul_of_nonneg_left (scanEmbed_density_le q) (hg q)
    _ = uMean g := by
          unfold uMean; rw [← Finset.sum_mul]; ring

/-! ## 4. Rejection-Sampler Stream Exhaustion Recurrence & Tape Bound -/

/-- Exact exhaustion probability of a rejection-sampling stream requiring `n` draws with
`k` retries remaining on the current draw, over i.i.d. uniform words in `Fin M` where
the single top value `M - 1` is rejected (`M = 2^31`, rejection prob `1 / 2^31`). -/
def exhaustProb (M : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
      (1 / (M : ℚ)) * exhaustProb M (n + 1) k +
      (((M - 1 : ℕ) : ℚ) / (M : ℚ)) * exhaustProb M n 16

theorem exhaustProb_nonneg (M : ℕ) : ∀ n k : ℕ, 0 ≤ exhaustProb M n k
  | 0, _ => by simp [exhaustProb]
  | _ + 1, 0 => by simp [exhaustProb]
  | n + 1, k + 1 => by
    unfold exhaustProb
    have h1 := exhaustProb_nonneg M (n + 1) k
    have h2 := exhaustProb_nonneg M n 16
    positivity

theorem exhaustProb_succ_le (M : ℕ) (hM : 1 ≤ M) (n : ℕ) :
    ∀ k : ℕ, exhaustProb M (n + 1) k ≤ (1 / (M : ℚ)) ^ k + exhaustProb M n 16 := by
  intro k
  induction k with
  | zero =>
    simp only [exhaustProb, pow_zero]
    linarith [exhaustProb_nonneg M n 16]
  | succ k ih =>
    conv_lhs => unfold exhaustProb
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
    have hsub : (((M - 1 : ℕ) : ℚ)) = (M : ℚ) - 1 := by
      rw [Nat.cast_sub hM, Nat.cast_one]
    have h1 : (1 / (M : ℚ)) * exhaustProb M (n + 1) k ≤
        (1 / (M : ℚ)) * ((1 / (M : ℚ)) ^ k + exhaustProb M n 16) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hEq : (1 / (M : ℚ)) * ((1 / (M : ℚ)) ^ k + exhaustProb M n 16) +
        (((M - 1 : ℕ) : ℚ) / (M : ℚ)) * exhaustProb M n 16 =
        (1 / (M : ℚ)) ^ (k + 1) + exhaustProb M n 16 := by
      rw [hsub, pow_succ']
      field_simp [hMne]
      ring
    calc (1 / (M : ℚ)) * exhaustProb M (n + 1) k +
            (((M - 1 : ℕ) : ℚ) / (M : ℚ)) * exhaustProb M n 16
        ≤ (1 / (M : ℚ)) * ((1 / (M : ℚ)) ^ k + exhaustProb M n 16) +
            (((M - 1 : ℕ) : ℚ) / (M : ℚ)) * exhaustProb M n 16 := add_le_add h1 le_rfl
      _ = (1 / (M : ℚ)) ^ (k + 1) + exhaustProb M n 16 := hEq

theorem exhaustProb_le (M : ℕ) (hM : 1 ≤ M) (n : ℕ) :
    exhaustProb M n 16 ≤ (n : ℚ) / (M : ℚ) ^ 16 := by
  induction n with
  | zero => simp [exhaustProb]
  | succ n ih =>
    have hstep := exhaustProb_succ_le M hM n 16
    have hpow : (1 / (M : ℚ)) ^ 16 = 1 / (M : ℚ) ^ 16 := by rw [one_div, inv_pow, one_div]
    rw [Nat.cast_add, Nat.cast_one, add_div]
    linarith

/-- Rejection-sampling stream reading sequentially from a word tape `W : Fin L → Fin M`
starting at index `pos`, needing `n` accepted draws (`< M - 1`) with `k` tries remaining
on the current draw. Returns `true` iff the stream exhausts. -/
def tapeStreamExhaust (M : ℕ) : ∀ (L : ℕ), (Fin L → Fin M) → ℕ → ℕ → Bool
  | _, _, 0, _ => false
  | _, _, _ + 1, 0 => true
  | 0, _, _ + 1, _ + 1 => true
  | L + 1, W, n + 1, k + 1 =>
      if (W 0).val < M - 1 then
        tapeStreamExhaust M L (fun i => W i.succ) n 16
      else
        tapeStreamExhaust M L (fun i => W i.succ) (n + 1) k

theorem tapeStreamExhaust_uMean_eq (M : ℕ) (hM : 1 ≤ M) :
    ∀ (n k L : ℕ), (n = 0 ∨ 16 * (n - 1) + k ≤ L) →
      uMean (fun W : Fin L → Fin M => ind (tapeStreamExhaust M L W n k = true)) =
        exhaustProb M n k
  | 0, k, L, _ => by
    haveI : Nonempty (Fin L → Fin M) := ⟨fun _ => ⟨0, by omega⟩⟩
    have h0 : ∀ W : Fin L → Fin M, ind (tapeStreamExhaust M L W 0 k = true) = 0 := by
      intro W; simp [tapeStreamExhaust, ind]
    rw [uMean_congr h0, uMean_const]; simp [exhaustProb]
  | n + 1, 0, L, _ => by
    haveI : Nonempty (Fin L → Fin M) := ⟨fun _ => ⟨0, by omega⟩⟩
    have h1 : ∀ W : Fin L → Fin M, ind (tapeStreamExhaust M L W (n + 1) 0 = true) = 1 := by
      intro W; simp [tapeStreamExhaust, ind]
    rw [uMean_congr h1, uMean_const]; simp [exhaustProb]
  | n + 1, k + 1, 0, hL => by omega
  | n + 1, k + 1, L + 1, hL => by
    haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
    let splitFin : (Fin M × (Fin L → Fin M)) ≃ (Fin (L + 1) → Fin M) :=
      { toFun := fun p => Fin.cases p.1 p.2
        invFun := fun W => (W 0, fun i => W i.succ)
        left_inv := fun ⟨a, W'⟩ => by
          apply Prod.ext
          · simp
          · funext i; simp
        right_inv := fun W => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hsplit : uMean (fun W : Fin (L + 1) → Fin M =>
        ind (tapeStreamExhaust M (L + 1) W (n + 1) (k + 1) = true)) =
        uMean (fun a : Fin M => uMean (fun W' : Fin L → Fin M =>
          ind (tapeStreamExhaust M (L + 1) (splitFin (a, W')) (n + 1) (k + 1) = true))) := by
      rw [← uMean_prod]
      exact (uMean_equiv splitFin (fun W : Fin (L + 1) → Fin M =>
        ind (tapeStreamExhaust M (L + 1) W (n + 1) (k + 1) = true))).symm
    rw [hsplit]
    have hhead : ∀ (a : Fin M) (W' : Fin L → Fin M), splitFin (a, W') 0 = a := by
      intro a W'; simp [splitFin]
    have htail : ∀ (a : Fin M) (W' : Fin L → Fin M) (i : Fin L),
        splitFin (a, W') i.succ = W' i := by
      intro a W' i; simp [splitFin]
    have hinner : ∀ a : Fin M,
        uMean (fun W' : Fin L → Fin M =>
          ind (tapeStreamExhaust M (L + 1) (splitFin (a, W')) (n + 1) (k + 1) = true)) =
        if a.val < M - 1 then exhaustProb M n 16 else exhaustProb M (n + 1) k := by
      intro a
      by_cases ha : a.val < M - 1
      · simp only [ha, ↓reduceIte]
        have hstep : ∀ W' : Fin L → Fin M,
            tapeStreamExhaust M (L + 1) (splitFin (a, W')) (n + 1) (k + 1) =
              tapeStreamExhaust M L W' n 16 := by
          intro W'
          simp only [tapeStreamExhaust, hhead, ha, ↓reduceIte, htail]
        rw [uMean_congr (fun W' => by rw [hstep W'])]
        exact tapeStreamExhaust_uMean_eq M hM n 16 L (by omega)
      · simp only [ha, ↓reduceIte]
        have hstep : ∀ W' : Fin L → Fin M,
            tapeStreamExhaust M (L + 1) (splitFin (a, W')) (n + 1) (k + 1) =
              tapeStreamExhaust M L W' (n + 1) k := by
          intro W'
          simp only [tapeStreamExhaust, hhead, ha, ↓reduceIte, htail]
        rw [uMean_congr (fun W' => by rw [hstep W'])]
        exact tapeStreamExhaust_uMean_eq M hM (n + 1) k L (by omega)
    rw [uMean_congr hinner]
    have hcardLt : (Finset.univ.filter (fun a : Fin M => a.val < M - 1)).card = M - 1 := by
      let e : Fin (M - 1) ≃ {a : Fin M // a.val < M - 1} :=
        { toFun := fun i => ⟨⟨i.val, by omega⟩, i.isLt⟩
          invFun := fun a => ⟨a.val.val, a.property⟩
          left_inv := fun i => by apply Fin.ext; rfl
          right_inv := fun a => by apply Subtype.ext; apply Fin.ext; rfl }
      have hc := Fintype.card_congr e
      simpa [Fintype.card_subtype] using hc.symm
    have hcardGe : (Finset.univ.filter (fun a : Fin M => ¬ a.val < M - 1)).card = 1 := by
      have htop : Finset.univ.filter (fun a : Fin M => ¬ a.val < M - 1) = {⟨M - 1, by omega⟩} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [htop, Finset.card_singleton]
    have hsplitSum :
        ∑ a : Fin M, (if a.val < M - 1 then exhaustProb M n 16 else exhaustProb M (n + 1) k) =
        ((M - 1 : ℕ) : ℚ) * exhaustProb M n 16 + exhaustProb M (n + 1) k := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        hcardLt, hcardGe, Nat.cast_one, one_mul]
    rw [uMean, Fintype.card_fin, hsplitSum]
    conv_rhs => unfold exhaustProb
    ring

theorem tapeStreamExhaust_pin3_le (n : ℕ) :
    uMean (fun W : Fin (16 * n) → Fin (2 ^ 31) =>
      ind (tapeStreamExhaust (2 ^ 31) (16 * n) W n 16 = true)) ≤
      (n : ℚ) / (2 : ℚ) ^ 496 := by
  have h1 := tapeStreamExhaust_uMean_eq (2 ^ 31) (by omega) n 16 (16 * n) (by omega)
  have h2 := exhaustProb_le (2 ^ 31) (by omega) n
  have hpow : ((2 ^ 31 : ℕ) : ℚ) ^ 16 = (2 : ℚ) ^ 496 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [hpow] at h2
  exact h1.le.trans h2

/-- Concrete mask exhaustion bound (`n = 21345`, exact count in `HonestPrelude.material`). -/
theorem maskExhaust_pin3_bound :
    uMean (fun W : Fin (16 * 21345) → Fin (2 ^ 31) =>
      ind (tapeStreamExhaust (2 ^ 31) (16 * 21345) W 21345 16 = true)) ≤
      (21345 : ℚ) / (2 : ℚ) ^ 496 :=
  tapeStreamExhaust_pin3_le 21345

theorem maskExhaust_pin3_le_g33 :
    (21345 : ℚ) / (2 : ℚ) ^ 496 ≤ (34816 : ℚ) / (2 : ℚ) ^ 496 :=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Concrete zero-factor `d` exhaustion bound (`n = 4096`, exact count in `HonestPrelude.material`). -/
theorem dExhaust_pin3_bound :
    uMean (fun W : Fin (16 * 4096) → Fin (2 ^ 31) =>
      ind (tapeStreamExhaust (2 ^ 31) (16 * 4096) W 4096 16 = true)) ≤
      (4096 : ℚ) / (2 : ℚ) ^ 496 :=
  tapeStreamExhaust_pin3_le 4096

theorem dExhaust_pin3_eq : (4096 : ℚ) / (2 : ℚ) ^ 496 = 1 / (2 : ℚ) ^ 484 := by
  have h1 : (4096 : ℚ) = (2 : ℚ) ^ 12 := by norm_num
  have h2 : (2 : ℚ) ^ 496 = (2 : ℚ) ^ 12 * (2 : ℚ) ^ 484 := by rw [← pow_add]
  rw [h1, h2]
  have hne : (2 : ℚ) ^ 12 ≠ 0 := by positivity
  field_simp [hne]

#print axioms uMean_comp_le_of_density
#print axioms transportC_pin3_le
#print axioms scanEmbed_transport_le
#print axioms tapeStreamExhaust_pin3_le
#print axioms maskExhaust_pin3_bound
#print axioms dExhaust_pin3_bound

end AspisCPT.Generic
