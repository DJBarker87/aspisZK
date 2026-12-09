import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # G34 Generic Core: Real-Event Failure Fractions, Product/Fubini/8-Attempt Laws,
Embedding-to-Product Bound, Determinant Degree Bound, and ExtraMask (42 / P)

Zero project imports (Mathlib only). Developed on Mac, then recompiled and audited on host. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
open scoped BigOperators
open Finset MvPolynomial Matrix

namespace AspisG34.Generic

attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## 1. Exact finite-space failure fraction (`failFrac`) -/

/-- Exact failure fraction of predicate `P` over a finite space `Ω`. -/
def failFrac {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : NNRat :=
  ((Finset.univ.filter P).card : NNRat) / (Fintype.card Ω : NNRat)

theorem failFrac_false {Ω : Type*} [Fintype Ω] :
    failFrac (fun _ : Ω => False) = 0 := by
  simp [failFrac]

theorem failFrac_of_forall_not {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] (h : ∀ x, ¬ P x) :
    failFrac P = 0 := by
  have hf : Finset.univ.filter P = ∅ := by
    ext x; simp [h x]
  simp [failFrac, hf]

theorem failFrac_mono {Ω : Type*} [Fintype Ω]
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) :
    failFrac P ≤ failFrac Q := by
  unfold failFrac
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact h x hx
  exact_mod_cast Finset.card_le_card hsub

theorem failFrac_congr {Ω : Type*} [Fintype Ω]
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) :
    failFrac P = failFrac Q := by
  unfold failFrac
  have hf : Finset.univ.filter P = Finset.univ.filter Q := by
    ext x; simp [h x]
  rw [hf]

theorem failFrac_or_le {Ω : Type*} [Fintype Ω]
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q] :
    failFrac (fun x => P x ∨ Q x) ≤ failFrac P + failFrac Q := by
  unfold failFrac
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (fun x => P x ∨ Q x) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    exact hx
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

theorem failFrac_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) [DecidablePred P]
    [DecidablePred (fun a => P (e a))] :
    failFrac (fun a => P (e a)) = failFrac P := by
  unfold failFrac
  rw [Fintype.card_congr e]
  have hcard : (Finset.univ.filter (fun a => P (e a))).card = (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ha
    · intro a₁ _ a₂ _ h
      exact e.injective h
    · intro b hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      simpa using hb
  rw [hcard]

theorem failFrac_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (P : A → Prop) [DecidablePred P] :
    failFrac (fun p : A × B => P p.1) = failFrac P := by
  unfold failFrac
  have hfilt : Finset.univ.filter (fun p : A × B => P p.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset B) := by
    ext ⟨a, b⟩; simp
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  push_cast
  have hB : (Fintype.card B : NNRat) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_mul_right _ _ hB

theorem failFrac_prod_snd {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (Q : B → Prop) [DecidablePred Q] :
    failFrac (fun p : A × B => Q p.2) = failFrac Q := by
  have h := failFrac_equiv (Equiv.prodComm A B) (fun p : B × A => Q p.1)
  rw [failFrac_prod_fst] at h
  exact h

theorem failFrac_fubini_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (P : A → B → Prop) [DecidablePred (fun p : A × B => P p.1 p.2)]
    [∀ a, DecidablePred (P a)] (ε : NNRat)
    (h : ∀ a : A, failFrac (P a) ≤ ε) :
    failFrac (fun p : A × B => P p.1 p.2) ≤ ε := by
  unfold failFrac at h ⊢
  have hBpos : (0 : NNRat) < (Fintype.card B : NNRat) := by
    exact_mod_cast Fintype.card_pos (α := B)
  have hApos : (0 : NNRat) < (Fintype.card A : NNRat) := by
    exact_mod_cast Fintype.card_pos (α := A)
  have hcard : (Finset.univ.filter (fun p : A × B => P p.1 p.2)).card =
      ∑ a : A, (Finset.univ.filter (P a)).card := by
    have hbi : Finset.univ.filter (fun p : A × B => P p.1 p.2) =
        (Finset.univ : Finset A).biUnion (fun a => (Finset.univ.filter (P a)).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · intro hp; exact ⟨a, b, hp, rfl⟩
      · rintro ⟨a', b', hp, heq⟩; cases heq; exact hp
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.card_image_of_injective _ (fun b₁ b₂ h => congrArg Prod.snd h)
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [mem_image, mem_filter, mem_univ, true_and] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (congrArg Prod.fst heq).symm
  have hsum : (∑ a : A, ((Finset.univ.filter (P a)).card : NNRat)) ≤
      (Fintype.card A : NNRat) * (ε * (Fintype.card B : NNRat)) := by
    calc ∑ a : A, ((Finset.univ.filter (P a)).card : NNRat)
        ≤ ∑ _a : A, ε * (Fintype.card B : NNRat) := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact (div_le_iff₀ hBpos).mp (h a)
      _ = (Fintype.card A : NNRat) * (ε * (Fintype.card B : NNRat)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard, Fintype.card_prod]
  push_cast
  rw [div_le_iff₀ (mul_pos hApos hBpos)]
  calc ∑ a : A, ((Finset.univ.filter (P a)).card : NNRat)
      ≤ (Fintype.card A : NNRat) * (ε * (Fintype.card B : NNRat)) := hsum
    _ = ε * ((Fintype.card A : NNRat) * (Fintype.card B : NNRat)) := by ring

/-! ## 2. Exact `n`-attempt (8-attempt) product-space law on the REAL event -/

theorem failFrac_pi_all {Ω : Type*} [Fintype Ω] (n : ℕ)
    (P : Ω → Prop) [DecidablePred P]
    [DecidablePred (fun xs : Fin n → Ω => ∀ k : Fin n, P (xs k))] :
    failFrac (fun xs : Fin n → Ω => ∀ k : Fin n, P (xs k)) = (failFrac P) ^ n := by
  unfold failFrac
  have hfilt : Finset.univ.filter (fun xs : Fin n → Ω => ∀ k : Fin n, P (xs k)) =
      Fintype.piFinset (fun _ : Fin n => Finset.univ.filter P) := by
    ext xs
    simp [Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_pow]

theorem failFrac_eightAttempt_le {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P]
    [DecidablePred (fun xs : Fin 8 → Ω => ∀ k : Fin 8, P (xs k))]
    (p : NNRat) (hp : failFrac P ≤ p) :
    failFrac (fun xs : Fin 8 → Ω => ∀ k : Fin 8, P (xs k)) ≤ p ^ 8 := by
  rw [failFrac_pi_all 8 P]
  exact pow_le_pow_left₀ zero_le hp 8

/-! ## 3. Distinct-query (`Fin k ↪ Fin N`) to product-space (`Fin k → Fin N`) comparison -/

theorem failFrac_emb_le_prod {N k : ℕ} (_hk : k ≤ N) (hN : 0 < N)
    (P : (Fin k → Fin N) → Prop) [DecidablePred P]
    [DecidablePred (fun q : Fin k ↪ Fin N => P q)] :
    failFrac (fun q : Fin k ↪ Fin N => P q) ≤
      ((N ^ k : NNRat) / (Nat.descFactorial N k : NNRat)) * failFrac P := by
  unfold failFrac
  have hcard_emb : Fintype.card (Fin k ↪ Fin N) = Nat.descFactorial N k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hcard_fun : Fintype.card (Fin k → Fin N) = N ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hfilt_le : (Finset.univ.filter (fun q : Fin k ↪ Fin N => P q)).card ≤
      (Finset.univ.filter P).card := by
    have hinj : Function.Injective (fun q : Fin k ↪ Fin N => (q : Fin k → Fin N)) :=
      fun _ _ h => DFunLike.coe_injective h
    calc (Finset.univ.filter (fun q : Fin k ↪ Fin N => P q)).card
        = ((Finset.univ.filter (fun q : Fin k ↪ Fin N => P q)).image
            (fun q : Fin k ↪ Fin N => (q : Fin k → Fin N))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter P).card := by
          apply Finset.card_le_card
          intro f hf
          simp only [mem_image, mem_filter, mem_univ, true_and] at hf ⊢
          obtain ⟨q, hq, rfl⟩ := hf
          exact hq
  rw [hcard_emb, hcard_fun]
  have hNpos : (0 : NNRat) < (N : NNRat) := by exact_mod_cast hN
  have hNk : (N : NNRat) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hNpos)
  have hmul : ((N ^ k : NNRat) / (Nat.descFactorial N k : NNRat)) *
      (((Finset.univ.filter P).card : NNRat) / ((N ^ k : ℕ) : NNRat)) =
      ((Finset.univ.filter P).card : NNRat) / (Nat.descFactorial N k : NNRat) := by
    push_cast
    rw [div_mul_div_comm, mul_comm ((N : NNRat) ^ k), mul_div_mul_right _ _ hNk]
  rw [hmul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hfilt_le) (by positivity)

theorem descFactorial_bernoulli (N : ℕ) :
    ∀ k : ℕ, k * (k - 1) / 2 ≤ N →
      (N - k * (k - 1) / 2) * N ^ k ≤ N * Nat.descFactorial N k
  | 0, _ => by simp
  | k + 1, hbound => by
    simp only [Nat.add_sub_cancel] at hbound ⊢
    have hk_le : k * (k - 1) / 2 ≤ N :=
      (Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_succ k) (Nat.sub_le k 1))).trans hbound
    have ih := descFactorial_bernoulli N k hk_le
    rw [Nat.descFactorial_succ]
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        simp
    have hmul_sub : (N - (k + 1) * k / 2) * N ≤ (N - k) * (N - k * (k - 1) / 2) := by
      rw [htri] at hbound ⊢
      set s := k * (k - 1) / 2
      have h2 : N - (s + k) = (N - s) - k := by omega
      have hkn : k * (N - s) ≤ k * N := Nat.mul_le_mul_left k (Nat.sub_le N s)
      have h4 : (N - k) * (N - s) = (N - s) * N - k * (N - s) := by
        rw [Nat.sub_mul, Nat.mul_comm N (N - s)]
      rw [h2, Nat.sub_mul, h4]
      omega
    calc (N - (k + 1) * k / 2) * N ^ (k + 1)
        = ((N - (k + 1) * k / 2) * N) * N ^ k := by rw [pow_succ]; ring
      _ ≤ ((N - k) * (N - k * (k - 1) / 2)) * N ^ k := Nat.mul_le_mul_right _ hmul_sub
      _ = (N - k) * ((N - k * (k - 1) / 2) * N ^ k) := by ring
      _ ≤ (N - k) * (N * Nat.descFactorial N k) := Nat.mul_le_mul_left _ ih
      _ = N * ((N - k) * Nat.descFactorial N k) := by ring

theorem emb_prod_ratio_262144_22 :
    ((262144 : NNRat) ^ 22) / (Nat.descFactorial 262144 22 : NNRat) ≤ 1001 / 1000 := by
  have hb := descFactorial_bernoulli 262144 22 (by decide)
  have hdesc_pos : 0 < Nat.descFactorial 262144 22 := Nat.descFactorial_pos.mpr (by decide)
  rw [div_le_div_iff₀ (by exact_mod_cast hdesc_pos) (by positivity)]
  have hb' : (261913 : NNRat) * (262144 : NNRat) ^ 22 ≤
      (262144 : NNRat) * (Nat.descFactorial 262144 22 : NNRat) := by
    exact_mod_cast hb
  have hstep : (1000 : NNRat) * (262144 : NNRat) ≤ (1001 : NNRat) * (261913 : NNRat) := by
    norm_num
  have hmul : (261913 : NNRat) * ((262144 : NNRat) ^ 22 * 1000) ≤
      (261913 : NNRat) * (1001 * (Nat.descFactorial 262144 22 : NNRat)) := by
    calc (261913 : NNRat) * ((262144 : NNRat) ^ 22 * 1000)
        = 1000 * ((261913 : NNRat) * (262144 : NNRat) ^ 22) := by ring
      _ ≤ 1000 * ((262144 : NNRat) * (Nat.descFactorial 262144 22 : NNRat)) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = ((1000 : NNRat) * (262144 : NNRat)) * (Nat.descFactorial 262144 22 : NNRat) := by ring
      _ ≤ ((1001 : NNRat) * (261913 : NNRat)) * (Nat.descFactorial 262144 22 : NNRat) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (261913 : NNRat) * (1001 * (Nat.descFactorial 262144 22 : NNRat)) := by ring
  exact le_of_mul_le_mul_left hmul (by positivity : (0 : NNRat) < 261913)

/-! ## 4. Determinant degree bound by column degrees -/

theorem totalDegree_finset_sum_le {F : Type*} [CommRing F] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ F) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))

theorem totalDegree_finset_prod_le {F : Type*} [CommRing F] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ F) (d : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))

theorem totalDegree_det_le_columns {F : Type*} [CommRing F] {σ : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F)) (d : Fin n → ℕ)
    (hd : ∀ i j, (M i j).totalDegree ≤ d j) :
    M.det.totalDegree ≤ ∑ j : Fin n, d j := by
  rw [Matrix.det_apply]
  refine totalDegree_finset_sum_le _ _ _ fun π _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  exact totalDegree_finset_prod_le _ _ d fun i _ => hd (π i) i

/-! ## 5. Self-contained `extra_mask_full_rank` (`≤ 42 / P`) over `M31 = ZMod 2147483647` -/

abbrev M31G := ZMod 2147483647

/-- QM31 multiplication in limb coordinates (`u^2 = 2 + i`, `i^2 = -1`). -/
def qmul4 {R : Type*} [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
  let e0 := x 2 * y 2 - x 3 * y 3
  let e1 := x 2 * y 3 + x 3 * y 2
  ![(x 0 * y 0 - x 1 * y 1) + ((e0 + e0) - e1),
    (x 0 * y 1 + x 1 * y 0) + ((e1 + e1) + e0),
    (x 0 * y 2 - x 1 * y 3) + (x 2 * y 0 - x 3 * y 1),
    (x 0 * y 3 + x 1 * y 2) + (x 2 * y 1 + x 3 * y 0)]

def qone4 {R : Type*} [CommRing R] : Fin 4 → R := ![1, 0, 0, 0]

def qpow4 {R : Type*} [CommRing R] (x : Fin 4 → R) : ℕ → Fin 4 → R
  | 0 => qone4
  | n + 1 => qmul4 (qpow4 x n) x

theorem qmul4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : Fin 4 → R) :
    (fun i => f (qmul4 x y i)) = qmul4 (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; fin_cases i <;> simp [qmul4]

theorem qpow4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin 4 → R) :
    ∀ n, (fun i => f (qpow4 x n i)) = qpow4 (fun i => f (x i)) n
  | 0 => by funext i; fin_cases i <;> simp [qpow4, qone4]
  | n + 1 => by simp only [qpow4, qmul4_map, qpow4_map f x n]

theorem qmul4_totalDegree {σ : Type*} {R : Type*} [CommRing R]
    (x y : Fin 4 → MvPolynomial σ R) (dx dy : ℕ)
    (hx : ∀ i, (x i).totalDegree ≤ dx) (hy : ∀ i, (y i).totalDegree ≤ dy) :
    ∀ i, (qmul4 x y i).totalDegree ≤ dx + dy := by
  have hm : ∀ i j, (x i * y j).totalDegree ≤ dx + dy := fun i j =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hx i) (hy j))
  have hs : ∀ p q : MvPolynomial σ R, p.totalDegree ≤ dx + dy → q.totalDegree ≤ dx + dy →
      (p - q).totalDegree ≤ dx + dy := fun p q hp hq => by
    rw [sub_eq_add_neg, show -q = (-1 : R) • q by simp]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hp ((MvPolynomial.totalDegree_smul_le _ _).trans hq))
  have ha : ∀ p q : MvPolynomial σ R, p.totalDegree ≤ dx + dy → q.totalDegree ≤ dx + dy →
      (p + q).totalDegree ≤ dx + dy := fun p q hp hq =>
    (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  have he0 : (x 2 * y 2 - x 3 * y 3).totalDegree ≤ dx + dy := hs _ _ (hm 2 2) (hm 3 3)
  have he1 : (x 2 * y 3 + x 3 * y 2).totalDegree ≤ dx + dy := ha _ _ (hm 2 3) (hm 3 2)
  intro i; fin_cases i
  · exact ha _ _ (hs _ _ (hm 0 0) (hm 1 1)) (hs _ _ (ha _ _ he0 he0) he1)
  · exact ha _ _ (ha _ _ (hm 0 1) (hm 1 0)) (ha _ _ (ha _ _ he1 he1) he0)
  · exact ha _ _ (hs _ _ (hm 0 2) (hm 1 3)) (hs _ _ (hm 2 0) (hm 3 1))
  · exact ha _ _ (ha _ _ (hm 0 3) (hm 1 2)) (ha _ _ (hm 2 1) (hm 3 0))

theorem qpow4_X_totalDegree :
    ∀ n i, (qpow4 (fun j : Fin 4 => (X j : MvPolynomial (Fin 4) M31G)) n i).totalDegree ≤ n
  | 0, i => by fin_cases i <;> simp [qpow4, qone4]
  | n + 1, i => qmul4_totalDegree _ _ n 1 (qpow4_X_totalDegree n)
      (fun j => by
        rw [MvPolynomial.X]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)) i

def extraBExp : Fin 4 → ℕ := ![2, 3, 18, 19]

def extraBMinorPoly : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) M31G) :=
  Matrix.of fun i j => qpow4 (fun k : Fin 4 => (X k : MvPolynomial (Fin 4) M31G)) (extraBExp j) i

def extraBMinorAt (b : Fin 4 → M31G) : Matrix (Fin 4) (Fin 4) M31G :=
  Matrix.of fun i j => qpow4 b (extraBExp j) i

theorem extraBMinorPoly_eval (b : Fin 4 → M31G) :
    eval b extraBMinorPoly.det = (extraBMinorAt b).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval b (qpow4 (fun k => X k) (extraBExp j) i) = qpow4 b (extraBExp j) i
  have h := congrFun (qpow4_map (eval b) (fun k : Fin 4 => (X k : MvPolynomial (Fin 4) M31G)) (extraBExp j)) i
  simpa using h

theorem extraBMinorPoly_deg : extraBMinorPoly.det.totalDegree ≤ 42 := by
  have h := totalDegree_det_le_columns extraBMinorPoly extraBExp (fun i j => qpow4_X_totalDegree (extraBExp j) i)
  have hsum : ∑ j : Fin 4, extraBExp j = 42 := by decide
  rwa [hsum] at h

theorem extraBMinorAt_witness_ne_zero :
    (extraBMinorAt (![0, 0, 1, 0] : Fin 4 → M31G)).det ≠ 0 := by
  let u : Fin 4 → M31G := ![0, 0, 1, 0]
  have hmul : ∀ (a b : ℕ), qpow4 u (a + b) = qmul4 (qpow4 u a) (qpow4 u b) := by
    intro a b
    induction b with
    | zero =>
      simp only [Nat.add_zero, qpow4]
      funext i; fin_cases i <;> simp [qmul4, qone4]
    | succ b ih =>
      rw [Nat.add_succ, qpow4, ih, qpow4]
      funext i; fin_cases i <;> simp [qmul4] <;> ring
  have h2 : qpow4 u 2 = ![2, 1, 0, 0] := by
    funext i; fin_cases i <;> (simp [u, qpow4, qmul4, qone4]; try norm_num)
  have h3 : qpow4 u 3 = ![0, 0, 2, 1] := by
    change qpow4 u (2 + 1) = _
    rw [qpow4, h2]
    funext i; fin_cases i <;> simp [u, qmul4]
  have h4 : qpow4 u 4 = ![3, 4, 0, 0] := by
    change qpow4 u (2 + 2) = _
    rw [hmul, h2]
    funext i; fin_cases i <;> (simp [qmul4]; try norm_num)
  have h8 : qpow4 u 8 = ![-7, 24, 0, 0] := by
    change qpow4 u (4 + 4) = _
    rw [hmul, h4]
    funext i; fin_cases i <;> (simp [qmul4]; try norm_num)
  have h16 : qpow4 u 16 = ![-527, -336, 0, 0] := by
    change qpow4 u (8 + 8) = _
    rw [hmul, h8]
    funext i; fin_cases i <;> (simp [qmul4]; try norm_num)
  have h18 : qpow4 u 18 = ![-718, -1199, 0, 0] := by
    change qpow4 u (16 + 2) = _
    rw [hmul, h16, h2]
    funext i; fin_cases i <;> (simp [qmul4]; try norm_num)
  have h19 : qpow4 u 19 = ![0, 0, -718, -1199] := by
    change qpow4 u (18 + 1) = _
    rw [qpow4, h18]
    funext i; fin_cases i <;> simp [u, qmul4]
  have hmat : extraBMinorAt u =
      !![2, 0, -718, 0;
         1, 0, -1199, 0;
         0, 2, 0, -718;
         0, 1, 0, -1199] := by
    ext i j
    fin_cases j
    · change qpow4 u 2 i = _
      rw [h2]; fin_cases i <;> rfl
    · change qpow4 u 3 i = _
      rw [h3]; fin_cases i <;> rfl
    · change qpow4 u 18 i = _
      rw [h18]; fin_cases i <;> rfl
    · change qpow4 u 19 i = _
      rw [h19]; fin_cases i <;> rfl
  change (extraBMinorAt u).det ≠ 0
  rw [hmat]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num
  rw [show (2822400 : M31G) = ((2822400 : ℕ) : M31G) from (Nat.cast_ofNat).symm,
    ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  norm_num at this

theorem extraBMinorPoly_ne_zero : extraBMinorPoly.det ≠ 0 := by
  intro h0
  have hev := congrArg (eval (![0, 0, 1, 0] : Fin 4 → M31G)) h0
  rw [map_zero, extraBMinorPoly_eval] at hev
  exact extraBMinorAt_witness_ne_zero hev

theorem failFrac_of_piFinset_univ_le {F : Type*} [Fintype F] {n : ℕ}
    (P : (Fin n → F) → Prop) [DecidablePred P] (ε : NNRat)
    (h : (((Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F))).filter P).card : NNRat) /
          (((Finset.univ : Finset F).card : NNRat) ^ n) ≤ ε) :
    failFrac P ≤ ε := by
  have hpi : Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)) = Finset.univ := by
    ext x; simp
  rw [hpi, Finset.card_univ] at h
  unfold failFrac
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact h

theorem extraBMinor_zero_box (hP : Fact (Nat.Prime 2147483647)) (S : Finset M31G) :
    (((Fintype.piFinset (fun _ : Fin 4 => S)).filter
        (fun b => (extraBMinorAt b).det = 0)).card : NNRat) / ((S.card : NNRat) ^ 4) ≤
      (42 : NNRat) / (S.card : NNRat) := by
  have _ : Fact (Nat.Prime 2147483647) := hP
  have hsz := MvPolynomial.schwartz_zippel_totalDegree extraBMinorPoly_ne_zero S
  have hfilt : (Fintype.piFinset (fun _ : Fin 4 => S)).filter (fun b => (extraBMinorAt b).det = 0) =
      (Fintype.piFinset (fun _ : Fin 4 => S)).filter (fun b => eval b extraBMinorPoly.det = 0) := by
    ext b; simp only [mem_filter, extraBMinorPoly_eval]
  rw [hfilt]
  exact hsz.trans (div_le_div_of_nonneg_right (by exact_mod_cast extraBMinorPoly_deg) (by positivity))

theorem extraBMinor_zero_failFrac (hP : Fact (Nat.Prime 2147483647)) :
    failFrac (fun b : Fin 4 → M31G => (extraBMinorAt b).det = 0) ≤
      (42 : NNRat) / (2147483647 : NNRat) := by
  have h := failFrac_of_piFinset_univ_le
    (fun b : Fin 4 → M31G => (extraBMinorAt b).det = 0)
    ((42 : NNRat) / ((Finset.univ : Finset M31G).card : NNRat))
    (extraBMinor_zero_box hP Finset.univ)
  rwa [Finset.card_univ, ZMod.card] at h

/-! ## 6. Binary sum injectivity (for `Native.rev18` injectivity on `Fin 2^18`) -/

def binSum (m : ℕ) (f : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if f i then 2 ^ i.val else 0

theorem binSum_succ (m : ℕ) (f : Fin (m + 1) → Bool) :
    binSum (m + 1) f = (if f 0 then 1 else 0) + 2 * binSum m (fun i => f i.succ) := by
  unfold binSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hc : f i.succ = true <;> simp [hc]

theorem binSum_lt : ∀ (m : ℕ) (f : Fin m → Bool), binSum m f < 2 ^ m
  | 0, f => by simp [binSum]
  | m + 1, f => by
    rw [binSum_succ, pow_succ']
    have ih := binSum_lt m (fun i => f i.succ)
    by_cases h0 : f 0 = true <;> simp [h0] <;> omega

theorem binSum_inj : ∀ (m : ℕ) (f g : Fin m → Bool), binSum m f = binSum m g → f = g
  | 0, _, _, _ => funext fun i => i.elim0
  | m + 1, f, g, h => by
    rw [binSum_succ, binSum_succ] at h
    have h0 : f 0 = g 0 := by
      cases hf : f 0 <;> cases hg : g 0 <;> simp only [hf, hg, Bool.false_eq_true, ↓reduceIte] at h
      · rfl
      · omega
      · omega
      · rfl
    have htail : binSum m (fun i => f i.succ) = binSum m (fun i => g i.succ) := by
      rw [h0] at h
      by_cases hg : g 0 = true <;> simp [hg] at h <;> omega
    have ih := binSum_inj m (fun i => f i.succ) (fun i => g i.succ) htail
    funext i
    refine Fin.cases h0 (fun j => congrFun ih j) i

end AspisG34.Generic
end
