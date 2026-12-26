import P4.Exact
import P4.Schedule
import P4.Publication
import Referee.SoundGeometry

/-!
Independent referee probes for Pass 4 (`docs/v2-128/lean/P4/`).

This file tests the four headline theorem families added in Pass 4 over the actual
V2 field tower `(M, F, G)` (`p = 2^31 - 1`, `|F| = p^5`, `|G| = p^10`, `U = 2^256`):

1. **F11 (`V2.Sound.Concrete.exact_registered`)**: joint non-degenerate satisfiability
   on an unsatisfiable relation over `(M, F, G)` using `probeGeometry` and `probeCodes`,
   proving `∀ P, prob {r | Accept ... (run P r) r} ≤ R ∧ R < 2^-133` given `BCH25_Theorem_4_6 G`.
2. **F5 (`V2.Sound.RO.scheduled`)**: joint non-degenerate satisfiability of the grouped
   random-oracle theorem with `V2.Sound.RO.v2`, `probeGeometry`, `probeCodes`, a
   deterministic pre-query `book` reading Merkle leaves via `RO.read`, a concrete
   `Restoration` proof, and an explicit non-vacuity witness
   (`∃ l u, Clean (fun _ _ _ => False) l ∧ submit l u ∧ Paths ... l`).
3. **F8 & F9 (`V2.ZK.Hybrid.from_minors` and `V2.ZK.Hybrid.joint`)**: joint non-degenerate
   satisfiability at `Q = 2^96` with full V2 `Minors` dimensions (`119`, `209`, `319/320`,
   `91`, `509/510/510`, `270` opening-preserving directions), witness-separating base
   observations, a non-constant `finish` continuation inspecting the `8 * 3072` sampled
   entries, and a non-degenerate `Hybrid.Session` (`n = 2` with one hidden and one visible
   label, `a = 1` prior query, and `q = 2` adaptive post-publication queries).
4. **F9 diagnostic (near-degenerate liveness)**: proves that an always-rejecting guard is
   excluded, while a prover whose publication probability is `1 / (2^31 - 1)^5` (with
   `joint = 0` failing `Pass` on every other attempt) still satisfies `V2.ZK.Hybrid.joint`.
-/

open Polynomial Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Referee.P4

open V2.Sound V2.Sound.IOP V2.Referee.Sound

/-! ### Common field instances and helpers -/

private def U256 : ℕ := 2 ^ 256
private def f5 : ℕ := p ^ 5

private instance : NeZero U256 := ⟨by unfold U256; positivity⟩
private instance : NeZero f5 := ⟨pow_ne_zero _ prime_p.ne_zero⟩

private theorem card_F_eq : Fintype.card F = f5 := by
  rw [← Nat.card_eq_fintype_card, card_f, f5]

private def decodeF : Fin f5 ≃ F :=
  (Fintype.equivFinOfCardEq card_F_eq).symm

private def decodeOrderF : Fin RO.orderF ≃ F :=
  (Fintype.equivFin F).symm

private theorem hu256 : (U256 : ℝ) = 2 ^ 256 := by
  rw [U256, Nat.cast_pow, Nat.cast_ofNat]

private theorem hf5 : (f5 : ℝ) = ((2 : ℝ) ^ 31 - 1) ^ 5 := by
  have h1 : (1 : ℕ) ≤ 2 ^ 31 := one_le_pow₀ (by decide)
  rw [f5, p, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-! ### Part 1: Concrete `Air`, unsatisfiable `Relation`, `Tables`, and F11 (`exact_registered`) -/

private theorem ofFn_deg {K : Type} [Field K] {n : ℕ} (v : Fin n → K) :
    (ofFn n v).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  apply ofFn_coeff_eq_zero_of_ge
  omega

private theorem one_add_sq_ne_zero_F (t : F) : (1 : F) + t ^ 2 ≠ 0 := by
  intro h
  have hsq : t ^ 2 = -1 := by linear_combination h
  have hirr := field_tower.1
  have hroot : (quadratic F).eval t = 0 := by simp [quadratic, hsq]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu; simp at this
  · have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hdeg := congrArg natDegree hq
    have hqd : (quadratic F).natDegree = 2 := by
      rw [quadratic, natDegree_sub_C, natDegree_X_pow]
    rw [hqd, natDegree_mul (X_sub_C_ne_zero t) hu.ne_zero, natDegree_X_sub_C, hq0] at hdeg
    omega

private abbrev Bits6 := Fin 6 → Bool

private def bits6Equiv : Bits6 ≃ Tail :=
  (Fintype.equivFinOfCardEq (by simp)).trans (Equiv.refl Tail)

private def mle6 (f : Tail → G) (r : Fin 6 → G) : G :=
  ∑ b : Bits6, f (bits6Equiv b) * ∏ j : Fin 6, if b j then r j else 1 - r j

private def finalRoundPoly (f g : Tail → G) (r : Fin 6 → G) (i : Fin 6) : G[X] :=
  ∑ b : Bits6,
    (∏ j : Fin 6,
      if j.val < i.val then C (if b j then r j else 1 - r j)
      else if j = i then (if b j then X else 1 - X)
      else 1) *
    (∑ c : Bits6,
      if (∀ j : Fin 6, j.val > i.val → c j = b j) then
        C (f (bits6Equiv b) * g (bits6Equiv c)) *
        (∏ j : Fin 6,
          if j.val < i.val then C (if c j then r j else 1 - r j)
          else if j = i then (if c j then X else 1 - X)
          else 1)
      else 0)

private theorem deg_lin_factor (b : Bool) : (if b then (X : G[X]) else 1 - X).natDegree ≤ 1 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (natDegree_sub_le 1 X).trans (max_le (by simp) (by simp))
  · simp

private theorem finalRoundPoly_deg (f g : Tail → G) (r : Fin 6 → G) (i : Fin 6) :
    (finalRoundPoly f g r i).natDegree ≤ 2 := by
  have hprod_le (b : Bits6) :
      (∏ j : Fin 6,
        if j.val < i.val then C (if b j then r j else 1 - r j)
        else if j = i then (if b j then X else 1 - X)
        else (1 : G[X])).natDegree ≤ 1 := by
    apply (natDegree_prod_le _ _).trans
    calc ∑ j : Fin 6, (if j.val < i.val then C (if b j then r j else 1 - r j)
            else if j = i then (if b j then X else 1 - X) else (1 : G[X])).natDegree
        = (if b i then (X : G[X]) else 1 - X).natDegree := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            by_cases hlt : j.val < i.val <;> simp [hlt, hji]
          · intro hi; exact (hi (mem_univ i)).elim
      _ ≤ 1 := deg_lin_factor (b i)
  apply natDegree_sum_le_of_forall_le
  intro b _
  apply (natDegree_mul_le).trans
  have h1 := hprod_le b
  have h2 : (∑ c : Bits6,
      if (∀ j : Fin 6, j.val > i.val → c j = b j) then
        C (f (bits6Equiv b) * g (bits6Equiv c)) *
        (∏ j : Fin 6,
          if j.val < i.val then C (if c j then r j else 1 - r j)
          else if j = i then (if c j then X else 1 - X)
          else 1)
      else 0).natDegree ≤ 1 := by
    apply natDegree_sum_le_of_forall_le
    intro c _
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans (hprod_le c)
    · simp
  omega

private def partialVal (f g : Tail → G) (r : Fin 6 → G) (k : ℕ) : G :=
  ∑ b : Bits6, ∑ c : Bits6,
    if (∀ j : Fin 6, j.val ≥ k → c j = b j) then
      f (bits6Equiv b) * g (bits6Equiv c) *
      (∏ j : Fin 6, if j.val < k then (if b j then r j else 1 - r j) else 1) *
      (∏ j : Fin 6, if j.val < k then (if c j then r j else 1 - r j) else 1)
    else 0

private theorem finalRoundPoly_eval (f g : Tail → G) (r : Fin 6 → G) (i : Fin 6) (t : G) :
    (finalRoundPoly f g r i).eval t =
    ∑ b : Bits6, ∑ c : Bits6,
      if (∀ j : Fin 6, j.val > i.val → c j = b j) then
        f (bits6Equiv b) * g (bits6Equiv c) *
        (∏ j : Fin 6, if j.val < i.val then (if b j then r j else 1 - r j)
                      else if j = i then (if b j then t else 1 - t) else 1) *
        (∏ j : Fin 6, if j.val < i.val then (if c j then r j else 1 - r j)
                      else if j = i then (if c j then t else 1 - t) else 1)
      else 0 := by
  unfold finalRoundPoly
  rw [eval_finsetSum]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_prod, eval_finsetSum, Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rw [eval_mul, eval_C, eval_prod]
    have hpe (d : Bits6) :
        (∏ j : Fin 6,
          (if j.val < i.val then C (if d j then r j else 1 - r j)
           else if j = i then (if d j then X else 1 - X) else 1).eval t) =
        ∏ j : Fin 6,
          if j.val < i.val then (if d j then r j else 1 - r j)
          else if j = i then (if d j then t else 1 - t) else 1 := by
      refine prod_congr rfl fun j _ => ?_
      by_cases h1 : j.val < i.val
      · simp [h1]
      · by_cases h2 : j = i
        · subst h2; cases d j <;> simp
        · simp [h1, h2]
    rw [hpe b, hpe c]; ring
  · rw [eval_zero, mul_zero]

private theorem finalRoundPoly_boundary (f g : Tail → G) (r : Fin 6 → G) (i : Fin 6) :
    boundary (finalRoundPoly f g r i) = partialVal f g r i.val := by
  unfold boundary partialVal
  rw [finalRoundPoly_eval, finalRoundPoly_eval, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have factor_split (d : Bits6) (t : G) :
      (∏ j : Fin 6, if j.val < i.val then (if d j then r j else 1 - r j)
                    else if j = i then (if d j then t else 1 - t) else 1) =
      (if d i then t else 1 - t) *
      (∏ j : Fin 6, if j.val < i.val then (if d j then r j else 1 - r j) else 1) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    have hself : (if i.val < i.val then (if d i then r i else 1 - r i)
                  else if i = i then (if d i then t else 1 - t) else 1) =
                 (if d i then t else 1 - t) := by simp
    rw [hself]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul]
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (mem_erase.mp hj).1
    simp [hne]
  by_cases hgt : ∀ j : Fin 6, j.val > i.val → c j = b j
  · have hge_iff : (∀ j : Fin 6, j.val ≥ i.val → c j = b j) ↔ c i = b i := by
      constructor
      · intro h; exact h i le_rfl
      · intro hci j hj
        by_cases heq : j = i
        · subst heq; exact hci
        · exact hgt j (lt_of_le_of_ne hj (fun h => heq (Fin.ext h.symm)))
    rw [if_pos hgt, if_pos hgt, factor_split b 0, factor_split c 0,
      factor_split b 1, factor_split c 1]
    cases hb : b i <;> cases hc : c i
    · rw [if_pos (hge_iff.mpr (by rw [hc, hb]))]; simp
    · rw [if_neg (mt hge_iff.mp (by rw [hc, hb]; decide))]; simp
    · rw [if_neg (mt hge_iff.mp (by rw [hc, hb]; decide))]; simp
    · rw [if_pos (hge_iff.mpr (by rw [hc, hb]))]; simp
  · have hnotge : ¬ ∀ j : Fin 6, j.val ≥ i.val → c j = b j := fun h =>
      hgt fun j hj => h j (le_of_lt hj)
    rw [if_neg hgt, if_neg hgt, if_neg hnotge, add_zero]

private theorem finalRoundPoly_eval_r (f g : Tail → G) (r : Fin 6 → G) (i : Fin 6) :
    (finalRoundPoly f g r i).eval (r i) = partialVal f g r (i.val + 1) := by
  rw [finalRoundPoly_eval]; unfold partialVal
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have hcond : (∀ j : Fin 6, j.val > i.val → c j = b j) ↔
               (∀ j : Fin 6, j.val ≥ i.val + 1 → c j = b j) := by
    constructor <;> intro h j hj <;> exact h j (by omega)
  have hprod (d : Bits6) :
      (∏ j : Fin 6, if j.val < i.val then (if d j then r j else 1 - r j)
                    else if j = i then (if d j then r i else 1 - r i) else 1) =
      (∏ j : Fin 6, if j.val < i.val + 1 then (if d j then r j else 1 - r j) else 1) := by
    refine prod_congr rfl fun j _ => ?_
    by_cases h1 : j.val < i.val
    · have h2 : j.val < i.val + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : j = i
      · subst h2; simp
      · have h3 : ¬ j.val < i.val + 1 := fun hlt => h2 (Fin.ext (by omega))
        simp [h1, h2, h3]
  by_cases hc : ∀ j : Fin 6, j.val > i.val → c j = b j
  · rw [if_pos hc, if_pos (hcond.mp hc), hprod b, hprod c]
  · rw [if_neg hc, if_neg (mt hcond.mpr hc)]

private theorem finalRoundPoly_chain (f g : Tail → G) (r : Fin 6 → G) :
    Chain (finalRoundPoly f g r) r (dot f g) (mle6 f r * mle6 g r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finalRoundPoly_boundary]; unfold partialVal dot
    have hsum : (∑ b : Bits6, ∑ c : Bits6,
        if (∀ j : Fin 6, j.val ≥ 0 → c j = b j) then
          f (bits6Equiv b) * g (bits6Equiv c) *
          (∏ j : Fin 6, if j.val < 0 then (if b j then r j else 1 - r j) else 1) *
          (∏ j : Fin 6, if j.val < 0 then (if c j then r j else 1 - r j) else 1)
        else 0) = ∑ b : Bits6, f (bits6Equiv b) * g (bits6Equiv b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb
        have hne : ¬ ∀ j : Fin 6, j.val ≥ 0 → c j = b j := fun h =>
          hcb (funext fun j => h j (Nat.zero_le _))
        rw [if_neg hne]
      · intro hb; exact (hb (mem_univ b)).elim
    exact hsum.trans (bits6Equiv.sum_comp fun t => f t * g t)
  · intro i
    rw [finalRoundPoly_boundary, finalRoundPoly_eval_r]; rfl
  · rw [finalRoundPoly_eval_r]; unfold partialVal mle6
    rw [Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have hall : ∀ j : Fin 6, j.val < (Fin.last 5).val + 1 := fun j => j.isLt
    have hvac : ∀ j : Fin 6, j.val ≥ (Fin.last 5).val + 1 → c j = b j := fun j hj => by
      have := j.isLt; simp [Fin.last] at hj; omega
    rw [if_pos hvac]
    have hp (d : Bits6) :
        (∏ j : Fin 6, if j.val < (Fin.last 5).val + 1 then (if d j then r j else 1 - r j) else 1) =
        ∏ j : Fin 6, if d j then r j else 1 - r j :=
      prod_congr rfl fun j _ => if_pos (hall j)
    rw [hp b, hp c]; ring

private theorem finalRoundPoly_prefix (f g : Tail → G) (r₁ r₂ : Fin 6 → G) (i : Fin 6)
    (h : ∀ j : Fin 6, j.val < i.val → r₁ j = r₂ j) :
    finalRoundPoly f g r₁ i = finalRoundPoly f g r₂ i := by
  unfold finalRoundPoly
  refine sum_congr rfl fun b _ => congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun j _ => ?_
    by_cases hlt : j.val < i.val
    · rw [if_pos hlt, if_pos hlt, h j hlt]
    · rw [if_neg hlt, if_neg hlt]
  · refine sum_congr rfl fun c _ => ?_
    split_ifs
    · congr 1
      refine prod_congr rfl fun j _ => ?_
      by_cases hlt : j.val < i.val
      · rw [if_pos hlt, if_pos hlt, h j hlt]
      · rw [if_neg hlt, if_neg hlt]
    · rfl

private def semConst (θ : F) : F := (ofFn 33 (fun _ => (1 : F))).eval θ

private def semRoundPoly (θ η : F) (z x : Fin 10 → F) (i : Fin 10) : F[X] :=
  C (semConst θ * η *
    ∏ j : Fin 10, if j.val < i.val then (1 - x j + z j * (2 * x j - 1)) else 1) *
  (C (1 - z i) + C (2 * z i - 1) * X)

private theorem semRoundPoly_deg (θ η : F) (z x : Fin 10 → F) (i : Fin 10) :
    (semRoundPoly θ η z x i).natDegree ≤ 27 := by
  unfold semRoundPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  · simp
  · exact (natDegree_C_mul_le _ _).trans (by simp)

private theorem contract_const (z : Fin 10 → F) (c : F) (n : ℕ) (x : Bits) (hn : n ≤ 10) :
    IOP.contract z (fun _ => c) n x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [IOP.contract, dif_pos (show n < 10 by omega)]
    rw [ih _ (by omega), ih _ (by omega), sub_self, zero_mul, add_zero]

private theorem semRoundPoly_chain (θ η : F) (z x : Fin 10 → F) :
    Chain (semRoundPoly θ η z x) x (semConst θ * η)
      (semConst θ * η * ∏ j : Fin 10, (1 - x j + z j * (2 * x j - 1))) := by
  have hlin (t a : F) : (1 - t) + (2 * t - 1) * a = 1 - a + t * (2 * a - 1) := by ring
  have hbound (i : Fin 10) :
      boundary (semRoundPoly θ η z x i) =
      semConst θ * η *
      ∏ j : Fin 10, if j.val < i.val then (1 - x j + z j * (2 * x j - 1)) else 1 := by
    unfold boundary semRoundPoly
    simp only [eval_mul, eval_C, eval_add, eval_X, mul_zero, mul_one, add_zero]
    ring
  have heval (i : Fin 10) :
      (semRoundPoly θ η z x i).eval (x i) =
      semConst θ * η *
      ∏ j : Fin 10, if j.val < i.val + 1 then (1 - x j + z j * (2 * x j - 1)) else 1 := by
    unfold semRoundPoly
    simp only [eval_mul, eval_C, eval_add, eval_X]
    rw [hlin, mul_assoc]
    congr 1
    rw [mul_comm]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    have hcur : (if i.val < i.val + 1 then (1 - x i + z i * (2 * x i - 1)) else 1) =
                (1 - x i + z i * (2 * x i - 1)) := if_pos (Nat.lt_succ_self _)
    rw [hcur]
    conv_lhs => rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    have hnot : (if i.val < i.val then (1 - x i + z i * (2 * x i - 1)) else (1 : F)) = 1 :=
      if_neg (Nat.lt_irrefl _)
    rw [hnot, one_mul]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (mem_erase.mp hj).1
    have hiff : j.val < i.val + 1 ↔ j.val < i.val := by
      constructor <;> intro hlt
      · exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun he => hne (Fin.ext he))
      · omega
    by_cases hlt : j.val < i.val
    · rw [if_pos hlt, if_pos (hiff.mpr hlt)]
    · rw [if_neg hlt, if_neg (mt hiff.mp hlt)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbound]
    have hp : (∏ j : Fin 10, if j.val < (0 : Fin 10).val then
        (1 - x j + z j * (2 * x j - 1)) else (1 : F)) = 1 :=
      prod_eq_one fun j _ => if_neg (Nat.not_lt_zero _)
    rw [hp, mul_one]
  · intro i; rw [hbound, heval]; rfl
  · rw [heval]
    exact congrArg (semConst θ * η * ·) (prod_congr rfl fun j _ => if_pos j.isLt)

private theorem semRoundPoly_prefix (θ η : F) (z x₁ x₂ : Fin 10 → F) (i : Fin 10)
    (h : ∀ j : Fin 10, j.val < i.val → x₁ j = x₂ j) :
    semRoundPoly θ η z x₁ i = semRoundPoly θ η z x₂ i := by
  unfold semRoundPoly
  congr 2; congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases hlt : j.val < i.val
  · rw [if_pos hlt, if_pos hlt, h j hlt]
  · rw [if_neg hlt, if_neg hlt]

private def oodWeight (t : F) (r : Row) : G :=
  probeGeometry.e ((1 + t ^ 2) ^ 512)⁻¹ * (probeGeometry.circle.poly (Pi.single r 1)).eval (probeGeometry.e t)

private theorem oodWeight_law (t : F) (q : F[X])
    (hq : probeGeometry.circle.poly (fun i => probeGeometry.e (probeGeometry.read q i)) = q.map probeGeometry.e) :
    probeGeometry.e ((1 + t ^ 2) ^ 512) * dot (fun r => probeGeometry.e (probeGeometry.read q r)) (oodWeight t) =
      probeGeometry.e (q.eval t) := by
  have hlin : probeGeometry.circle.poly (fun i => probeGeometry.e (probeGeometry.read q i)) =
      ∑ r : Row, probeGeometry.e (probeGeometry.read q r) • probeGeometry.circle.poly (Pi.single r 1) := by
    have hv : (fun i : Row => probeGeometry.e (probeGeometry.read q i)) =
        ∑ r : Row, probeGeometry.e (probeGeometry.read q r) • Pi.single r (1 : G) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact sum_congr rfl fun r _ => map_smul _ _ _
  have heval : dot (fun r => probeGeometry.e (probeGeometry.read q r)) (oodWeight t) =
      probeGeometry.e ((1 + t ^ 2) ^ 512)⁻¹ * (q.map probeGeometry.e).eval (probeGeometry.e t) := by
    unfold dot oodWeight
    rw [← hq, hlin, eval_finsetSum, Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [eval_smul, smul_eq_mul]; ring
  rw [heval, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero 512 (one_add_sq_ne_zero_F t)),
    map_one, one_mul, eval_map_apply]

private theorem oodWeight_endpoint (t : F) (q : F[X])
    (hq : probeGeometry.circle.poly (fun i => probeGeometry.e (probeGeometry.read q i)) = q.map probeGeometry.e) :
    q.eval t = (1 + t ^ 2) ^ 512 * Function.invFun probeGeometry.e
      (dot (fun r => probeGeometry.e (probeGeometry.read q r)) (oodWeight t)) := by
  have hlaw := oodWeight_law t q hq
  have hdot : dot (fun r => probeGeometry.e (probeGeometry.read q r)) (oodWeight t) =
      probeGeometry.e (((1 + t ^ 2) ^ 512)⁻¹ * q.eval t) := by
    rw [map_mul, ← hlaw, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero 512 (one_add_sq_ne_zero_F t)), map_one, one_mul]
  rw [hdot, Function.leftInverse_invFun probeGeometry.e.injective, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 512 (one_add_sq_ne_zero_F t)), one_mul]

def p4Air : Air F G where
  terminal := fun _ θ z _ η x _ =>
    semConst θ * η * ∏ j : Fin 10, (1 - x j + z j * (2 * x j - 1))
  weight := fun _ pts j r =>
    if j.val < 4 then 0
    else if j.val = 4 then oodWeight pts.1 r
    else if j.val = 5 then oodWeight pts.2.1 r
    else oodWeight pts.2.2 r
  inactive := fun _ => 0
  finalEval := mle6
  queryWeight := fun i t =>
    ((lastBasis G).poly (Pi.single t 1)).eval (eHom (bHom (zNodeM i)))
  rows := fun _ _ _ _ => 1
  sums := fun _ _ => 0
  maskTotal := fun _ => 0
  link := fun _ _ => 0

def p4Relation : Relation M F where
  lanes := fun _ _ _ => 1
  copies := fun _ _ => 0

theorem p4Relation_no_witness : ¬ ∃ a, Valid p4Relation a := by
  rintro ⟨a, ha, _⟩
  have h0 := ha default 0
  simp [p4Relation] at h0

theorem p4RowLayout : RowLayout probeGeometry p4Air (Equiv.refl Row) p4Relation :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ => rfl⟩

private def emptyLinks : (Fin 27 → Row → F) → Links F := fun _ =>
  ⟨∅, fun _ => 0, fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
   fun _ h => (Finset.notMem_empty _ h).elim⟩

private def bitsEquiv : Bits ≃ IOP.Row :=
  (Fintype.equivFinOfCardEq (show Fintype.card Bits = 1024 by simp)).trans
    (Fintype.equivFinOfCardEq (show Fintype.card IOP.Row = 1024 by
      simp [IOP.Row, IOP.Mid, IOP.Tail, IOP.Lane])).symm

private def mkDirection {I : Type} [Fintype I] (v : I → Col → G) : Direction G :=
  if h : ∃ i j, v i j ≠ 0 then
    let i := h.choose
    if h1 : ∃ k : Fin 29, v i k.succ ≠ 0 then
      let k := h1.choose
      ⟨k, fun r => fun _ =>
        ⟨C (v i 0 + ∑ l ∈ univ.erase k, (if hl : l ≠ k then r ⟨l, hl⟩ else 0) * v i l.succ) +
         C (v i k.succ) * X,
         (natDegree_add_le _ _).trans (max_le (le_trans (le_of_eq (natDegree_C _)) (Nat.zero_le 1))
           ((natDegree_C_mul_le _ _).trans (by simp)))⟩⟩
    else
      ⟨0, fun r => fun _ =>
        ⟨C (v i 0 + ∑ l ∈ univ.erase (0 : Fin 29),
            (if hl : l ≠ 0 then r ⟨l, hl⟩ else 0) * v i l.succ) +
         C (v i (0 : Fin 29).succ) * X,
         (natDegree_add_le _ _).trans (max_le (le_trans (le_of_eq (natDegree_C _)) (Nat.zero_le 1))
           ((natDegree_C_mul_le _ _).trans (by simp)))⟩⟩
  else
    ⟨0, fun _ => fun _ => ⟨0, by simp⟩⟩

private theorem mkDirection_spec {I : Type} [Fintype I] (v : I → Col → G) (g : Coeff G)
    (h : ∃ i j, v i j ≠ 0) :
    let c := mkDirection v
    ∃ i, (∃ j, v i j ≠ 0) ∧
      (v i c.1.succ ≠ 0 ∨ ∀ j : Fin 29, v i j.succ = 0) ∧
      Recorded (c.2 (rest c.1 g))
        (C (batch g (v i) - g c.1 * v i c.1.succ) + C (v i c.1.succ) * X) := by
  have hsum_eq (i : I) (k : Fin 29) :
      v i 0 + ∑ l ∈ univ.erase k, (if hl : l ≠ k then rest k g ⟨l, hl⟩ else 0) * v i l.succ =
      batch g (v i) - g k * v i k.succ := by
    have heq : (∑ l ∈ univ.erase k, (if hl : l ≠ k then rest k g ⟨l, hl⟩ else 0) * v i l.succ) =
        ∑ l ∈ univ.erase k, g l * v i l.succ := by
      refine sum_congr rfl fun l hl => ?_
      rw [dif_pos (mem_erase.mp hl).1]; rfl
    rw [heq]; unfold batch; simp only [smul_eq_mul]
    have hsplit := (sum_erase_add (s := univ) (f := fun l => g l * v i l.succ) (mem_univ k)).symm
    linear_combination -hsplit
  have hi : ∃ j, v h.choose j ≠ 0 := h.choose_spec
  by_cases h1 : ∃ k : Fin 29, v h.choose k.succ ≠ 0
  · refine ⟨h.choose, hi, Or.inl ?_, 0, ?_⟩
    · unfold mkDirection; rw [dif_pos h]; dsimp only; rw [dif_pos h1]; exact h1.choose_spec
    · unfold mkDirection; rw [dif_pos h]; dsimp only; rw [dif_pos h1]; dsimp only
      rw [hsum_eq h.choose h1.choose]
  · have h1' : ∀ k : Fin 29, v h.choose k.succ = 0 := by push Not at h1; exact h1
    refine ⟨h.choose, hi, Or.inr h1', 0, ?_⟩
    unfold mkDirection; rw [dif_pos h]; dsimp only; rw [dif_neg h1]; dsimp only
    rw [hsum_eq h.choose 0]

private def slotList (c : Candidates F) : Fin 469 → Tuple F :=
  fun k =>
    if h : k.val < c.list.card then
      ((Fintype.equivFinOfCardEq (Fintype.card_coe c.list)).symm ⟨k.val, h⟩).val
    else fun _ => 0

private theorem mem_slotList {c : Candidates F} {v : Tuple F} (hv : v ∈ c.list) :
    ∃ k : Fin 469, slotList c k = v := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe c.list)
  let idx := e ⟨v, hv⟩
  have hlt : idx.val < 469 := lt_of_lt_of_le idx.isLt c.cap
  refine ⟨⟨idx.val, hlt⟩, ?_⟩
  unfold slotList; rw [dif_pos idx.isLt]
  have heq : (⟨idx.val, idx.isLt⟩ : Fin c.list.card) = idx := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

private def stratCands (P : Prover probeGeometry Record.excluded) (t : Test)
    (ht : Test.theta.ctorIdx < t.ctorIdx)
    (h : History (Game probeGeometry Record.excluded) t) : Candidates F :=
  (circle_candidates _ (bHom.injective.comp (distinctNodes probeGeometry probeCodes))
    (received probeGeometry Record.excluded P ht h)).choose

private theorem productPoly_deg {I : Type} [Fintype I] (u w : Block I G) :
    (productPoly u w).natDegree ≤ 6 := by
  unfold productPoly
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ => ofFn_deg _

private def subShort {d : ℕ} (a : Short G d) (b : G[X]) (hb : b.natDegree ≤ d) : Short G d :=
  ⟨a.val - b, (natDegree_sub_le a.val b).trans (max_le a.property hb)⟩

private def stratAffineBatch (P : Prover probeGeometry Record.excluded)
    (h : History (Game probeGeometry Record.excluded) .affineBatch) :
    (Game probeGeometry Record.excluded .affineBatch).message :=
  let cands := stratCands P .affineBatch (by decide) h
  let o : Triple (Outside Record.excluded) := h ⟨.ood, by decide⟩
  let pts : Triple F := (o.1.val, o.2.1.val, o.2.2.val)
  let xsem : Fin 10 → F := h ⟨.masked, by decide⟩
  let claims := P.claims (restrict (by decide) h)
  let ends := P.endpoints h
  let ans : Answers F := fun j =>
    if hj : j.val < 4 then claims ⟨j.val, hj⟩ else ends ⟨j.val - 4, by omega⟩
  ⟨direction (fun x j => eHom (received probeGeometry Record.excluded P (by decide) h x j)),
   fun idx =>
     let v := slotList cands idx.2
     if idx.1 = 0 then mkDirection (parityVec probeGeometry v)
     else mkDirection (fun (i : Fin 7) (j : Col) =>
       eHom (ans i j) - dot (fun r => eHom (data probeGeometry v j r))
         (p4Air.weight xsem pts i))⟩

private def stratKappa (P : Prover probeGeometry Record.excluded)
    (h : History (Game probeGeometry Record.excluded) .kappa) :
    (Game probeGeometry Record.excluded .kappa).message :=
  let cands := stratCands P .kappa (by decide) h
  let o : Triple (Outside Record.excluded) := h ⟨.ood, by decide⟩
  let pts : Triple F := (o.1.val, o.2.1.val, o.2.2.val)
  let xsem : Fin 10 → F := h ⟨.masked, by decide⟩
  let g : Coeff G := h ⟨.affineBatch, by decide⟩
  let claims := P.claims (restrict (by decide) h)
  let ends := P.endpoints (restrict (by decide) h)
  let ans : Answers F := fun j =>
    if hj : j.val < 4 then claims ⟨j.val, hj⟩ else ends ⟨j.val - 4, by omega⟩
  let inact : G := P.inactive h
  let cp := combined (fun j => batch g (fun c => eHom (ans j c))) inact
  fun k =>
    let v := slotList cands k
    let pr := batch g (fun j i => eHom (data probeGeometry v j i))
    let tp := combined (fun j => dot pr (p4Air.weight xsem pts j)) (dot pr p4Air.inactive)
    ⟨cp - tp, (natDegree_sub_le _ _).trans (max_le (ofFn_deg _) (ofFn_deg _))⟩

private def stratFold0 (P : Prover probeGeometry Record.excluded)
    (h : History (Game probeGeometry Record.excluded) .fold₀) :
    (Game probeGeometry Record.excluded .fold₀).message :=
  let cands := stratCands P .fold₀ (by decide) h
  let o : Triple (Outside Record.excluded) := h ⟨.ood, by decide⟩
  let pts : Triple F := (o.1.val, o.2.1.val, o.2.2.val)
  let xsem : Fin 10 → F := h ⟨.masked, by decide⟩
  let g : Coeff G := h ⟨.affineBatch, by decide⟩
  let kap : F := h ⟨.kappa, by decide⟩
  let wt : Row → G := fun i =>
    (combined (fun j => p4Air.weight xsem pts j i) (p4Air.inactive i)).eval (probeGeometry.e kap)
  let fst := P.first h
  ⟨initialChannels probeGeometry Record.excluded P (by decide) h,
   fun k =>
     let v := slotList cands k
     let pr := batch g (fun j i => probeGeometry.e (data probeGeometry v j i))
     subShort fst (productPoly pr wt) (productPoly_deg pr wt)⟩

private def stratFold1 (P : Prover probeGeometry Record.excluded)
    (h : History (Game probeGeometry Record.excluded) .fold₁) :
    (Game probeGeometry Record.excluded .fold₁).message :=
  let cands := stratCands P .fold₁ (by decide) h
  let o : Triple (Outside Record.excluded) := h ⟨.ood, by decide⟩
  let pts : Triple F := (o.1.val, o.2.1.val, o.2.2.val)
  let xsem : Fin 10 → F := h ⟨.masked, by decide⟩
  let g : Coeff G := h ⟨.affineBatch, by decide⟩
  let kap : F := h ⟨.kappa, by decide⟩
  let a0 : G := h ⟨.fold₀, by decide⟩
  let wt : Row → G := fun i =>
    (combined (fun j => p4Air.weight xsem pts j i) (p4Air.inactive i)).eval (probeGeometry.e kap)
  let snd := P.second h
  ⟨laterChannels probeGeometry Record.excluded P h,
   fun k =>
     let v := slotList cands k
     let pr := batch g (fun j i => probeGeometry.e (data probeGeometry v j i))
     subShort snd (productPoly (fold a0 pr) (dual a0 wt)) (productPoly_deg _ _)⟩

private def stratResidual (P : Prover probeGeometry Record.excluded)
    (h : History (Game probeGeometry Record.excluded) .residual) :
    (Game probeGeometry Record.excluded .residual).message :=
  let a0 : G := h ⟨.fold₀, by decide⟩
  let a1 : G := h ⟨.fold₁, by decide⟩
  let q : Sample := h ⟨.queries, by decide⟩
  let U_ch := initialChannels probeGeometry Record.excluded P (by decide) h
  let V_fn := P.V (restrict (by decide) h)
  let V_ch := laterChannels probeGeometry Record.excluded P (restrict (by decide) h)
  let fin := P.final (restrict (by decide) h)
  let lft : Line₁ → G := fun i => mix U_ch a0 i - V_fn i
  let rgt : Line₁ → G := fun i =>
    mix V_ch a1 i.1 - ((lastBasis G).poly fin).eval (eHom (bHom (zNodeM i.1)))
  let res (v : Line₁ → G) : G[X] := ofFn 21 (fun i => v (order q i).val)
  fun k => if k = 0 then ⟨res lft, ofFn_deg _⟩ else ⟨res rgt, ofFn_deg _⟩

private def stratFinalBatch (P : Prover probeGeometry Record.excluded)
    (h : History (Game probeGeometry Record.excluded) .finalBatch) :
    (Game probeGeometry Record.excluded .finalBatch).message :=
  let o : Triple (Outside Record.excluded) := h ⟨.ood, by decide⟩
  let pts : Triple F := (o.1.val, o.2.1.val, o.2.2.val)
  let xsem : Fin 10 → F := h ⟨.masked, by decide⟩
  let kap : F := h ⟨.kappa, by decide⟩
  let a0 : G := h ⟨.fold₀, by decide⟩
  let a1 : G := h ⟨.fold₁, by decide⟩
  let q : Sample := h ⟨.queries, by decide⟩
  let rh : G := eHom (h ⟨.residual, by decide⟩)
  let wt : Row → G := fun i =>
    (combined (fun j => p4Air.weight xsem pts j i) (p4Air.inactive i)).eval (eHom kap)
  let fld := dual a1 (dual a0 wt)
  let V_ch := laterChannels probeGeometry Record.excluded P (restrict (by decide) h)
  let sndOut := (P.second (restrict (by decide) h)).val.eval a1
  let fin := P.final (restrict (by decide) h)
  let qClaim := (ofFn 21 (fun i => mix V_ch a1 (order q i).val.1)).eval rh
  let qWt : Tail → G := fun t =>
    (ofFn 21 (fun i => p4Air.queryWeight (order q i).val.1 t)).eval rh
  fun _ => ⟨C (sndOut - dot fin fld) + C (qClaim - dot fin qWt) * X,
    (natDegree_add_le _ _).trans (max_le (le_trans (le_of_eq (natDegree_C _)) (Nat.zero_le 1))
      ((natDegree_C_mul_le _ _).trans (by simp)))⟩

private def stratFinalRounds (P : Prover probeGeometry Record.excluded)
    (h : History (Game probeGeometry Record.excluded) .finalRounds) :
    (Game probeGeometry Record.excluded .finalRounds).message :=
  fun i pre =>
    let o : Triple (Outside Record.excluded) := h ⟨.ood, by decide⟩
    let pts : Triple F := (o.1.val, o.2.1.val, o.2.2.val)
    let xsem : Fin 10 → F := h ⟨.masked, by decide⟩
    let kap : F := h ⟨.kappa, by decide⟩
    let a0 : G := h ⟨.fold₀, by decide⟩
    let a1 : G := h ⟨.fold₁, by decide⟩
    let q : Sample := h ⟨.queries, by decide⟩
    let rh : G := eHom (h ⟨.residual, by decide⟩)
    let fb : G := eHom (h ⟨.finalBatch, by decide⟩)
    let wt : Row → G := fun k =>
      (combined (fun j => p4Air.weight xsem pts j k) (p4Air.inactive k)).eval (eHom kap)
    let fld := dual a1 (dual a0 wt)
    let qWt : Tail → G := fun t =>
      (ofFn 21 (fun k => p4Air.queryWeight (order q k).val.1 t)).eval rh
    let lw : Tail → G := fld + fb • qWt
    let fin := P.final (restrict (by decide) h)
    let cert := P.certificate h i pre
    let tru := finalRoundPoly fin lw (fun j => eHom (pre j)) i
    fun _ => subShort cert tru (finalRoundPoly_deg _ _ _ _)

def p4Strategy (P : Prover probeGeometry Record.excluded) :
    Strategy (Game probeGeometry Record.excluded)
  | .copy => fun _ _ =>
      (⟨fun _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩,
       ⟨fun _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩)
  | .theta => fun _ _ => ⟨ofFn 33 (fun _ => (1 : F)), ofFn_deg _⟩
  | .equality => fun h _ _ _ =>
      let θ : F := h ⟨.theta, by decide⟩
      ⟨C (semConst θ) + C (0 : F) * X,
        (natDegree_add_le _ _).trans (max_le (le_trans (le_of_eq (natDegree_C _)) (Nat.zero_le 1))
          (by simp))⟩
  | .mu => fun h _ =>
      let θ : F := h ⟨.theta, by decide⟩
      ⟨ofFn 5 (Fin.cons (semConst θ) (fun _ => 0)), ofFn_deg _⟩
  | .eta => fun h _ =>
      let θ : F := h ⟨.theta, by decide⟩
      let tot : F := P.total h
      ⟨C (0 - tot) + C (semConst θ) * X,
        (natDegree_add_le _ _).trans (max_le (le_trans (le_of_eq (natDegree_C _)) (Nat.zero_le 1))
          ((natDegree_C_mul_le _ _).trans (by simp)))⟩
  | .masked => fun h =>
      let θ : F := h ⟨.theta, by decide⟩
      let z : Fin 10 → F := h ⟨.equality, by decide⟩
      let η : F := h ⟨.eta, by decide⟩
      ⟨P.semantic h,
       fun i _ pre => ⟨semRoundPoly θ η z pre i, semRoundPoly_deg θ η z pre i⟩⟩
  | .ood => fun h => stratCands P .ood (by decide) h
  | .affineBatch => stratAffineBatch P
  | .kappa => stratKappa P
  | .fold₀ => stratFold0 P
  | .fold₁ => stratFold1 P
  | .queries => successes probeGeometry Record.excluded P
  | .residual => stratResidual P
  | .finalBatch => stratFinalBatch P
  | .finalRounds => stratFinalRounds P

theorem p4Tables (P : Prover probeGeometry Record.excluded)
    (r : Coins probeGeometry Record.excluded) :
    Tables probeGeometry p4Air Record.excluded (run probeGeometry Record.excluded P r)
      r (p4Strategy P) bitsEquiv emptyLinks := by
  have hcand (i : Test) (hi : Test.theta.ctorIdx < i.ctorIdx) {v : Tuple F}
      (hv : listed probeGeometry (run probeGeometry Record.excluded P r) v) :
      v ∈ (stratCands P i hi (before _ i r)).list := by
    unfold stratCands
    have heq : (↑((circle_candidates _ (bHom.injective.comp (distinctNodes probeGeometry probeCodes))
        (received probeGeometry Record.excluded P hi (before _ i r))).choose : Candidates F).list : Set _) =
        matching (bHom ∘ tNode) (word probeGeometry (run probeGeometry Record.excluded P r)) 1024 101951 :=
      (circle_candidates _ (bHom.injective.comp (distinctNodes probeGeometry probeCodes))
        (received probeGeometry Record.excluded P hi (before _ i r))).choose_spec
    change v ∈ (↑_ : Set _)
    rw [heq, matches_iff]
    exact hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- FinalTests
    refine ⟨?_, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨0, rfl⟩, ?_⟩
    · intro v i
      unfold p4Air dot probeGeometry
      have hv : v = ∑ t : Tail, v t • Pi.single t (1 : G) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum, eval_finsetSum]
      refine sum_congr rfl fun t _ => ?_
      rw [map_smul, eval_smul, smul_eq_mul]
    · refine ⟨finalRoundPoly (run probeGeometry Record.excluded P r).final
        (lastWeight probeGeometry p4Air Record.excluded r)
        (lastPoint probeGeometry Record.excluded r),
        finalRoundPoly_chain _ _ _, fun i => ⟨0, ?_⟩⟩
      dsimp only [msg, play, before, p4Strategy, stratFinalRounds, subShort]
      apply congrArg ((P.certificate (before _ .finalRounds r) i (prefixAt i (r .finalRounds))).val - ·)
      exact finalRoundPoly_prefix _ _ _ _ i (fun j hj => by
        unfold lastPoint prefixAt earlier; simp [show j < i from hj]; rfl)
  · -- parity
    intro v hv hne
    obtain ⟨k, hk⟩ := mem_slotList (hcand .affineBatch (by decide) hv)
    obtain ⟨i, hi, hslope, hrec⟩ := mkDirection_spec (parityVec probeGeometry v) (γ probeGeometry Record.excluded r) hne
    refine ⟨i, hi, (0, k), ?_, ?_⟩
    · dsimp only [msg, play, before, p4Strategy, stratAffineBatch]; rw [hk]; exact hslope
    · dsimp only [msg, play, before, p4Strategy, stratAffineBatch]; rw [hk]; exact hrec
  · -- values
    intro v hv _ hne
    obtain ⟨k, hk⟩ := mem_slotList (hcand .affineBatch (by decide) hv)
    obtain ⟨i, hi, hslope, hrec⟩ := mkDirection_spec
      (discrepancy probeGeometry p4Air Record.excluded (run probeGeometry Record.excluded P r) r v)
      (γ probeGeometry Record.excluded r) hne
    refine ⟨i, hi, (1, k), ?_, ?_⟩
    · dsimp only [msg, play, before, p4Strategy, stratAffineBatch]; rw [hk]; exact hslope
    · dsimp only [msg, play, before, p4Strategy, stratAffineBatch]; rw [hk]; exact hrec
  · -- kappa
    intro v hv _
    obtain ⟨k, hk⟩ := mem_slotList (hcand .kappa (by decide) hv)
    refine ⟨k, ?_⟩
    dsimp only [msg, play, before, p4Strategy, stratKappa]; rw [hk]; rfl
  · -- first
    intro v hv _
    obtain ⟨k, hk⟩ := mem_slotList (hcand .fold₀ (by decide) hv)
    refine ⟨k, ?_⟩
    dsimp only [msg, play, before, p4Strategy, stratFold0, subShort]; rw [hk]
    unfold firstError primal weights
    exact congrArg (_ - ·) (congrArg₂ productPoly rfl rfl)
  · -- second
    intro v hv _
    obtain ⟨k, hk⟩ := mem_slotList (hcand .fold₁ (by decide) hv)
    refine ⟨k, ?_⟩
    dsimp only [msg, play, before, p4Strategy, stratFold1, subShort]; rw [hk]
    unfold secondError primal weights α
    exact congrArg (_ - ·) (congrArg₂ productPoly (congrArg₂ fold rfl rfl) (congrArg₂ dual rfl rfl))
  · -- endpoint
    intro v _ hc j
    have h4 : forms probeGeometry p4Air Record.excluded r 4 =
        oodWeight (points probeGeometry Record.excluded r).1 := by
      funext row; simp [forms, p4Air]
    have h5 : forms probeGeometry p4Air Record.excluded r 5 =
        oodWeight (points probeGeometry Record.excluded r).2.1 := by
      funext row; simp [forms, p4Air]
    have h6 : forms probeGeometry p4Air Record.excluded r 6 =
        oodWeight (points probeGeometry Record.excluded r).2.2 := by
      funext row; simp [forms, p4Air]
    unfold trueAnswers data
    rw [h4, h5, h6]
    exact ⟨oodWeight_endpoint (points probeGeometry Record.excluded r).1 (v j) (hc j),
           oodWeight_endpoint (points probeGeometry Record.excluded r).2.1 (v j) (hc j),
           oodWeight_endpoint (points probeGeometry Record.excluded r).2.2 (v j) (hc j)⟩
  · -- semantic
    intro v _ _
    let θ : F := r .theta
    let z : Fin 10 → F := r .equality
    let μ : F := r .mu
    let η : F := r .eta
    let xsem : Fin 10 → F := r .masked
    have hconst_tbl : table probeGeometry p4Air Record.excluded r bitsEquiv v =
        fun _ => semConst θ := rfl
    have hinterp : interp probeGeometry p4Air Record.excluded r bitsEquiv v = semConst θ := by
      unfold interp; rw [hconst_tbl]; exact contract_const z (semConst θ) 10 _ le_rfl
    have hhel : (helperPoly probeGeometry p4Air Record.excluded r bitsEquiv v).eval μ = semConst θ := by
      unfold helperPoly
      rw [hinterp, ofFn_eq_sum_monomial, eval_finsetSum, Fin.sum_univ_five]
      simp only [eval_monomial]
      change semConst θ * μ ^ 0 + 0 * μ ^ 1 + 0 * μ ^ 2 + 0 * μ ^ 3 + 0 * μ ^ 4 = semConst θ
      ring
    refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · intro ⟨i, hi⟩; exact ⟨i, hi, 0, rfl⟩
    · intro i ⟨x, hx⟩
      refine ⟨x, hx, 0, ?_⟩
      change C (semConst θ) + C (0 : F) * X =
        erasePoly z (table probeGeometry p4Air Record.excluded r bitsEquiv v) i x
      unfold erasePoly; dsimp only
      rw [hconst_tbl, contract_const _ _ i.val _ (by omega),
        contract_const _ _ i.val _ (by omega), sub_self]
    · refine ⟨0, ?_⟩
      change ofFn 5 (Fin.cons (semConst θ) (fun _ => 0)) =
        helperPoly probeGeometry p4Air Record.excluded r bitsEquiv v
      unfold helperPoly; rw [hinterp]; rfl
    · refine ⟨0, ?_⟩
      change C (0 - (run probeGeometry Record.excluded P r).total) + C (semConst θ) * X =
        totalError probeGeometry p4Air Record.excluded (run probeGeometry Record.excluded P r) r bitsEquiv v
      unfold totalError; rw [hhel]; rfl
    · refine ⟨0, ?_⟩
      have htot : trueTotal probeGeometry p4Air Record.excluded r bitsEquiv v = semConst θ * η := by
        unfold trueTotal
        change (0 : F) + (helperPoly probeGeometry p4Air Record.excluded r bitsEquiv v).eval μ * η = _
        rw [zero_add, hhel]
      rw [htot]
      have hch := semRoundPoly_chain θ η z xsem
      convert hch using 1
      · funext i
        exact semRoundPoly_prefix θ η z (prefixAt i xsem) xsem i (fun j hj => by
          unfold prefixAt earlier; simp [show j < i from hj])
      · rfl
  · -- copy
    refine ⟨?_, fun _ _ => by simp [p4Air, emptyLinks], ?_, ?_⟩
    · intro n hn hle h0
      have hM : (n : M) = 0 := bHom.injective (by simpa using h0)
      have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hM
      unfold p at hd; omega
    · intro _ _ _ ⟨i, hi, _⟩; exact (Finset.notMem_empty i hi).elim
    · intro _ _ _
      constructor <;> intro _ _ <;> simp [emptyLinks, Links.numerator, Links.residues, Links.values, p4Air]

private def anyScan : Scan :=
  ⟨(univ : Finset Line₁).toList, nodup_toList _, by ext x; simp⟩

attribute [-instance] Fintype.decidablePiFintype in
/-- Probe 1 (F11): Joint non-degenerate satisfiability of `V2.Sound.Concrete.exact_registered`
    over `(M, F, G)` on the unsatisfiable relation `p4Relation`. -/
theorem exact_registered_probe (bch : BCH25_Theorem_4_6 G)
    (P : Prover probeGeometry Record.excluded) :
    prob (event fun r : Coins probeGeometry Record.excluded =>
      Accept probeGeometry p4Air Record.excluded (run probeGeometry Record.excluded P r) r) ≤ R ∧
    R < unit133 := by
  have h := Concrete.exact_registered probeGeometry p4Air (p4Strategy P) P anyScan
    (Equiv.refl Row) p4Relation probeCodes p4RowLayout (p4Tables P) bch
  refine ⟨(bind_event _ _ fun r hr =>
    occurs.mpr (no_witness probeGeometry p4Air Record.excluded _ r anyScan (Equiv.refl Row)
      p4Relation hr p4Relation_no_witness)).trans h.1, h.2⟩

/-! ### Part 2: F5 — Joint non-degenerate satisfiability and non-vacuity of `V2.Sound.RO.scheduled` -/

section ROProbe

open V2.Sound.RO

local notation "Sp" => Game probeGeometry Record.excluded

private def probePacking : Packing (v2 decodeOrderF) Sp :=
  Classical.choice (encodable decodeOrderF probeGeometry)

private def probeSampler : Sampler Sp (Raw (v2 decodeOrderF)) :=
  grouped (v2 decodeOrderF) Sp probePacking

/-- Binary encoding of a natural number into `k` bits (LSB first). -/
private def natBits : (k : ℕ) → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: natBits k (n / 2)

private theorem natBits_len (k n : ℕ) : (natBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natBits, ih]

private theorem natBits_inj {k n m : ℕ} (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : natBits k n = natBits k m) : n = m := by
  induction k generalizing n m with
  | zero => omega
  | succ k ih =>
    simp only [natBits, List.cons.injEq] at h
    have hq : n / 2 = m / 2 := ih (by omega) (by omega) h.2
    have h1 : (n % 2 == 1) = (m % 2 == 1) := h.1
    have hr : n % 2 = m % 2 := by
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hn2 with hna | hna <;> rcases hm2 with hma | hma <;> simp_all
    omega

private def line1Idx : Line₁ ≃ Fin (2 ^ 21) :=
  Fintype.equivFinOfCardEq (by simp [Line₁, Line₂])

private def line2Idx : Line₂ ≃ Fin (2 ^ 19) :=
  Fintype.equivFinOfCardEq (by simp [Line₂])

/-- Payload type carrying either leaf data or a committed Fiat–Shamir transcript prefix. -/
inductive ProbePayload
  | leaf (c1 : Lane → (Fin 27 → M) × F) (c2 : Lane → Fin 2 → F) (fld : Lane → G)
  | ask (w : Coins probeGeometry Record.excluded) (T : Messages M F G) (r1 r2 r3 : Digest)

private def zeroPayload : ProbePayload :=
  .leaf (fun _ => (fun _ => 0, 0)) (fun _ _ => 0) (fun _ => 0)

private def zeroMessages : Messages M F G where
  base _ _ := 0
  mask _ := 0
  helpers _ _ := 0
  total := 0
  semantic _ := ⟨0, by simp⟩
  answers _ _ := 0
  inactive := 0
  first := ⟨0, by simp⟩
  V _ := 0
  second := ⟨0, by simp⟩
  final _ := 0
  certificate _ := ⟨0, by simp⟩

private def probeLayout : Layout M F G ProbePayload where
  zero := zeroPayload
  c1 p l := match p with | .leaf a _ _ => a l | _ => (fun _ => 0, 0)
  c2 p l := match p with | .leaf _ b _ => b l | _ => fun _ => 0
  fold p l := match p with | .leaf _ _ c => c l | _ => 0
  path i := natBits 21 (line1Idx i).val
  height i := natBits_len 21 _
  distinct i j h := line1Idx.injective (Fin.ext (natBits_inj (line1Idx i).isLt (line1Idx j).isLt h))
  foldedPath i := natBits 21 (line2Idx i).val
  foldedHeight i := natBits_len 21 _
  foldedDistinct i j h := line2Idx.injective (Fin.ext (natBits_inj
    ((line2Idx i).isLt.trans (by decide : 2 ^ 19 < 2 ^ 21))
    ((line2Idx j).isLt.trans (by decide : 2 ^ 19 < 2 ^ 21)) h))

/-- Reconstruct a constant-history `Prover` whose committed words come from `RO.read`
    on `pre` at `(r1, r2, r3)` and whose non-Merkle messages come from `T`. -/
private def proverOf (pre : Log ProbePayload (Raw (v2 decodeOrderF)))
    (r1 r2 r3 : Digest) (T : Messages M F G) : Prover probeGeometry Record.excluded where
  base i := (probeLayout.c1 (RO.read pre r1 (probeLayout.path i.1) probeLayout.zero) i.2).1
  mask i := (probeLayout.c1 (RO.read pre r1 (probeLayout.path i.1) probeLayout.zero) i.2).2
  helpers _ i := probeLayout.c2 (RO.read pre r2 (probeLayout.path i.1) probeLayout.zero) i.2
  total _ := T.total
  semantic _ j _ := T.semantic j
  claims _ j := T.answers (Fin.castLE (by decide) j)
  endpoints _ j := T.answers ⟨j.val + 4, by omega⟩
  inactive _ := T.inactive
  first _ := T.first
  V _ i := probeLayout.fold (RO.read pre r3 (probeLayout.foldedPath i.1) probeLayout.zero) i.2
  second _ := T.second
  final _ := T.final
  certificate _ j _ := T.certificate j

/-- Fixed-before-adversary `book`: inspects ONLY `(pre, k)` (never the oracle answer),
    reconstructing the registered strategy via `RO.read pre` and `p4Strategy`.
    For the two multi-round sumchecks (`.masked`, `.finalRounds`), the book fixes
    the round polynomial from the already-committed transcript prefix `w`, ignoring
    unused padding coordinates in the single-round oracle answer `y`. -/
private def probeBook : Book Sp ProbePayload (Raw (v2 decodeOrderF)) :=
  fun pre k i =>
    match k with
    | .ask _ _ (.ask w T r1 r2 r3) _ _ =>
        let P := proverOf pre r1 r2 r3 T
        let s := register probeGeometry Record.excluded probeCodes P (p4Strategy P)
        match i with
        | .masked =>
            let orig : Rounds F := play Sp s .masked w
            ⟨fun j _ => orig.sent j (prefixAt j (w .masked)),
             fun j u _ => orig.truth j u (prefixAt j (w .masked))⟩
        | .finalRounds =>
            let orig : Sequence F G 6 1 2 := play Sp s .finalRounds w
            fun j _ => orig j (prefixAt j (w .finalRounds))
        | i => play Sp s i w
    | _ =>
        let P := proverOf pre 0 0 0 zeroMessages
        play Sp (register probeGeometry Record.excluded probeCodes P (p4Strategy P)) i
          (Classical.arbitrary _)

/-- Helper: on a clean log, if a prefix `pre` contains all openings that `r.pre` has
    (namely `r.pre` is a suffix of `pre`), then `RO.read pre r.digest = r.value`. -/
private theorem read_suffix_eq {l pre : Log ProbePayload (Raw (v2 decodeOrderF))}
    (ok : Clean (fun _ _ _ => False) l) (r : Root ProbePayload (Raw (v2 decodeOrderF)))
    {i : Test} (habs : r.absorbed l i) (hpre_sub : ∃ mid, l = mid ++ pre)
    (hsuf : ∃ gap, pre = gap ++ r.pre) (bs : List Bool) :
    RO.read pre r.digest bs probeLayout.zero = r.value bs probeLayout.zero := by
  have clean_sub : ∀ {a b : Log ProbePayload (Raw (v2 decodeOrderF))},
      Clean (fun _ _ _ => False) (a ++ b) → Clean (fun _ _ _ => False) b := by
    intro a b h
    induction a with
    | nil => exact h
    | cons _ _ ih => exact ih h.1
  have opens_mono : ∀ {a b : Log ProbePayload (Raw (v2 decodeOrderF))} {d : Digest}
      {ps : List Bool} {v : ProbePayload}, Opens b d ps v → Opens (a ++ b) d ps v := by
    intro a b d ps v hop
    induction ps generalizing d with
    | nil =>
      obtain ⟨x, hx⟩ := hop
      exact ⟨x, List.mem_append_right a hx⟩
    | cons bit ps ih =>
      obtain ⟨u, w, x, hp, ht⟩ := hop
      exact ⟨u, w, x, List.mem_append_right a hp, ih ht⟩
  obtain ⟨mid, rfl⟩ := hpre_sub
  obtain ⟨gap, rfl⟩ := hsuf
  have ok_pre : Clean (fun _ _ _ => False) (gap ++ r.pre) := clean_sub ok
  have ok_rpre : Clean (fun _ _ _ => False) r.pre := clean_sub ok_pre
  simp only [Root.value, RO.read]
  by_cases h1 : ∃ v, Opens (gap ++ r.pre) r.digest bs v
  · obtain ⟨v, hv⟩ := h1
    have hv_l : Opens (mid ++ (gap ++ r.pre)) r.digest bs v := opens_mono hv
    have hv_r : Opens r.pre r.digest bs v := frozen ok habs (by simp [refs]) hv_l
    rw [dif_pos ⟨v, hv⟩, dif_pos ⟨v, hv_r⟩]
    exact unique ok_rpre (frozen ok habs (by simp [refs]) (opens_mono (Classical.choose_spec ⟨v, hv⟩)))
      (Classical.choose_spec ⟨v, hv_r⟩)
  · have h2 : ¬ ∃ v, Opens r.pre r.digest bs v := fun ⟨v, hv⟩ => h1 ⟨v, opens_mono hv⟩
    rw [dif_neg h1, dif_neg h2]

/-- Valid Fiat–Shamir submissions for `p4Air` / `p4Relation` whose `.ask` calls
    occur in the log `l` after the three Merkle roots have been absorbed. -/
private def probeSubmit (l : Log ProbePayload (Raw (v2 decodeOrderF)))
    (u : Submission probeGeometry ProbePayload (Raw (v2 decodeOrderF))) : Prop :=
  u.A = p4Air ∧ u.air = p4Relation ∧ u.perm = Equiv.refl Row ∧
  (∀ i, i ≠ .masked → i ≠ .finalRounds →
    ∃ pre d r a, At l pre (.ask i 0 (.ask u.w u.messages u.roots.first.digest u.roots.second.digest u.roots.folded.digest) d r) a ∧
      probeSampler i a.2 = some (u.w i) ∧
      (∃ g1, pre = g1 ++ u.roots.first.pre) ∧
      (∃ g2, pre = g2 ++ u.roots.second.pre) ∧
      (∃ g3, pre = g3 ++ u.roots.folded.pre)) ∧
  (∀ j : Fin 10,
    ∃ pre d r a y, At l pre (.ask .masked j.val (.ask u.w u.messages u.roots.first.digest u.roots.second.digest u.roots.folded.digest) d r) a ∧
      probeSampler .masked a.2 = some y ∧ y j = (u.w .masked : Fin 10 → F) j ∧
      (∃ g1, pre = g1 ++ u.roots.first.pre) ∧
      (∃ g2, pre = g2 ++ u.roots.second.pre) ∧
      (∃ g3, pre = g3 ++ u.roots.folded.pre)) ∧
  (∀ j : Fin 6,
    ∃ pre d r a y, At l pre (.ask .finalRounds j.val (.ask u.w u.messages u.roots.first.digest u.roots.second.digest u.roots.folded.digest) d r) a ∧
      probeSampler .finalRounds a.2 = some y ∧ y j = (u.w .finalRounds : Fin 6 → F) j ∧
      (∃ g1, pre = g1 ++ u.roots.first.pre) ∧
      (∃ g2, pre = g2 ++ u.roots.second.pre) ∧
      (∃ g3, pre = g3 ++ u.roots.folded.pre))

private def completeProver (u : Submission probeGeometry ProbePayload (Raw (v2 decodeOrderF))) :
    Prover probeGeometry Record.excluded where
  base i := (probeLayout.c1 ((complete probeLayout u.roots).first i.1) i.2).1
  mask i := (probeLayout.c1 ((complete probeLayout u.roots).first i.1) i.2).2
  helpers _ i := probeLayout.c2 ((complete probeLayout u.roots).second i.1) i.2
  total _ := u.messages.total
  semantic _ j _ := u.messages.semantic j
  claims _ j := u.messages.answers (Fin.castLE (by decide) j)
  endpoints _ j := u.messages.answers ⟨j.val + 4, by omega⟩
  inactive _ := u.messages.inactive
  first _ := u.messages.first
  V _ i := probeLayout.fold ((complete probeLayout u.roots).folded i.1) i.2
  second _ := u.messages.second
  final _ := u.messages.final
  certificate _ j _ := u.messages.certificate j

private theorem proverOf_eq_complete {l pre : Log ProbePayload (Raw (v2 decodeOrderF))}
    {u : Submission probeGeometry ProbePayload (Raw (v2 decodeOrderF))}
    (ok : Clean (fun _ _ _ => False) l)
    (hp : Paths probeGeometry Record.excluded u.w probeLayout u.roots u.leaves l)
    (hpre : ∃ mid, l = mid ++ pre)
    (hg1 : ∃ g1, pre = g1 ++ u.roots.first.pre)
    (hg2 : ∃ g2, pre = g2 ++ u.roots.second.pre)
    (hg3 : ∃ g3, pre = g3 ++ u.roots.folded.pre) :
    proverOf pre u.roots.first.digest u.roots.second.digest u.roots.folded.digest u.messages =
    completeProver u := by
  have h1 : ∀ i, RO.read pre u.roots.first.digest (probeLayout.path i) probeLayout.zero =
      (complete probeLayout u.roots).first i :=
    fun i => read_suffix_eq ok u.roots.first hp.first hpre hg1 _
  have h2 : ∀ i, RO.read pre u.roots.second.digest (probeLayout.path i) probeLayout.zero =
      (complete probeLayout u.roots).second i :=
    fun i => read_suffix_eq ok u.roots.second hp.second hpre hg2 _
  have h3 : ∀ i, RO.read pre u.roots.folded.digest (probeLayout.foldedPath i) probeLayout.zero =
      (complete probeLayout u.roots).folded i :=
    fun i => read_suffix_eq ok u.roots.folded hp.folded hpre hg3 _
  unfold proverOf completeProver
  simp only [h1, h2, h3]

private theorem probeRestoration :
    Restoration probeGeometry probeLayout probeSubmit probeSampler probeBook probeCodes := by
  refine ⟨fun l u hs hp ok => ?_⟩
  obtain ⟨hA, hair, hperm, hblk, hsem, hfin⟩ := hs
  rw [hA, hair, hperm]
  have hrun : fill probeLayout u.messages (complete probeLayout u.roots) =
      IOP.run probeGeometry Record.excluded (completeProver u) u.w := by
    rcases u with ⟨A, air, perm, w, roots, leaves, msgs⟩
    cases msgs
    simp only [IOP.run, completeProver, fill]
    congr 1; funext j
    by_cases hj : j.val < 4
    · simp [hj]
    · simp only [dif_neg hj]; congr 1; apply Fin.ext; dsimp only; omega
  refine ⟨p4RowLayout, completeProver u, p4Strategy (completeProver u), bitsEquiv, emptyLinks,
    hrun, hrun ▸ p4Tables (completeProver u) u.w, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hm hf
    obtain ⟨pre, d, r, a, hat, hsmp, hg1, hg2, hg3⟩ := hblk i hm hf
    have hpre : ∃ mid, l = mid ++ pre := by
      obtain ⟨newer, hnew⟩ := hat
      exact ⟨newer ++ [(.ask i 0 (.ask u.w u.messages u.roots.first.digest u.roots.second.digest u.roots.folded.digest) d r, a)],
        by rw [hnew, List.append_assoc]; rfl⟩
    refine ⟨pre, _, d, r, a, hat, hsmp, ?_⟩
    have hpeq := proverOf_eq_complete ok hp hpre hg1 hg2 hg3
    cases i <;> first | exact (hm rfl).elim | exact (hf rfl).elim | (dsimp only [probeBook]; rw [hpeq])
  · intro j
    obtain ⟨pre, d, r, a, y, hat, hsmp, hyj, hg1, hg2, hg3⟩ := hsem j
    have hpre : ∃ mid, l = mid ++ pre := by
      obtain ⟨newer, hnew⟩ := hat
      exact ⟨newer ++ [(.ask .masked j.val (.ask u.w u.messages u.roots.first.digest u.roots.second.digest u.roots.folded.digest) d r, a)],
        by rw [hnew, List.append_assoc]; rfl⟩
    have hpeq := proverOf_eq_complete ok hp hpre hg1 hg2 hg3
    let orig : Rounds F := play Sp (register probeGeometry Record.excluded probeCodes
      (completeProver u) (p4Strategy (completeProver u))) .masked u.w
    refine ⟨⟨fun k _ => orig.sent k (prefixAt k (u.w .masked)),
             fun k c _ => orig.truth k c (prefixAt k (u.w .masked))⟩, y,
      ⟨pre, _, d, r, a, hat, hsmp, by dsimp only [probeBook]; rw [hpeq]⟩, hyj, rfl, fun _ => rfl⟩
  · intro j
    obtain ⟨pre, d, r, a, y, hat, hsmp, hyj, hg1, hg2, hg3⟩ := hfin j
    have hpre : ∃ mid, l = mid ++ pre := by
      obtain ⟨newer, hnew⟩ := hat
      exact ⟨newer ++ [(.ask .finalRounds j.val (.ask u.w u.messages u.roots.first.digest u.roots.second.digest u.roots.folded.digest) d r, a)],
        by rw [hnew, List.append_assoc]; rfl⟩
    have hpeq := proverOf_eq_complete ok hp hpre hg1 hg2 hg3
    let orig : Sequence F G 6 1 2 := play Sp (register probeGeometry Record.excluded probeCodes
      (completeProver u) (p4Strategy (completeProver u))) .finalRounds u.w
    refine ⟨fun k _ => orig k (prefixAt k (u.w .finalRounds)), y,
      ⟨pre, _, d, r, a, hat, hsmp, by dsimp only [probeBook]; rw [hpeq]⟩, hyj, rfl⟩

/-- Probe 2a (F5): Joint non-degenerate satisfiability of `V2.Sound.RO.scheduled`
    over `(M, F, G)` with `probeGeometry`, `probeCodes`, and the actual V2 grouped
    sampler `v2 decodeOrderF`. -/
theorem ro_scheduled_probe (bch : BCH25_Theorem_4_6 G)
    (policy : Policy ProbePayload (Raw (v2 decodeOrderF))) (Q : ℕ) :
    prob (event fun w =>
      win probeGeometry probeLayout anyScan probeSubmit (RO.run policy Q [] w)) ≤
      Q * (factor * readLimit) + J Q :=
  scheduled decodeOrderF probeGeometry probeLayout anyScan probeSubmit probeBook
    probePacking probeCodes probeRestoration bch policy Q

/-- Probe 2b (F5): On the unsatisfiable relation `p4Relation`, `win` is equivalent to
    authenticated verifier acceptance, so `ro_scheduled_probe` directly bounds raw
    authenticated acceptance probability for every adaptive `Q`-read policy. -/
theorem ro_scheduled_accept_bound (bch : BCH25_Theorem_4_6 G)
    (policy : Policy ProbePayload (Raw (v2 decodeOrderF))) (Q : ℕ) :
    prob (event fun w =>
      ∃ u, probeSubmit (RO.run policy Q [] w) u ∧
        Paths probeGeometry Record.excluded u.w probeLayout u.roots u.leaves
          (RO.run policy Q [] w) ∧
        Accept probeGeometry u.A Record.excluded (fill probeLayout u.messages u.leaves) u.w) ≤
      Q * (factor * readLimit) + J Q := by
  refine (prob_mono ?_).trans (ro_scheduled_probe bch policy Q)
  intro w hw
  rw [occurs] at hw ⊢
  obtain ⟨u, hs, hp, hacc⟩ := hw
  refine ⟨u, hs, hp, hacc, ?_⟩
  rintro ⟨a, _, hv⟩
  rw [hs.2.1] at hv
  exact p4Relation_no_witness ⟨a, hv⟩

/-- Helper for Probe 2c: a clean 22-entry repeated-subtree Merkle log opens every
    length-21 bitstring to `zeroPayload` while keeping all digests strictly bounded. -/
private def dOf (n : ℕ) : Digest := ⟨n % radix, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem dOf_val {n : ℕ} (h : n < 1000) : (dOf n).val = n := by
  have hr : 1000 < radix := by unfold radix; norm_num
  exact Nat.mod_eq_of_lt (lt_trans h hr)

private theorem dOf_ne {n m : ℕ} (hn : n < 1000) (hm : m < 1000) (hne : n ≠ m) :
    dOf n ≠ dOf m := by
  intro h
  have := congrArg Fin.val h
  rw [dOf_val hn, dOf_val hm] at this
  exact hne this

private theorem collect_stop {I : Type} {acc : Finset I} (hcard : acc.card = 21) :
    ∀ (n : ℕ) (f : Fin n → I), RO.collect n f acc = acc := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n _ => intro f; simp [RO.collect, hcard]

private theorem collect_prefix_eq {I : Type} (s : Finset I) (hcard : s.card = 21)
    (e : Fin 21 ≃ ↥s) (x : Fin 64 → I)
    (hx : ∀ j : Fin 21, x ⟨j.val, by omega⟩ = (e j).val) :
    ∀ (r : ℕ) (hr : r ≤ 21) (acc : Finset I),
      acc = (univ.filter fun k : Fin 21 => k.val < 21 - r).image (fun k => (e k).val) →
      RO.collect (r + 43) (fun j : Fin (r + 43) => x ⟨j.val + (21 - r), by omega⟩) acc = s := by
  intro r
  induction r with
  | zero =>
    intro _ acc hacc
    have hacc_eq : acc = s := by
      rw [hacc]
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨k, _, rfl⟩; exact (e k).property
      · intro ha
        refine ⟨e.symm ⟨a, ha⟩, (e.symm ⟨a, ha⟩).isLt, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
    rw [collect_stop (hacc_eq.symm ▸ hcard), hacc_eq]
  | succ r ih =>
    intro hr acc hacc
    have hcard_lt : acc.card < 21 := by
      rw [hacc]
      apply (card_image_le).trans_lt
      have hsub : (univ.filter fun k : Fin 21 => k.val < 21 - (r + 1)).image Fin.val ⊆
          Finset.range (21 - (r + 1)) := by
        intro n hn
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (mem_filter.mp hk).2
      have hc := card_le_card hsub
      rw [card_image_of_injective _ Fin.val_injective, card_range] at hc
      omega
    have hne : acc.card ≠ 21 := ne_of_lt hcard_lt
    have hstep : RO.collect (r + 1 + 43)
        (fun j : Fin (r + 1 + 43) => x ⟨j.val + (21 - (r + 1)), by omega⟩) acc =
        RO.collect (r + 43)
        (fun j : Fin (r + 43) => x ⟨j.val + (21 - r), by omega⟩)
        (insert (x ⟨21 - (r + 1), by omega⟩) acc) := by
      change RO.collect ((r + 43) + 1)
        (fun j : Fin ((r + 43) + 1) => x ⟨j.val + (21 - (r + 1)), by omega⟩) acc = _
      rw [RO.collect, if_neg hne]
      congr 1
      · funext j; simp only [Fin.tail]
        congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega)
      · exact congrArg (fun a => insert a acc) (congrArg x (Fin.ext (Nat.zero_add (21 - (r + 1)))))
    rw [hstep]
    apply ih (by omega)
    rw [hacc]
    ext a
    simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · refine ⟨⟨21 - (r + 1), by omega⟩, by dsimp; omega, ?_⟩
        exact (hx ⟨21 - (r + 1), by omega⟩).symm
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases heq : k.val = 21 - (r + 1)
      · left
        have hk_eq : k = ⟨21 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hk_eq, hx ⟨21 - (r + 1), by omega⟩]
      · right; exact ⟨k, by omega, rfl⟩

private theorem exists_valid_queries (s : Sample) :
    ∃ x : Fin 64 → Line₁, chooseSet x = some s := by
  have hscard : s.val.card = 21 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (order s), Fintype.card_fin]
  let e : Fin 21 ≃ ↥s.val := order s
  let x : Fin 64 → Line₁ := fun j =>
    if h : j.val < 21 then (e ⟨j.val, h⟩).val else (e 0).val
  have hx : ∀ j : Fin 21, x ⟨j.val, by omega⟩ = (e j).val := fun j => by
    simp [x, j.isLt]
  have h64 : RO.collect 64 x ∅ = s.val := by
    have h := collect_prefix_eq s.val hscard e x hx 21 le_rfl ∅
      (by ext a; simp)
    have hfun : (fun j : Fin (21 + 43) => x ⟨j.val + (21 - 21), by omega⟩) = x := by
      funext j; congr 1
    exact hfun ▸ h
  exact ⟨x, (scan_event x s).mpr h64⟩

/-- Every `v2 decodeOrderF i` stream succeeds on some raw input, so there is a raw
    answer `validRaw` whose grouped sampler produces a full `Coins` tuple `validCoins`. -/
private theorem exists_valid_raw :
    ∃ x0 : Raw (v2 decodeOrderF), ∀ i, ∃ y, probeSampler i x0 = some y := by
  have hstream (i : Test) :
      ∃ xi : Fin (v2 decodeOrderF i).count → (v2 decodeOrderF i).X,
        ∃ y, pack (v2 decodeOrderF i).draw (probePacking i) xi = some y := by
    suffices h1 : ∃ u : (v2 decodeOrderF i).X, ∃ v, (v2 decodeOrderF i).draw u = some v by
      obtain ⟨u, v, huv⟩ := h1
      refine ⟨fun _ => u, probePacking i (fun _ => v), ?_⟩
      unfold pack
      have hall : ∀ k : Fin (v2 decodeOrderF i).count,
          ∃ w, (v2 decodeOrderF i).draw u = some w := fun _ => ⟨v, huv⟩
      rw [dif_pos hall]
      congr 1; congr 1; funext k
      exact Option.some.inj ((Classical.choose_spec (hall k)).symm.trans huv)
    cases i <;> first | exact ⟨(0 : Digest), reduce decodeOrderF 0, rfl⟩ | skip
    · -- `.ood`
      obtain ⟨z, hz⟩ := (inferInstance : Nonempty (Outside Record.excluded))
      let k : Fin orderF := decodeOrderF.symm z
      have hk : k.val < radix := by
        have hle : orderF < radix := by
          have hf : (orderF : ℚ) = base ^ 5 := f_size
          have hb : base < (2 : ℚ) ^ 31 := sub_lt_self _ zero_lt_one
          have h5 : base ^ 5 < ((2 : ℚ) ^ 31) ^ 5 :=
            pow_lt_pow_left₀ hb ((by norm_num : (0 : ℚ) ≤ 200).trans base_lower) (by decide)
          have hq : (orderF : ℚ) < (radix : ℚ) := by
            rw [hf]; unfold radix; push_cast
            calc base ^ 5 < ((2 : ℚ) ^ 31) ^ 5 := h5
              _ = (2 : ℚ) ^ 155 := by rw [← pow_mul]
              _ < (2 : ℚ) ^ 256 := pow_lt_pow_right₀ (by norm_num) (by decide)
          exact_mod_cast hq
        exact lt_trans k.isLt hle
      let d : Digest := ⟨k.val, hk⟩
      have hred : reduce decodeOrderF d = z := by
        unfold reduce
        have hmod : d.val % orderF = k.val := Nat.mod_eq_of_lt k.isLt
        have : (⟨d.val % orderF, Nat.mod_lt _ (NeZero.pos _)⟩ : Fin orderF) = k := Fin.ext hmod
        rw [this]; exact decodeOrderF.apply_symm_apply z
      refine ⟨fun _ => d, ⟨z, hz⟩, ?_⟩
      dsimp only [v2, circleStream]
      have hout : ∀ (m : Finset F) (g : Digest → F) (k : ℕ) (x : Fin (k + 1) → Digest)
          (h : g (x 0) ∉ m), outsideDraw m g (k + 1) x = some ⟨g (x 0), h⟩ := fun _ _ _ _ h => by
        rw [outsideDraw, dif_neg h]
      rw [hout Record.excluded (reduce decodeOrderF) 15 (fun _ => d) (by rw [hred]; exact hz)]
      congr 1; exact Subtype.ext hred
    · -- `.queries`
      obtain ⟨x, hx⟩ := exists_valid_queries (Classical.arbitrary Sample)
      exact ⟨x, Classical.arbitrary Sample, hx⟩
  choose xf hy using hstream
  exact ⟨xf, hy⟩

private def merkleLog (x0 : Raw (v2 decodeOrderF)) :
    (k : ℕ) → Log ProbePayload (Raw (v2 decodeOrderF))
  | 0 => [(.leaf zeroPayload, dOf 0, x0)]
  | k + 1 => (.parent (dOf k) (dOf k), dOf (k + 1), x0) :: merkleLog x0 k

private theorem merkleLog_marked_lt (x0 : Raw (v2 decodeOrderF)) (k : ℕ) (hk : k < 500) :
    ∀ d ∈ marked (merkleLog x0 k), d.val ≤ k := by
  induction k with
  | zero =>
    intro d hd
    simp only [merkleLog, marked, refs, union_empty, mem_insert, notMem_empty, or_false] at hd
    rw [hd, dOf_val (by omega)]
  | succ k ih =>
    intro d hd
    simp only [merkleLog, marked, refs, mem_insert, mem_union, mem_singleton] at hd
    rcases hd with rfl | (rfl | rfl) | hd
    · rw [dOf_val (by omega)]
    · rw [dOf_val (by omega)]; omega
    · rw [dOf_val (by omega)]; omega
    · exact (ih (by omega) d hd).trans (Nat.le_succ _)

private theorem merkleLog_clean (x0 : Raw (v2 decodeOrderF)) (k : ℕ) (hk : k < 500) :
    Clean (fun _ _ _ => False) (merkleLog x0 k) := by
  induction k with
  | zero =>
    refine ⟨trivial, ?_, id⟩
    simp [RO.Safe, refs, marked]
  | succ k ih =>
    refine ⟨ih (by omega), ?_, id⟩
    intro hmem
    simp only [refs, mem_union, mem_insert, mem_singleton] at hmem
    rcases hmem with (he | he) | hm
    · exact dOf_ne (by omega) (by omega) (by omega) he
    · exact dOf_ne (by omega) (by omega) (by omega) he
    · have hle := merkleLog_marked_lt x0 k (by omega) (dOf (k + 1)) hm
      rw [dOf_val (by omega)] at hle
      omega

private theorem merkleLog_opens (x0 : Raw (v2 decodeOrderF)) (k : ℕ) (bs : List Bool)
    (hlen : bs.length = k) :
    Opens (merkleLog x0 k) (dOf k) bs zeroPayload := by
  have opens_mono : ∀ {a b : Log ProbePayload (Raw (v2 decodeOrderF))} {d : Digest}
      {ps : List Bool} {v : ProbePayload}, Opens b d ps v → Opens (a ++ b) d ps v := by
    intro a b d ps v hop
    induction ps generalizing d with
    | nil => obtain ⟨x, hx⟩ := hop; exact ⟨x, List.mem_append_right a hx⟩
    | cons bit ps ih =>
      obtain ⟨u, w, x, hp, ht⟩ := hop
      exact ⟨u, w, x, List.mem_append_right a hp, ih ht⟩
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => exact ⟨x0, by simp [merkleLog]⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hsub : Opens (merkleLog x0 k) (dOf k) bs zeroPayload := ih bs (by simpa using hlen)
      refine ⟨dOf k, dOf k, x0, by simp [merkleLog], ?_⟩
      have hite : (if b then dOf k else dOf k) = dOf k := by cases b <;> rfl
      rw [hite]
      exact opens_mono (a := [(.parent (dOf k) (dOf k), dOf (k + 1), x0)]) hsub

/-- Append a list of `.ask` entries with strictly increasing fresh digests starting at `baseN`. -/
private def addAsks (x0 : Raw (v2 decodeOrderF)) (pay : ProbePayload) (rootD : Digest) :
    List (Test × ℕ) → ℕ → Log ProbePayload (Raw (v2 decodeOrderF)) →
      Log ProbePayload (Raw (v2 decodeOrderF))
  | [], _, acc => acc
  | (i, slot) :: rest, n, acc =>
      addAsks x0 pay rootD rest (n + 1)
        ((.ask i slot pay rootD rootD, dOf n, x0) :: acc)

private theorem addAsks_clean (x0 : Raw (v2 decodeOrderF)) (pay : ProbePayload)
    (tasks : List (Test × ℕ)) (n : ℕ) (acc : Log ProbePayload (Raw (v2 decodeOrderF)))
    (hclean : Clean (fun _ _ _ => False) acc)
    (hbound : ∀ d ∈ marked acc, d.val < n)
    (hroot : (dOf 21).val < n)
    (hsmall : n + tasks.length < 1000) :
    Clean (fun _ _ _ => False) (addAsks x0 pay (dOf 21) tasks n acc) := by
  induction tasks generalizing n acc with
  | nil => exact hclean
  | cons hd tl ih =>
    rcases hd with ⟨i, slot⟩
    have hsmall' : n + 1 + tl.length < 1000 := by rw [List.length_cons] at hsmall; omega
    apply ih (n + 1) _ ?_ ?_ (by omega) hsmall'
    · refine ⟨hclean, ?_, id⟩
      intro hm
      simp only [refs, mem_union, mem_insert, mem_singleton] at hm
      rcases hm with (he | he) | hma
      · have := congrArg Fin.val he; rw [dOf_val (by omega)] at this; omega
      · have := congrArg Fin.val he; rw [dOf_val (by omega)] at this; omega
      · have hlt := hbound (dOf n) hma
        rw [dOf_val (by omega)] at hlt; omega
    · intro d hd
      simp only [marked, refs, mem_insert, mem_union, mem_singleton] at hd
      rcases hd with rfl | (rfl | rfl) | hma
      · rw [dOf_val (by omega)]; omega
      · omega
      · omega
      · exact Nat.lt_succ_of_lt (hbound d hma)

private theorem addAsks_suffix (x0 : Raw (v2 decodeOrderF)) (pay : ProbePayload)
    (xs : List (Test × ℕ)) (m : ℕ) (base : Log ProbePayload (Raw (v2 decodeOrderF))) :
    ∃ newer, addAsks x0 pay (dOf 21) xs m base = newer ++ base := by
  induction xs generalizing m base with
  | nil => exact ⟨[], rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, slot⟩
    obtain ⟨nw, hnw⟩ := ih (m + 1) ((.ask i slot pay (dOf 21) (dOf 21), dOf m, x0) :: base)
    refine ⟨nw ++ [(.ask i slot pay (dOf 21) (dOf 21), dOf m, x0)], ?_⟩
    change addAsks x0 pay (dOf 21) tl (m + 1) ((.ask i slot pay (dOf 21) (dOf 21), dOf m, x0) :: base) = _
    rw [hnw, List.append_assoc]; rfl

private theorem addAsks_at (x0 : Raw (v2 decodeOrderF)) (pay : ProbePayload)
    (tasks : List (Test × ℕ)) (n : ℕ) (acc : Log ProbePayload (Raw (v2 decodeOrderF)))
    {pair : Test × ℕ} (hmem : pair ∈ tasks) :
    ∃ pre a, At (addAsks x0 pay (dOf 21) tasks n acc) pre
      (.ask pair.1 pair.2 pay (dOf 21) (dOf 21)) a ∧
      a.2 = x0 ∧ (∃ gap, pre = gap ++ acc) := by
  induction tasks generalizing n acc with
  | nil => contradiction
  | cons hd tl ih =>
    rcases hd with ⟨i, slot⟩
    rcases List.mem_cons.mp hmem with rfl | htl
    · obtain ⟨newer, hnewer⟩ :=
        addAsks_suffix x0 pay tl (n + 1) ((.ask i slot pay (dOf 21) (dOf 21), dOf n, x0) :: acc)
      exact ⟨acc, (dOf n, x0), ⟨newer, hnewer⟩, rfl, ⟨[], rfl⟩⟩
    · obtain ⟨pre, a, hat, ha2, gap, hgap⟩ :=
        ih (n + 1) ((.ask i slot pay (dOf 21) (dOf 21), dOf n, x0) :: acc) htl
      exact ⟨pre, a, hat, ha2, gap ++ [(.ask i slot pay (dOf 21) (dOf 21), dOf n, x0)], by
        simpa [List.append_assoc] using hgap⟩

/-- Probe 2c (F5 non-vacuity): Explicitly constructs a hash-clean log `l` and
    submission `u` satisfying `probeSubmit l u` and `Paths ... l`, proving that the
    restoration hypotheses in `ro_scheduled_probe` are jointly satisfiable and non-vacuous. -/
theorem ro_submit_nonvacuous :
    ∃ (l : Log ProbePayload (Raw (v2 decodeOrderF)))
      (u : Submission probeGeometry ProbePayload (Raw (v2 decodeOrderF))),
      Clean (fun _ _ _ => False) l ∧ probeSubmit l u ∧
      Paths probeGeometry Record.excluded u.w probeLayout u.roots u.leaves l := by
  obtain ⟨x0, hx0⟩ := exists_valid_raw
  choose w0 hw0 using hx0
  let pay : ProbePayload := .ask w0 zeroMessages (dOf 21) (dOf 21) (dOf 21)
  let baseLog := merkleLog x0 21
  let log1 := (.ask .copy 0 pay (dOf 21) (dOf 21), dOf 22, x0) :: baseLog
  let log2 := (.ask .theta 0 pay (dOf 21) (dOf 21), dOf 23, x0) :: log1
  let log3 := (.ask .fold₁ 0 pay (dOf 21) (dOf 21), dOf 24, x0) :: log2
  let tasks : List (Test × ℕ) :=
    [(.copy, 0), (.theta, 0), (.equality, 0), (.mu, 0), (.eta, 0),
     (.ood, 0), (.affineBatch, 0), (.kappa, 0), (.fold₀, 0), (.fold₁, 0),
     (.queries, 0), (.residual, 0), (.finalBatch, 0)] ++
    (List.finRange 10).map (fun j : Fin 10 => (.masked, j.val)) ++
    (List.finRange 6).map (fun j : Fin 6 => (.finalRounds, j.val))
  let l' := addAsks x0 pay (dOf 21) tasks 25 log3
  have hclean3 : Clean (fun _ _ _ => False) log3 ∧ ∀ d ∈ marked log3, d.val < 25 := by
    have hb0 : ∀ d ∈ marked baseLog, d.val < 22 := fun d hd =>
      Nat.lt_succ_of_le (merkleLog_marked_lt x0 21 (by decide) d hd)
    have hlog3_eq : log3 = addAsks x0 pay (dOf 21) [(.copy, 0), (.theta, 0), (.fold₁, 0)] 22 baseLog := rfl
    refine ⟨?_, ?_⟩
    · rw [hlog3_eq]
      exact addAsks_clean x0 pay _ 22 baseLog (merkleLog_clean x0 21 (by decide)) hb0
        (by rw [dOf_val (by decide)]; decide) (by decide)
    · intro d hd
      simp only [log3, log2, log1, marked, refs, mem_insert, mem_union, mem_singleton] at hd
      rcases hd with rfl | (rfl | rfl) | rfl | (rfl | rfl) | rfl | (rfl | rfl) | hm
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · rw [dOf_val (by decide)]; decide
      · exact (hb0 d hm).trans (by decide)
  have hclean' : Clean (fun _ _ _ => False) l' :=
    addAsks_clean x0 pay tasks 25 log3 hclean3.1 hclean3.2
      (by rw [dOf_val (by decide)]; decide) (by simp [tasks])
  obtain ⟨nw, hnw⟩ := addAsks_suffix x0 pay tasks 25 log3
  have hnw' : l' = nw ++ log3 := hnw
  let rFirst : Root ProbePayload (Raw (v2 decodeOrderF)) := ⟨baseLog, dOf 21, dOf 21, pay, (dOf 22, x0)⟩
  let rSecond : Root ProbePayload (Raw (v2 decodeOrderF)) := ⟨log1, dOf 21, dOf 21, pay, (dOf 23, x0)⟩
  let rFolded : Root ProbePayload (Raw (v2 decodeOrderF)) := ⟨log2, dOf 21, dOf 21, pay, (dOf 24, x0)⟩
  let roots : Roots ProbePayload (Raw (v2 decodeOrderF)) := ⟨rFirst, rSecond, rFolded⟩
  let leaves : Leaves ProbePayload := ⟨fun _ => zeroPayload, fun _ => zeroPayload, fun _ => zeroPayload⟩
  let u : Submission probeGeometry ProbePayload (Raw (v2 decodeOrderF)) :=
    ⟨p4Air, p4Relation, Equiv.refl Row, w0, roots, leaves, zeroMessages⟩
  have opens_mono : ∀ {a b : Log ProbePayload (Raw (v2 decodeOrderF))} {d : Digest}
      {ps : List Bool} {v : ProbePayload}, Opens b d ps v → Opens (a ++ b) d ps v := by
    intro a b d ps v hop
    induction ps generalizing d with
    | nil => obtain ⟨x, hx⟩ := hop; exact ⟨x, List.mem_append_right a hx⟩
    | cons bit ps ih =>
      obtain ⟨a1, a2, x, hp, ht⟩ := hop
      exact ⟨a1, a2, x, List.mem_append_right a hp, ih ht⟩
  have hlog3_suf1 : ∃ g, log3 = g ++ baseLog :=
    ⟨[(.ask .fold₁ 0 pay (dOf 21) (dOf 21), dOf 24, x0),
      (.ask .theta 0 pay (dOf 21) (dOf 21), dOf 23, x0),
      (.ask .copy 0 pay (dOf 21) (dOf 21), dOf 22, x0)], rfl⟩
  have hlog3_suf2 : ∃ g, log3 = g ++ log1 :=
    ⟨[(.ask .fold₁ 0 pay (dOf 21) (dOf 21), dOf 24, x0),
      (.ask .theta 0 pay (dOf 21) (dOf 21), dOf 23, x0)], rfl⟩
  have hlog3_suf3 : ∃ g, log3 = g ++ log2 :=
    ⟨[(.ask .fold₁ 0 pay (dOf 21) (dOf 21), dOf 24, x0)], rfl⟩
  refine ⟨l', u, hclean', ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro i hm hf
    have hmem : (i, 0) ∈ tasks := by
      cases i <;> first | exact (hm rfl).elim | exact (hf rfl).elim | simp [tasks]
    obtain ⟨pre, a, hat, ha2, gap, rfl⟩ := addAsks_at x0 pay tasks 25 log3 hmem
    obtain ⟨g1, hg1⟩ := hlog3_suf1
    obtain ⟨g2, hg2⟩ := hlog3_suf2
    obtain ⟨g3, hg3⟩ := hlog3_suf3
    exact ⟨gap ++ log3, dOf 21, dOf 21, a, hat, ha2.symm ▸ hw0 i,
      ⟨gap ++ g1, by rw [hg1, List.append_assoc]⟩,
      ⟨gap ++ g2, by rw [hg2, List.append_assoc]⟩,
      ⟨gap ++ g3, by rw [hg3, List.append_assoc]⟩⟩
  · intro j
    have hmem : (Test.masked, j.val) ∈ tasks :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    obtain ⟨pre, a, hat, ha2, gap, rfl⟩ := addAsks_at x0 pay tasks 25 log3 hmem
    obtain ⟨g1, hg1⟩ := hlog3_suf1
    obtain ⟨g2, hg2⟩ := hlog3_suf2
    obtain ⟨g3, hg3⟩ := hlog3_suf3
    exact ⟨gap ++ log3, dOf 21, dOf 21, a, w0 .masked, hat, ha2.symm ▸ hw0 .masked, rfl,
      ⟨gap ++ g1, by rw [hg1, List.append_assoc]⟩,
      ⟨gap ++ g2, by rw [hg2, List.append_assoc]⟩,
      ⟨gap ++ g3, by rw [hg3, List.append_assoc]⟩⟩
  · intro j
    have hmem : (Test.finalRounds, j.val) ∈ tasks :=
      List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    obtain ⟨pre, a, hat, ha2, gap, rfl⟩ := addAsks_at x0 pay tasks 25 log3 hmem
    obtain ⟨g1, hg1⟩ := hlog3_suf1
    obtain ⟨g2, hg2⟩ := hlog3_suf2
    obtain ⟨g3, hg3⟩ := hlog3_suf3
    exact ⟨gap ++ log3, dOf 21, dOf 21, a, w0 .finalRounds, hat, ha2.symm ▸ hw0 .finalRounds, rfl,
      ⟨gap ++ g1, by rw [hg1, List.append_assoc]⟩,
      ⟨gap ++ g2, by rw [hg2, List.append_assoc]⟩,
      ⟨gap ++ g3, by rw [hg3, List.append_assoc]⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨nw ++ [(.ask .fold₁ 0 pay (dOf 21) (dOf 21), dOf 24, x0),
                    (.ask .theta 0 pay (dOf 21) (dOf 21), dOf 23, x0)],
        by rw [hnw']; simp only [u, roots, rFirst, log3, log2, log1, List.append_assoc, List.cons_append, List.nil_append]⟩
    · exact ⟨nw ++ [(.ask .fold₁ 0 pay (dOf 21) (dOf 21), dOf 24, x0)],
        by rw [hnw']; simp only [u, roots, rSecond, log3, log2, List.append_assoc, List.cons_append, List.nil_append]⟩
    · exact ⟨nw, hnw'⟩
    · intro j
      obtain ⟨g1, hg1⟩ := hlog3_suf1
      have hpref : l' = (nw ++ g1) ++ baseLog := by rw [hnw', hg1, List.append_assoc]
      refine ⟨?_, ?_, ?_⟩
      · show Opens l' (dOf 21) _ zeroPayload; rw [hpref]; exact opens_mono (merkleLog_opens x0 21 _ (probeLayout.height _))
      · show Opens l' (dOf 21) _ zeroPayload; rw [hpref]; exact opens_mono (merkleLog_opens x0 21 _ (probeLayout.height _))
      · show Opens l' (dOf 21) _ zeroPayload; rw [hpref]; exact opens_mono (merkleLog_opens x0 21 _ (probeLayout.foldedHeight _))

end ROProbe

/-! ### Part 3: F8 & F9 — Non-degenerate full-rank `Minors` + adaptive `Hybrid.Session` (`from_minors` / `joint`) -/

section ZKProbe

open PMF LinearMap Module V2.ZK V2.ZK.Honest V2.ZK.Hybrid

/-- Projection onto the first `k` coordinates of `V K n` (when `k ≤ n`). -/
private def truncMap (K : Type) [Field K] (n m k : ℕ) (hkn : k ≤ n) (_hkm : k ≤ m) :
    V K n →ₗ[K] V K m where
  toFun v i := if h : i.val < k then v ⟨i.val, lt_of_lt_of_le h hkn⟩ else 0
  map_add' x y := by ext i; by_cases h : i.val < k <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i.val < k <;> simp [h]

private theorem finrank_range_truncMap (K : Type) [Field K] (n m k : ℕ)
    (hkn : k ≤ n) (hkm : k ≤ m) :
    finrank K (LinearMap.range (truncMap K n m k hkn hkm)) = k := by
  let f : V K k →ₗ[K] V K m :=
    { toFun := fun v i => if h : i.val < k then v ⟨i.val, h⟩ else 0
      map_add' := fun x y => by ext i; by_cases h : i.val < k <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i.val < k <;> simp [h] }
  have hrange : LinearMap.range (truncMap K n m k hkn hkm) = LinearMap.range f := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩, ?_⟩
      ext i; by_cases h : i.val < k <;> simp [truncMap, f, h]
    · rintro y ⟨x, rfl⟩
      refine ⟨fun j => if h : j.val < k then x ⟨j.val, h⟩ else 0, ?_⟩
      ext i; by_cases h : i.val < k <;> simp [truncMap, f, h]
  have hinj : Function.Injective f := by
    intro x y hxy
    ext j
    have hj := congrFun hxy ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩
    simpa [f, j.isLt] using hj
  rw [hrange, finrank_range_of_inj hinj]
  simp [V]

private theorem finrank_F_G : finrank F G = 2 := by
  have hne : quadratic F ≠ 0 := field_tower.1.ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim,
    quadratic, natDegree_sub_C, natDegree_X_pow]

private def gToF2 : G ≃ₗ[F] (Fin 2 → F) :=
  (AdjoinRoot.powerBasis field_tower.1.ne_zero).basis.equivFun.trans
    (LinearEquiv.funCongrLeft F F (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fin, AdjoinRoot.powerBasis_dim, quadratic, natDegree_sub_C, natDegree_X_pow])))

private def rowEquiv : IOP.Row ≃ Fin 1024 :=
  Fintype.equivFinOfCardEq (by simp [IOP.Row, IOP.Mid, IOP.Tail, IOP.Lane])

/-- Witness-separating full base map: reads the first 119 rows of each of the 27 columns. -/
private def zkFull : Witness M →ₗ[M] Base M where
  toFun w col j := w col (rowEquiv.symm ⟨j.val, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Free map placing the first `27 * 119 = 3213` coordinates of `V M 8250` into the
    first 119 rows of all 27 columns. -/
private def zkFree : V M 8250 →ₗ[M] Witness M where
  toFun x col r :=
    if h : (rowEquiv r).val < 119 then
      x ⟨col.val * 119 + (rowEquiv r).val, by omega⟩
    else 0
  map_add' x y := by ext col r; by_cases h : (rowEquiv r).val < 119 <;> simp [h]
  map_smul' c x := by ext col r; by_cases h : (rowEquiv r).val < 119 <;> simp [h]

/-- Full-rank `Blocks F` attaining exact V2 ranks `(509, 510, 510)` with 270
    opening-preserving directions in `balanced 0` (indices `1..270` of `selected`). -/
private def zkBlocks : Blocks F where
  spare := truncMap F 2378 600 509 (by decide) (by decide)
  selected :=
    { toFun := fun v i => if i.val = 509 then v 0 else 0
      map_add' := fun x y => by ext i; by_cases h : i.val = 509 <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i.val = 509 <;> simp [h] }
  active := 0

private def zkAir : Relation M F where
  lanes w _ _ := algebraMap M F (w 1 (rowEquiv.symm ⟨0, by decide⟩))
  copies _ _ := 0

private def zkWitness (u : M) : ValidTrace zkAir :=
  ⟨fun col _ => if col = 0 then u else 0, by simp [Valid, zkAir]⟩

theorem zk_witnesses_separated :
    zkFull (zkWitness 0).val ≠ zkFull (zkWitness 1).val ∧
    ¬ Valid zkAir (fun _ _ => 1) := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    exact zero_ne_one (show (0 : M) = 1 from h0)
  · intro h
    simpa [zkAir] using h.1 default 0

private def zkTriple : Fin 3 ↪ Outside Record.excluded := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  unfold Outside
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
    Record.excluded_size, ← Nat.card_eq_fintype_card, card_f]
  have h : 3 ≤ p := by unfold p; omega
  have h' := pow_le_pow_right₀ prime_p.one_lt.le (by decide : 2 ≤ 5)
  apply Nat.le_sub_of_add_le; nlinarith

private abbrev ZKAttempt := Bool × F

private def zkDraw (a : ZKAttempt) : Honest.Tape M F Record.excluded where
  circle := if a.1 then some zkTriple else none
  scan := some (Classical.arbitrary _)
  full := zkFull
  free := zkFree
  joint := zkBlocks
  balance := 0

/-- Construct a concrete full-rank `Minors (zkDraw (true, 0)) G` exercising ALL V2
    dimensions (`119`, `209`, `319/320`, `91`, `509/510/510`). -/
private def zkMinors : Minors (zkDraw (true, 0)) G :=
  let Hmap := truncMap G 817 254 209 (by decide) (by decide)
  let allowedSub : Submodule G (V G 254) := LinearMap.range Hmap
  let Dmap := truncMap F 744 416 319 (by decide) (by decide)
  let allDmap := truncMap F 1024 416 320 (by decide) (by decide)
  let Tmap : V F 416 →ₗ[F] F := LinearMap.proj (⟨319, by decide⟩ : Fin 416)
  let Wmap : V F 416 →ₗ[F] V F 91 := truncMap F 416 91 91 (by decide) (by decide)
  let embedMap : (allowedSub × V F 91) →ₗ[F] V F 600 :=
    { toFun := fun p i =>
        if h : i.val < 418 then
          gToF2 (p.1.val ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
        else if h2 : i.val < 509 then
          p.2 ⟨i.val - 418, by omega⟩
        else 0
      map_add' := fun x y => by
        ext i; by_cases h : i.val < 418
        · simp [h, map_add]
        · by_cases h2 : i.val < 509 <;> simp [h, h2]
      map_smul' := fun c x => by
        ext i; by_cases h : i.val < 418
        · simp only [h, ↓reduceDIte, Prod.smul_fst, Submodule.coe_smul_of_tower,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact congrFun (map_smul gToF2 c (x.1.val ⟨i.val / 2, by omega⟩))
            ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
        · by_cases h2 : i.val < 509 <;> simp [h, h2] }
  let totalMap : V F 600 →ₗ[F] F := LinearMap.proj (⟨509, by decide⟩ : Fin 600)
  { degree := finrank_F_G
    circle := by simp [zkDraw]
    scan := by simp [zkDraw]
    A := fun _ => truncMap M 221 119 119 (by decide) (by decide)
    traceRank := fun _ => finrank_range_truncMap M 221 119 119 (by decide) (by decide)
    common := fun x => by
      refine ⟨fun idx =>
        if h : idx.val < 27 * 119 then
          x ⟨idx.val / 119, by omega⟩ ⟨idx.val % 119, by omega⟩
        else 0, ?_⟩
      ext col j
      simp only [Tape.pub, zkDraw, LinearMap.comp_apply, zkFull, zkFree,
        LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply, j.isLt, ↓reduceDIte, truncMap]
      have hlt : col.val * 119 + j.val < 27 * 119 := by omega
      rw [dif_pos hlt]
      have hdiv : (col.val * 119 + j.val) / 119 = col.val := by omega
      have hmod : (col.val * 119 + j.val) % 119 = j.val := by omega
      have hc : (⟨(col.val * 119 + j.val) / 119, by omega⟩ : Fin 27) = col := Fin.ext hdiv
      have hj : (⟨(col.val * 119 + j.val) % 119, by omega⟩ : Fin 221) = ⟨j.val, by omega⟩ :=
        Fin.ext hmod
      rw [hc, hj]
    H := Hmap
    allowed := allowedSub
    equations := le_rfl
    helperRank := finrank_range_truncMap G 817 254 209 (by decide) (by decide)
    constraints := (finrank_range_truncMap G 817 254 209 (by decide) (by decide)).le
    D := Dmap
    allD := allDmap
    T := Tmap
    sub := by
      rintro y ⟨x, rfl⟩
      refine ⟨fun i => if h : i.val < 319 then x ⟨i.val, by omega⟩ else 0, ?_⟩
      ext i; by_cases h : i.val < 319
      · have h2 : i.val < 320 := by omega
        simp [Dmap, allDmap, truncMap, h, h2]
      · by_cases h2 : i.val < 320 <;> simp [Dmap, allDmap, truncMap, h, h2]
    zero := by
      rintro y ⟨x, rfl⟩
      change Dmap x ⟨319, by decide⟩ = 0
      simp [Dmap, truncMap]
    unit := ⟨allDmap (fun _ => 1), ⟨fun _ => 1, rfl⟩, by
      change allDmap (fun _ => 1) ⟨319, by decide⟩ ≠ 0
      simp [allDmap, truncMap]⟩
    spareRank := finrank_range_truncMap F 744 416 319 (by decide) (by decide)
    fullBound := (finrank_range_truncMap F 1024 416 320 (by decide) (by decide)).le
    W := Wmap
    project := fun y => by
      let v : V F 416 := fun i => if h : i.val < 91 then y ⟨i.val, h⟩ else 0
      refine ⟨v, ⟨?_, ?_⟩, ?_⟩
      · refine ⟨fun i => if h : i.val < 91 then y ⟨i.val, h⟩ else 0, ?_⟩
        ext i; by_cases h : i.val < 91
        · have h2 : i.val < 320 := by omega
          simp [v, allDmap, truncMap, h, h2]
        · by_cases h2 : i.val < 320 <;> simp [v, allDmap, truncMap, h, h2]
      · change v ⟨319, by decide⟩ = 0; simp [v]
      · ext i; simp [v, Wmap, truncMap, i.isLt]
    embed := embedMap
    inj := by
      intro x y hxy
      apply Prod.ext
      · apply Subtype.ext; ext j
        by_cases hj : j.val < 209
        · apply gToF2.injective; ext b
          have hi : 2 * j.val + b.val < 418 := by omega
          have he := congrFun hxy ⟨2 * j.val + b.val, by omega⟩
          simp only [embedMap, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte] at he
          have hd : (2 * j.val + b.val) / 2 = j.val := by omega
          have hm : (2 * j.val + b.val) % 2 = b.val := by omega
          have hj_eq : (⟨(2 * j.val + b.val) / 2, by omega⟩ : Fin 254) = j := Fin.ext hd
          have hb_eq : (⟨(2 * j.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b := Fin.ext hm
          rw [hj_eq, hb_eq] at he
          exact he
        · obtain ⟨ax, hax⟩ := x.1.property
          obtain ⟨ay, hay⟩ := y.1.property
          rw [← hax, ← hay]; simp [Hmap, truncMap, hj]
      · ext j
        have hi1 : ¬ (418 + j.val < 418) := by omega
        have hi2 : 418 + j.val < 509 := by omega
        have he := congrFun hxy ⟨418 + j.val, by omega⟩
        simp only [embedMap, LinearMap.coe_mk, AddHom.coe_mk, hi1, ↓reduceDIte, hi2] at he
        have hj_eq : (⟨418 + j.val - 418, by omega⟩ : Fin 91) = j := Fin.ext (by dsimp only; omega)
        rw [hj_eq] at he
        exact he
    lift := fun _ d z _ => by
      refine ⟨fun j => if h : j.val < 509 then embedMap (z, Wmap (Dmap d)) ⟨j.val, by omega⟩ else 0, ?_⟩
      ext i
      by_cases h : i.val < 509
      · simp [zkDraw, zkBlocks, truncMap, h]
      · have h1 : ¬ i.val < 418 := by omega
        simp [zkDraw, zkBlocks, truncMap, embedMap, h, h1]
    total := totalMap
    vanishes := by
      rintro y ⟨x, rfl⟩
      change zkBlocks.spare x ⟨509, by decide⟩ = 0
      simp [zkBlocks, truncMap]
    selected := ⟨zkBlocks.random (0, fun _ => 1), ⟨(0, fun _ => 1), rfl⟩, by
      change (zkBlocks.spare 0 + zkBlocks.selected (fun _ => 1)) ⟨509, by decide⟩ ≠ 0
      simp [zkBlocks, truncMap]⟩
    upper := by
      have hle : LinearMap.range (zkDraw (true, 0)).joint.whole ≤
          LinearMap.range (truncMap F 600 600 510 (by decide) (by decide)) := by
        rintro y ⟨⟨⟨s, sel⟩, act⟩, rfl⟩
        refine ⟨zkBlocks.spare s + zkBlocks.selected sel, ?_⟩
        ext i
        change (if h : i.val < 510 then (zkBlocks.spare s + zkBlocks.selected sel) ⟨i.val, _⟩ else 0) =
          (zkBlocks.spare s + zkBlocks.selected sel + 0) i
        rw [add_zero]
        by_cases h509 : i.val < 509
        · simp [show i.val < 510 by omega, zkBlocks, truncMap, h509]
        · by_cases heq : i.val = 509
          · simp [heq, zkBlocks, truncMap]
          · have h510 : ¬ i.val < 510 := by omega
            simp [h510, h509, heq, zkBlocks, truncMap]
      exact (Submodule.finrank_mono hle).trans
        (finrank_range_truncMap F 600 600 510 (by decide) (by decide)).le }

private def zkPub0 := (zkDraw (true, 0)).pub

private def zkDirections : V F 270 →ₗ[F] zkPub0.O.balanced zkPub0.B where
  toFun u := ⟨(0, fun j => if h : 1 ≤ j.val ∧ j.val ≤ 270 then u ⟨j.val - 1, by omega⟩ else 0),
    by simp [Blocks.balanced, zkPub0, Tape.pub, zkDraw]⟩
  map_add' x y := by
    apply Subtype.ext; apply Prod.ext
    · simp
    · ext j
      change (if h : 1 ≤ j.val ∧ j.val ≤ 270 then (x + y) ⟨j.val - 1, by omega⟩ else 0) =
        (if h : 1 ≤ j.val ∧ j.val ≤ 270 then x ⟨j.val - 1, by omega⟩ else 0) +
        (if h : 1 ≤ j.val ∧ j.val ≤ 270 then y ⟨j.val - 1, by omega⟩ else 0)
      by_cases h : 1 ≤ j.val ∧ j.val ≤ 270 <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext; apply Prod.ext
    · simp
    · ext j
      change (if h : 1 ≤ j.val ∧ j.val ≤ 270 then (c • x) ⟨j.val - 1, by omega⟩ else 0) =
        c * (if h : 1 ≤ j.val ∧ j.val ≤ 270 then x ⟨j.val - 1, by omega⟩ else 0)
      by_cases h : 1 ≤ j.val ∧ j.val ≤ 270 <;> simp [h]

private def zkLinear : zkPub0.O.balanced zkPub0.B →ₗ[F] V F 270 where
  toFun y := fun i => y.val.2 ⟨i.val + 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def zkCompute : Computation zkDraw zkAir where
  batch _ _ _ := 0
  linear _ _ _ := zkLinear
  constant _ _ _ := 0

private theorem zkDirections_spec (v : ValidTrace zkAir) (x : V M 8250) (a : ZKAttempt) :
    Directions zkDraw zkAir zkCompute v a x a.2 0 := by
  refine ⟨Submodule.zero_mem _, map_zero _, zkDirections, ?_, ?_⟩
  · intro u
    ext i
    change (zkBlocks.spare 0 + zkBlocks.selected (zkDirections u).val.2) i = 0
    simp [zkBlocks, truncMap, zkDirections]
  · rw [smul_zero, zero_add]
    apply LinearMap.ext; intro u; ext i
    change (if h : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 270 then u ⟨i.val + 1 - 1, by omega⟩ else 0) = u i
    have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 270 := ⟨by omega, by omega⟩
    simp [hi]

/-- Finite algebraic view type `V₀` (carrying retry reasons and a concrete summary
    of the base/extension view so `[Fintype V₀]` holds). -/
private abbrev ZKV0 := Bool × Option (Base M × V F 600 × V F 270)

private def zkEncode : List Reason → ZKAttempt → Decode M F ZKV0 :=
  fun rs _ x y => PMF.pure (rs.isEmpty, some (x, y))

private def zkError : List Reason → Bool → PMF ZKV0 :=
  fun rs _ => PMF.pure (rs.isEmpty, none)

private def zkP : PMF ZKAttempt := uniformOfFintype ZKAttempt

private def zkActual (v : ValidTrace zkAir) : PMF ZKV0 :=
  retry zkP (Honest.guard zkDraw)
    (actual (publicData zkDraw) (Honest.data zkDraw zkAir zkCompute v) zkEncode zkError) 8 []

/-- Non-constant `finish`: inspects all `8 * 3072` sampled `Option F` values, returning
    the error view `(false, none)` if any entry is `none` (double rejection) and running
    `zkActual v` when all entries are `some _`. -/
private def zkFinish (v : ValidTrace zkAir) (ls : List (Option F)) : PMF ZKV0 :=
  if ls.all Option.isSome then zkActual v else PMF.pure (false, none)

private theorem rows_uniform_all_some (v : ValidTrace zkAir) (n : ℕ) (xs : List (Option F))
    (hxs : xs.all Option.isSome = true) :
    rows ((uniformOfFintype F).map some) (zkFinish v) n xs = zkActual v := by
  induction n generalizing xs with
  | zero => simp [rows, zkFinish, hxs]
  | succ n ih =>
    rw [rows, PMF.bind_map]
    have hstep : ∀ x : F, rows ((uniformOfFintype F).map some) (zkFinish v) n (some x :: xs) =
        zkActual v := fun x => ih (some x :: xs) (by simp [hxs])
    exact (congrArg (PMF.bind (uniformOfFintype F)) (funext hstep)).trans (bind_const _ _)

/-- Non-degenerate adaptive `Hybrid.Session` (`n = 2` sites: site 0 hidden, site 1 visible;
    `a = 1` prior query; `q = 2` adaptive post-publication queries where query 1 depends
    on the oracle's response to query 0). -/
private abbrev ObsView := ZKV0 × Fin U256

private def zkSession (z : ZKV0) : Session U256 2 1 2 Bool (Fin U256 × Bool) ObsView where
  hide i := i == 0
  prior _ := (⟨7, by unfold U256; norm_num⟩, false)
  base k := ⟨(k.1.val + if k.2 then 1 else 0) % U256, Nat.mod_lt _ (NeZero.pos _)⟩
  suffix _ i := i == 1
  value v i := match v 1 with | some l => l | none => ⟨i.val, lt_trans i.isLt (by unfold U256; norm_num)⟩
  initial v := (match v 1 with | some l => l | none => 0, false)
  ask st := (st.1, st.2)
  update st ans := (ans, !st.2)
  finish st := PMF.pure (z, st.1)
  conflict := PMF.pure (z, 0)

/-- Probe 3 (F8 & F9): Joint non-degenerate satisfiability of `V2.ZK.Hybrid.from_minors`
    (and therefore `Minors`, `Ranks.traces`/`helper`/`spareD`/`pass_of_ranks`,
    `Pencil.pencil_spec`, `Exceptional.publication_bound`, `Hybrid.joint`, `Erasure.compare`,
    and `Honest.privacy`) at `Q = 2^96` over `(M, F, G)`. -/
theorem zk_from_minors_joint_probe (v : ValidTrace zkAir) (test : ObsView → PMF Bool) :
    Honest.guard zkDraw (true, 0) = .inr (some (true, 0)) ∧
    let real := (rows (twice decodeF U256) (zkFinish v) (8 * 3072) []).bind
      (fun z => experiment (full (zkSession z)))
    let sim := (retry zkP (Honest.guard zkDraw) (simulated (publicData zkDraw) zkEncode zkError) 8 []).bind
      (fun z => experiment (programmed (zkSession z)))
    |yes (real.bind test) - yes (sim.bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  refine from_minors zkSession zkDraw zkAir zkCompute zkP Prod.fst Prod.snd
    (fun _ => False) zkEncode zkError (G := G) (f := f5) (Q := 2 ^ 96)
    hu256 hf5 le_rfl (by decide) (by norm_num) decodeF (true, 0) (by simp [zkP]) zkMinors
    (by simp [avg]; unfold V2.ZK.atom; positivity)
    ?_ (fun _ _ _ => 0) (fun w x a _ _ => zkDirections_spec w x a) zkFinish
    (fun w => rows_uniform_all_some w (8 * 3072) [] rfl) v test
  intro g
  unfold avg zkP
  rw [Fintype.sum_prod_type]
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_prod, card_F_eq, Nat.cast_mul, ← Finset.mul_sum]
  have hfpos : (0 : ℝ) < f5 := by exact_mod_cast NeZero.pos f5
  have hupos : (0 : ℝ) < U256 := by exact_mod_cast NeZero.pos U256
  apply le_trans (b := 1 / (f5 : ℝ))
  · simp
  · unfold V2.ZK.atom
    rw [div_le_div_iff₀ hfpos hupos, one_mul]
    exact (div_le_iff₀ hfpos).mp (Nat.le_ceil _)

/-! ### Part 4: F9 diagnostic — always-rejecting excluded, arbitrarily small liveness still allowed -/

/-- Confirming F9 fix: an always-rejecting draw (`∀ a ∈ p.support, ¬(draw a).ready`)
    cannot satisfy the liveness conclusion of `Honest.privacy`. -/
theorem always_rejecting_excluded {A : Type} (p : PMF A)
    (draw : A → Honest.Tape M F Record.excluded)
    (hrej : ∀ a ∈ p.support, ¬ (draw a).ready) :
    ¬ ∃ a ∈ p.support, Honest.guard draw a = .inr (some a) := by
  rintro ⟨a, ha, hpub⟩
  exact hrej a ha ((Honest.publishes draw a a).mp hpub).1

/-- Diagnostic: a prover whose `joint` is `0` (failing `Pass`) on all `(2^31 - 1)^5 - 1`
    nonzero `η` values and publishes ONLY at `η = 0` (publication probability `1 / f5 ≈ 2^-155`)
    still satisfies every hypothesis of `V2.ZK.Hybrid.joint` at `Q = 2^96`. -/
private def tinyDraw (η : F) : Honest.Tape M F Record.excluded where
  circle := some zkTriple
  scan := some (Classical.arbitrary _)
  full := zkFull
  free := zkFree
  joint := if η = 0 then zkBlocks else ⟨0, 0, 0⟩
  balance := 0

private theorem zeroBlocks_not_pass : ¬ (⟨0, 0, 0⟩ : Blocks F).Pass := by
  intro ⟨h1, _⟩
  have hsp : LinearMap.range (0 : V F 2378 →ₗ[F] V F 600) = ⊥ := LinearMap.range_zero
  have hr : LinearMap.range (Blocks.random (⟨0, 0, 0⟩ : Blocks F)) = ⊥ := by
    rw [Blocks.random, LinearMap.range_coprod]
    change LinearMap.range (0 : V F 2378 →ₗ[F] V F 600) ⊔
      LinearMap.range (0 : V F 280 →ₗ[F] V F 600) = ⊥
    rw [LinearMap.range_zero, LinearMap.range_zero, sup_bot_eq]
  change finrank F (LinearMap.range (Blocks.random (⟨0, 0, 0⟩ : Blocks F))) =
    finrank F (LinearMap.range (0 : V F 2378 →ₗ[F] V F 600)) + 1 at h1
  rw [hsp, hr, finrank_bot] at h1
  omega

private def tinyCompute : Computation tinyDraw zkAir where
  batch _ _ _ := 0
  linear _ η _ :=
    if h : η = 0 then
      { toFun := fun y i => y.val.2 ⟨i.val + 1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0
  constant _ _ _ := 0

theorem tiny_liveness_satisfies_joint (v : ValidTrace zkAir) (test : ObsView → PMF Bool) :
    (∀ η : F, η ≠ 0 → Honest.guard tinyDraw η = .inl .joint) ∧
    (∃ η ∈ (uniformOfFintype F).support, Honest.guard tinyDraw η = .inr (some η)) ∧
    let pF : PMF F := uniformOfFintype F
    let enc : List Reason → F → Decode M F ZKV0 := fun rs _ x y => PMF.pure (rs.isEmpty, some (x, y))
    let actualF := fun w => retry pF (Honest.guard tinyDraw)
      (actual (publicData tinyDraw) (Honest.data tinyDraw zkAir tinyCompute w) enc zkError) 8 []
    let finF := fun w (ls : List (Option F)) => if ls.all Option.isSome then actualF w else PMF.pure (false, none)
    let real := (rows (twice decodeF U256) (finF v) (8 * 3072) []).bind
      (fun z => experiment (full (zkSession z)))
    let sim := (retry pF (Honest.guard tinyDraw) (simulated (publicData tinyDraw) enc zkError) 8 []).bind
      (fun z => experiment (programmed (zkSession z)))
    |yes (real.bind test) - yes (sim.bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  let pF : PMF F := uniformOfFintype F
  let enc : List Reason → F → Decode M F ZKV0 := fun rs _ x y => PMF.pure (rs.isEmpty, some (x, y))
  let actualF := fun w => retry pF (Honest.guard tinyDraw)
    (actual (publicData tinyDraw) (Honest.data tinyDraw zkAir tinyCompute w) enc zkError) 8 []
  let finF := fun w (ls : List (Option F)) => if ls.all Option.isSome then actualF w else PMF.pure (false, none)
  have h0ready : (tinyDraw 0).ready := by
    have hr := ready_of_minors (zkDraw (true, 0)) zkMinors
    simpa [tinyDraw, zkDraw] using hr
  have hrank : finrank M (LinearMap.range (tinyDraw 0).pub.trace) =
      finrank M (LinearMap.range (tinyDraw 0).full) :=
    h0ready.2.2.1
  refine ⟨?_, ⟨0, by simp, (Honest.publishes tinyDraw 0 0).mpr ⟨h0ready, rfl⟩⟩, ?_⟩
  · intro η hη
    unfold Honest.guard
    have hcirc : (tinyDraw η).circle ≠ none := by simp [tinyDraw]
    have hscan : (tinyDraw η).scan ≠ none := by simp [tinyDraw]
    have htr : finrank M (LinearMap.range (tinyDraw η).pub.trace) =
        finrank M (LinearMap.range (tinyDraw η).full) := hrank
    have hnp : ¬ (tinyDraw η).joint.Pass := by
      simpa [tinyDraw, hη] using zeroBlocks_not_pass
    simp [hcirc, hscan, htr, hnp]
  · refine joint zkSession tinyDraw zkAir tinyCompute pF (fun _ => ()) (fun η => η) (fun _ => False) enc zkError
      (f := f5) (Q := 2 ^ 96) hu256 hf5 le_rfl (by decide) (by norm_num) decodeF
      ⟨0, by simp [pF], h0ready⟩ (by simp [avg]; unfold V2.ZK.atom; positivity) ?_ (fun _ _ _ => 0)
      ?_ finF ?_ v test
    · intro g
      unfold avg pF
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_F_eq, ← Finset.mul_sum]
      have hfpos : (0 : ℝ) < f5 := by exact_mod_cast NeZero.pos f5
      have hupos : (0 : ℝ) < U256 := by exact_mod_cast NeZero.pos U256
      have hsum : (∑ x : F, if g () = x then (1 : ℝ) else 0) = 1 := by simp
      rw [hsum, mul_one, ← one_div]
      unfold V2.ZK.atom
      rw [div_le_div_iff₀ hfpos hupos, one_mul]
      exact (div_le_iff₀ hfpos).mp (Nat.le_ceil _)
    · intro w x η hready _
      have hη0 : η = 0 := by
        by_contra hne
        have hnp : ¬ (tinyDraw η).joint.Pass := by simpa [tinyDraw, hne] using zeroBlocks_not_pass
        exact hnp hready.2.2.2
      subst hη0
      refine ⟨Submodule.zero_mem _, map_zero _, ?_, ?_, ?_⟩
      · exact
          { toFun := fun u => ⟨(0, fun j => if h : 1 ≤ j.val ∧ j.val ≤ 270 then u ⟨j.val - 1, by omega⟩ else 0),
              by simp [Blocks.balanced, tinyDraw]⟩
            map_add' := fun a b => by
              apply Subtype.ext; apply Prod.ext
              · simp
              · ext j
                change (if h : 1 ≤ j.val ∧ j.val ≤ 270 then (a + b) ⟨j.val - 1, by omega⟩ else 0) =
                  (if h : 1 ≤ j.val ∧ j.val ≤ 270 then a ⟨j.val - 1, by omega⟩ else 0) +
                  (if h : 1 ≤ j.val ∧ j.val ≤ 270 then b ⟨j.val - 1, by omega⟩ else 0)
                by_cases h : 1 ≤ j.val ∧ j.val ≤ 270 <;> simp [h]
            map_smul' := fun c a => by
              apply Subtype.ext; apply Prod.ext
              · simp
              · ext j
                change (if h : 1 ≤ j.val ∧ j.val ≤ 270 then (c • a) ⟨j.val - 1, by omega⟩ else 0) =
                  c * (if h : 1 ≤ j.val ∧ j.val ≤ 270 then a ⟨j.val - 1, by omega⟩ else 0)
                by_cases h : 1 ≤ j.val ∧ j.val ≤ 270 <;> simp [h] }
      · intro u; ext i
        change (tinyDraw 0).joint.random (0, fun j => if h : 1 ≤ j.val ∧ j.val ≤ 270 then u ⟨j.val - 1, by omega⟩ else 0) i = 0
        have hj : (tinyDraw 0).joint = zkBlocks := if_pos rfl
        rw [hj]
        change (zkBlocks.spare 0 + zkBlocks.selected _) i = 0
        simp [zkBlocks, truncMap]
      · apply LinearMap.ext; intro u; ext i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, smul_zero, zero_add,
          tinyCompute, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
        have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 270 := ⟨by omega, by omega⟩
        simp [hi]
    · intro w
      have gen : ∀ (n : ℕ) (xs : List (Option F)), xs.all Option.isSome = true →
          rows ((uniformOfFintype F).map some) (finF w) n xs = actualF w := by
        intro n; induction n with
        | zero => intro xs hxs; simp only [rows, finF, hxs, ↓reduceIte]
        | succ n ih =>
          intro xs hxs
          rw [rows, PMF.bind_map]
          have hstep : ∀ x : F, rows ((uniformOfFintype F).map some) (finF w) n (some x :: xs) =
              actualF w := fun x => ih (some x :: xs) (by simp [hxs])
          exact (congrArg (PMF.bind (uniformOfFintype F)) (funext hstep)).trans (bind_const _ _)
      exact gen (8 * 3072) [] rfl

end ZKProbe

#print axioms exact_registered_probe
#print axioms ro_scheduled_probe
#print axioms ro_scheduled_accept_bound
#print axioms ro_submit_nonvacuous
#print axioms zk_witnesses_separated
#print axioms zk_from_minors_joint_probe
#print axioms always_rejecting_excluded
#print axioms tiny_liveness_satisfies_joint

end V2.Referee.P4
