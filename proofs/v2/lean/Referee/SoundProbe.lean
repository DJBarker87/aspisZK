import Referee.SoundGeometry

open Polynomial Finset
open scoped Classical
noncomputable section

namespace V2.Referee.Sound

open V2.Sound V2.Sound.IOP

local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩
local instance : Fintype F := @Fintype.ofFinite _ (finite_of_order card_f)
local instance : Fintype G := @Fintype.ofFinite _ (finite_of_order field_tower.2)
local instance : Nonempty (Outside Record.excluded) := by
  apply Fintype.card_pos_iff.mp
  unfold Outside
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Record.excluded_size,
    ← Nat.card_eq_fintype_card, card_f]
  exact Nat.sub_pos_of_lt (by
    simpa only [pow_one] using pow_lt_pow_right₀ prime_p.one_lt (by decide : 1 < 5))

/-! ### Part 4: Unsatisfiable `Air F G` and `Relation M F` with full `Tables` for every prover -/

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
  have hroot : (quadratic F).eval t = 0 := by
    simp [quadratic, hsq]
  have hlin : (X - C t) ∣ quadratic F := dvd_iff_isRoot.mpr hroot
  obtain ⟨q, hq⟩ := hlin
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    simp at this
  · have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hdeg := congrArg natDegree hq
    have hqd : (quadratic F).natDegree = 2 := by
      rw [quadratic, natDegree_sub_C, natDegree_X_pow]
    have hne1 : (X - C t : F[X]) ≠ 0 := X_sub_C_ne_zero t
    have hne2 : q ≠ 0 := hu.ne_zero
    rw [hqd, natDegree_mul hne1 hne2, natDegree_X_sub_C, hq0] at hdeg
    omega

/-- 6-variable multilinear extension evaluation on `Tail = Fin 64`. -/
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
        ≤ ∑ j : Fin 6, if j = i then 1 else 0 := by
          refine sum_le_sum fun j _ => ?_
          by_cases hlt : j.val < i.val
          · have hne : j ≠ i := fun h => by subst h; omega
            simp [hlt, hne]
          · by_cases heq : j = i
            · subst heq; simp [deg_lin_factor]
            · simp [hlt, heq]
      _ = 1 := by simp
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  apply (natDegree_mul_le).trans
  have h2 : (∑ c : Bits6, if (∀ j : Fin 6, j.val > i.val → c j = b j) then
      C (f (bits6Equiv b) * g (bits6Equiv c)) *
      (∏ j : Fin 6, if j.val < i.val then C (if c j then r j else 1 - r j)
        else if j = i then (if c j then X else 1 - X) else (1 : G[X])) else 0).natDegree ≤ 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
    split
    · exact (natDegree_C_mul_le _ _).trans (hprod_le c)
    · simp
  have h1 := hprod_le b
  omega

/-- Evaluated at `t`, the `i`-th partial sum sums `f(b)g(c)` over all pairs agreeing above `i`,
    weighted at coordinates `< i` by `r` and at `i` by `t`. -/
private def partialVal (f g : Tail → G) (r : Fin 6 → G) (k : ℕ) : G :=
  ∑ b : Bits6, ∑ c : Bits6,
    if (∀ j : Fin 6, k ≤ j.val → c j = b j) then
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
  rw [eval_mul, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  split
  · rw [eval_mul, eval_C, eval_prod, eval_prod]
    have hev (u : Bits6) :
        (∏ j : Fin 6, (if j.val < i.val then C (if u j then r j else 1 - r j)
          else if j = i then (if u j then X else 1 - X) else (1 : G[X])).eval t) =
        ∏ j : Fin 6, if j.val < i.val then (if u j then r j else 1 - r j)
          else if j = i then (if u j then t else 1 - t) else 1 := by
      refine prod_congr rfl fun j _ => ?_
      split
      · rw [eval_C]
      · split
        · cases u j <;> simp
        · rw [eval_one]
    rw [hev b, hev c]
    ring
  · rw [eval_zero, mul_zero]

private theorem finalRoundPoly_boundary (f g : Tail → G) (r : Fin 6 → G) (i : Fin 6) :
    boundary (finalRoundPoly f g r i) = partialVal f g r i.val := by
  unfold boundary partialVal
  rw [finalRoundPoly_eval, finalRoundPoly_eval, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have hsplit_cond : (∀ j : Fin 6, i.val ≤ j.val → c j = b j) ↔
      (∀ j : Fin 6, j.val > i.val → c j = b j) ∧ c i = b i := by
    constructor
    · intro h; exact ⟨fun j hj => h j (by omega), h i le_rfl⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases he : j = i
      · exact he ▸ h2
      · exact h1 j (by have : j.val ≠ i.val := fun hv => he (Fin.ext hv); omega)
  have hprod_at (u : Bits6) (t : G) :
      (∏ j : Fin 6, if j.val < i.val then (if u j then r j else 1 - r j)
        else if j = i then (if u j then t else 1 - t) else 1) =
      (if u i then t else 1 - t) *
        (∏ j : Fin 6, if j.val < i.val then (if u j then r j else 1 - r j) else 1) := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => if j.val < i.val then (if u j then r j else 1 - r j) else 1) (mem_univ i)]
    have h1 : (if i.val < i.val then (if u i then r i else 1 - r i) else if i = i then (if u i then t else 1 - t) else 1) =
        (if u i then t else 1 - t) := by simp
    have h2 : (if i.val < i.val then (if u i then r i else 1 - r i) else (1 : G)) = 1 := by simp
    rw [h1, h2, one_mul]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (mem_erase.mp hj).1
    by_cases hlt : j.val < i.val <;> simp [hlt, hne]
  by_cases hhi : ∀ j : Fin 6, j.val > i.val → c j = b j
  · rw [if_pos hhi, if_pos hhi, hprod_at b 0, hprod_at c 0, hprod_at b 1, hprod_at c 1]
    by_cases hbi : c i = b i
    · have hall : ∀ j : Fin 6, i.val ≤ j.val → c j = b j := hsplit_cond.mpr ⟨hhi, hbi⟩
      rw [if_pos hall, hbi]
      cases b i <;> simp
    · have hnot : ¬ ∀ j : Fin 6, i.val ≤ j.val → c j = b j := fun h => hbi (hsplit_cond.mp h).2
      rw [if_neg hnot]
      cases hb : b i <;> cases hc : c i <;> simp_all
  · have hnot : ¬ ∀ j : Fin 6, i.val ≤ j.val → c j = b j := fun h => hhi (hsplit_cond.mp h).1
    rw [if_neg hhi, if_neg hhi, if_neg hnot, add_zero]

private theorem finalRoundPoly_eval_r (f g : Tail → G) (r : Fin 6 → G) (i : Fin 6) :
    (finalRoundPoly f g r i).eval (r i) = partialVal f g r (i.val + 1) := by
  rw [finalRoundPoly_eval]
  unfold partialVal
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have hcond : (∀ j : Fin 6, j.val > i.val → c j = b j) ↔ (∀ j : Fin 6, i.val + 1 ≤ j.val → c j = b j) := by
    constructor <;> intro h j hj <;> exact h j (by omega)
  have hprod (u : Bits6) :
      (∏ j : Fin 6, if j.val < i.val then (if u j then r j else 1 - r j)
        else if j = i then (if u j then r i else 1 - r i) else 1) =
      (∏ j : Fin 6, if j.val < i.val + 1 then (if u j then r j else 1 - r j) else 1) := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hlt : j.val < i.val
    · have hlt1 : j.val < i.val + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : j = i
      · subst heq; simp
      · have hne : j.val ≠ i.val := fun hv => heq (Fin.ext hv)
        have hnot : ¬ j.val < i.val + 1 := by omega
        simp [hlt, heq, hnot]
  by_cases h : ∀ j : Fin 6, j.val > i.val → c j = b j
  · rw [if_pos h, if_pos (hcond.mp h), hprod b, hprod c]
  · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]

private theorem finalRoundPoly_chain (f g : Tail → G) (r : Fin 6 → G) :
    Chain (finalRoundPoly f g r) r (dot f g) (mle6 f r * mle6 g r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finalRoundPoly_boundary]
    unfold partialVal dot
    rw [← bits6Equiv.sum_comp]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne
      have hnot : ¬ ∀ j : Fin 6, (0 : Fin 6).val ≤ j.val → c j = b j := by
        intro h; exact hne (funext fun j => h j (Nat.zero_le _))
      rw [if_neg hnot]
    · intro h; exact (h (mem_univ _)).elim
  · intro i
    rw [finalRoundPoly_boundary, finalRoundPoly_eval_r]
    rfl
  · rw [finalRoundPoly_eval_r]
    unfold partialVal mle6
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have hall : ∀ j : Fin 6, (Fin.last 5).val + 1 ≤ j.val → c j = b j := fun j hj => by
      have := j.isLt; simp at hj; omega
    have hlt (j : Fin 6) : j.val < (Fin.last 5).val + 1 := j.isLt
    rw [if_pos hall]
    have hp (u : Bits6) :
        (∏ j : Fin 6, if j.val < (Fin.last 5).val + 1 then (if u j then r j else 1 - r j) else 1) =
        ∏ j : Fin 6, if u j then r j else 1 - r j :=
      prod_congr rfl fun j _ => if_pos (hlt j)
    rw [hp b, hp c, mul_assoc]
    exact (mul_mul_mul_comm (f (bits6Equiv b)) _ (g (bits6Equiv c)) _).symm

private theorem finalRoundPoly_prefix (f g : Tail → G) (r₁ r₂ : Fin 6 → G) (i : Fin 6)
    (h : ∀ j : Fin 6, j.val < i.val → r₁ j = r₂ j) :
    finalRoundPoly f g r₁ i = finalRoundPoly f g r₂ i := by
  unfold finalRoundPoly
  refine sum_congr rfl fun b _ => ?_
  have hp (u : Bits6) :
      (∏ j : Fin 6, if j.val < i.val then C (if u j then r₁ j else 1 - r₁ j)
        else if j = i then (if u j then X else 1 - X) else (1 : G[X])) =
      (∏ j : Fin 6, if j.val < i.val then C (if u j then r₂ j else 1 - r₂ j)
        else if j = i then (if u j then X else 1 - X) else (1 : G[X])) := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hlt : j.val < i.val
    · simp [hlt, h j hlt]
    · simp [hlt]
  rw [hp b]
  refine congrArg (_ * ·) (sum_congr rfl fun c _ => ?_)
  by_cases hcond : ∀ j : Fin 6, j.val > i.val → c j = b j
  · rw [if_pos hcond, if_pos hcond, hp c]
  · rw [if_neg hcond, if_neg hcond]

/-- 10-variable equality polynomial `∏_j (1 - x_j + z_j (2 x_j - 1))` partial sums
    for constant row residual `c = (ofFn 33 1).eval θ` and multiplier `η`. -/
private def semConst (θ : F) : F := (ofFn 33 (fun _ => (1 : F))).eval θ

private def semRoundPoly (θ η : F) (z x : Fin 10 → F) (i : Fin 10) : F[X] :=
  C (semConst θ * η *
      (∏ j : Fin 10, if j.val < i.val then (1 - x j + z j * (2 * x j - 1)) else 1)) *
    ((1 - X) + C (z i) * (C 2 * X - 1))

private theorem semRoundPoly_deg (θ η : F) (z x : Fin 10 → F) (i : Fin 10) :
    (semRoundPoly θ η z x i).natDegree ≤ 27 := by
  unfold semRoundPoly
  apply (natDegree_C_mul_le _ _).trans
  have h1 : ((1 : F[X]) - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h2 : (C (z i) * (C 2 * X - 1)).natDegree ≤ 1 := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  exact ((natDegree_add_le _ _).trans (max_le h1 h2)).trans (by decide)

private theorem contract_const (z : Fin 10 → F) (c : F) (n : ℕ) (x : Bits) (hn : n ≤ 10) :
    IOP.contract z (fun _ => c) n x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [IOP.contract, dif_pos (show n < 10 by omega), ih _ (by omega)]
    ring

private theorem semRoundPoly_chain (θ η : F) (z x : Fin 10 → F) :
    Chain (semRoundPoly θ η z x) x (semConst θ * η)
      (semConst θ * η * ∏ j : Fin 10, (1 - x j + z j * (2 * x j - 1))) := by
  have hbd (i : Fin 10) :
      boundary (semRoundPoly θ η z x i) =
      semConst θ * η * ∏ j : Fin 10, if j.val < i.val then (1 - x j + z j * (2 * x j - 1)) else 1 := by
    unfold boundary semRoundPoly
    simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
    ring
  have hev (i : Fin 10) :
      (semRoundPoly θ η z x i).eval (x i) =
      semConst θ * η * ∏ j : Fin 10, if j.val < i.val + 1 then (1 - x j + z j * (2 * x j - 1)) else 1 := by
    unfold semRoundPoly
    simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
    rw [mul_assoc]
    congr 1
    rw [← mul_prod_erase univ (fun j : Fin 10 => if j.val < i.val then (1 - x j + z j * (2 * x j - 1)) else 1) (mem_univ i),
      ← mul_prod_erase univ (fun j : Fin 10 => if j.val < i.val + 1 then (1 - x j + z j * (2 * x j - 1)) else 1) (mem_univ i)]
    have h1 : (if i.val < i.val then (1 - x i + z i * (2 * x i - 1)) else (1 : F)) = 1 := by simp
    have h2 : (if i.val < i.val + 1 then (1 - x i + z i * (2 * x i - 1)) else (1 : F)) =
        (1 - x i + z i * (2 * x i - 1)) := by simp
    rw [h1, h2, one_mul, mul_comm]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (mem_erase.mp hj).1
    have hne' : j.val ≠ i.val := fun hv => hne (Fin.ext hv)
    by_cases hlt : j.val < i.val
    · have : j.val < i.val + 1 := by omega
      simp [hlt, this]
    · have : ¬ j.val < i.val + 1 := by omega
      simp [hlt, this]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbd]; simp
  · intro i; rw [hbd, hev]; rfl
  · rw [hev]
    have hp : (∏ j : Fin 10, if j.val < (Fin.last 9).val + 1 then (1 - x j + z j * (2 * x j - 1)) else 1) =
        ∏ j : Fin 10, (1 - x j + z j * (2 * x j - 1)) :=
      prod_congr rfl fun j _ => if_pos j.isLt
    rw [hp]

private theorem semRoundPoly_prefix (θ η : F) (z x₁ x₂ : Fin 10 → F) (i : Fin 10)
    (h : ∀ j : Fin 10, j.val < i.val → x₁ j = x₂ j) :
    semRoundPoly θ η z x₁ i = semRoundPoly θ η z x₂ i := by
  unfold semRoundPoly
  have hp : (∏ j : Fin 10, if j.val < i.val then (1 - x₁ j + z j * (2 * x₁ j - 1)) else 1) =
      ∏ j : Fin 10, if j.val < i.val then (1 - x₂ j + z j * (2 * x₂ j - 1)) else 1 := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hlt : j.val < i.val
    · simp [hlt, h j hlt]
    · simp [hlt]
  rw [hp]

/-- Concrete unsatisfiable `Air F G` with real OOD weights, real 6-round final sumcheck,
    and real 10-round semantic sumcheck on a constant nonzero constraint `rows = 1`. -/
private def oodWeight (t : F) (r : Row) : G :=
  ((circleBasis G).poly (Pi.single r 1)).eval (eHom t) / (1 + (eHom t) ^ 2) ^ 512

private theorem oodWeight_law (t : F) (p : F[X]) (hp : (circleBasis G).poly (fun i => eHom (readCoeff F p i)) = p.map eHom) :
    p.eval t = (1 + t ^ 2) ^ 512 *
      Function.invFun eHom (dot (fun r => eHom (readCoeff F p r)) (oodWeight t)) := by
  have hne : (1 + (eHom t) ^ 2 : G) ^ 512 ≠ 0 := by
    apply pow_ne_zero
    have h1 := one_add_sq_ne_zero_F t
    intro hz
    apply h1
    apply eHom.injective
    simpa [map_add, map_pow, map_one] using hz
  have hlin : (circleBasis G).poly (fun r => eHom (readCoeff F p r)) =
      ∑ r : Row, eHom (readCoeff F p r) • (circleBasis G).poly (Pi.single r 1) := by
    have hvec : (fun r => eHom (readCoeff F p r)) = ∑ r : Row, eHom (readCoeff F p r) • Pi.single r (1 : G) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_smul]
  have hdot : dot (fun r => eHom (readCoeff F p r)) (oodWeight t) =
      eHom (p.eval t / (1 + t ^ 2) ^ 512) := by
    unfold dot oodWeight
    have h1 : (∑ r : Row, eHom (readCoeff F p r) *
        (((circleBasis G).poly (Pi.single r 1)).eval (eHom t) / (1 + (eHom t) ^ 2) ^ 512)) =
        (∑ r : Row, eHom (readCoeff F p r) * ((circleBasis G).poly (Pi.single r 1)).eval (eHom t)) /
        (1 + (eHom t) ^ 2) ^ 512 := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => (mul_div_assoc _ _ _).symm
    rw [h1]
    have h2 : (∑ r : Row, eHom (readCoeff F p r) * ((circleBasis G).poly (Pi.single r 1)).eval (eHom t)) =
        (p.map eHom).eval (eHom t) := by
      rw [← hp, hlin, eval_finsetSum]
      refine sum_congr rfl fun r _ => ?_
      rw [eval_smul, smul_eq_mul]
    rw [h2, eval_map_apply, map_div₀, map_pow, map_add, map_one, map_pow]
  rw [hdot, Function.leftInverse_invFun eHom.injective]
  have hneF : (1 + t ^ 2 : F) ^ 512 ≠ 0 := pow_ne_zero 512 (one_add_sq_ne_zero_F t)
  exact (mul_div_cancel₀ (p.eval t) hneF).symm

def unsatAir : Air F G where
  terminal := fun _ θ z _ η x _ =>
    semConst θ * η * ∏ j : Fin 10, (1 - x j + z j * (2 * x j - 1))
  weight := fun _ pts k =>
    if k.val = 4 then oodWeight pts.1
    else if k.val = 5 then oodWeight pts.2.1
    else if k.val = 6 then oodWeight pts.2.2
    else 0
  inactive := 0
  finalEval := mle6
  queryWeight := fun i t => ((lastBasis G).poly (Pi.single t 1)).eval (eHom (bHom (zNodeM i)))
  rows := fun _ _ _ _ => 1
  sums := fun _ _ => 0
  maskTotal := fun _ => 0
  link := fun _ _ => 0

def unsatRelation : Relation M F where
  lanes := fun _ _ _ => 1
  copies := fun _ _ => 0

theorem unsatRelation_no_witness : ¬ ∃ a, Valid unsatRelation a := by
  rintro ⟨a, hlanes, _⟩
  have h1 := hlanes ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩) ⟨0, by decide⟩
  exact one_ne_zero h1

theorem unsatRowLayout : RowLayout probeGeometry unsatAir (Equiv.refl Row) unsatRelation :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ => rfl⟩

private def emptyLinks : (Fin 27 → Row → F) → Links F := fun _ =>
  ⟨∅, fun _ => 0, fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim⟩

private def bitsEquiv : Bits ≃ IOP.Row :=
  (Fintype.equivFinOfCardEq (show Fintype.card Bits = 1024 by simp [Bits])).trans
    (Fintype.equivFinOfCardEq (show Fintype.card IOP.Row = 1024 by simp [IOP.Row, Mid, Tail, Lane])).symm

/-! ### Part 5: Explicit accounting strategy `probeStrategy P` satisfying `Tables` for EVERY prover `P` -/

/-- Helper: build a `Direction G` for a vector discrepancy `v : I → Col → G` fixed before `g`. -/
private def mkDirection {I : Type} [Fintype I] (v : I → Col → G) : Direction G :=
  if h : ∃ i j, v i j ≠ 0 then
    let i := h.choose
    if h1 : ∃ k : Fin 29, v i k.succ ≠ 0 then
      let k := h1.choose
      ⟨k, fun restG => fun _ =>
        ⟨C (v i 0 + ∑ l ∈ univ.erase k,
            (if hl : l ≠ k then restG ⟨l, hl⟩ else 0) * v i l.succ) + C (v i k.succ) * X,
          (natDegree_add_le _ _).trans (max_le (le_trans (le_of_eq (natDegree_C _)) (Nat.zero_le 1))
            ((natDegree_C_mul_le _ _).trans (by simp)))⟩⟩
    else
      ⟨0, fun restG => fun _ =>
        ⟨C (v i 0 + ∑ l ∈ univ.erase 0,
            (if hl : l ≠ 0 then restG ⟨l, hl⟩ else 0) * v i l.succ) + C (v i (0 : Fin 29).succ) * X,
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
    rw [heq]
    unfold batch
    simp only [smul_eq_mul]
    have hsplit := (sum_erase_add (s := univ) (f := fun l => g l * v i l.succ) (mem_univ k)).symm
    linear_combination -hsplit
  have hi : ∃ j, v h.choose j ≠ 0 := h.choose_spec
  by_cases h1 : ∃ k : Fin 29, v h.choose k.succ ≠ 0
  · refine ⟨h.choose, hi, Or.inl ?_, 0, ?_⟩
    · unfold mkDirection
      rw [dif_pos h]; dsimp only; rw [dif_pos h1]
      exact h1.choose_spec
    · unfold mkDirection
      rw [dif_pos h]; dsimp only; rw [dif_pos h1]
      dsimp only
      rw [hsum_eq h.choose h1.choose]
  · have h1' : ∀ k : Fin 29, v h.choose k.succ = 0 := by push Not at h1; exact h1
    refine ⟨h.choose, hi, Or.inr h1', 0, ?_⟩
    unfold mkDirection
    rw [dif_pos h]; dsimp only; rw [dif_neg h1]
    dsimp only
    rw [hsum_eq h.choose 0]

/-- Enumerate up to 469 elements of a candidate finset into `Fin 469`. -/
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
  unfold slotList
  rw [dif_pos idx.isLt]
  have heq : (⟨idx.val, idx.isLt⟩ : Fin c.list.card) = idx := Fin.ext rfl
  rw [heq, Equiv.symm_apply_apply]

/-- Per-stage helper definitions for `probeStrategy`. -/
private def stratCands (P : Prover probeGeometry Record.excluded) (t : Test)
    (ht : Test.theta.ctorIdx < t.ctorIdx)
    (h : History (Game probeGeometry Record.excluded) t) : Candidates F :=
  (circle_candidates _ (bHom.injective.comp (distinctNodes probeGeometry probeCodes))
    (received probeGeometry Record.excluded P ht h)).choose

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
         (unsatAir.weight xsem pts i))⟩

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
    let tp := combined (fun j => dot pr (unsatAir.weight xsem pts j)) (dot pr unsatAir.inactive)
    ⟨cp - tp, (natDegree_sub_le _ _).trans (max_le (ofFn_deg _) (ofFn_deg _))⟩

private theorem productPoly_deg {I : Type} [Fintype I] (u w : Block I G) :
    (productPoly u w).natDegree ≤ 6 := by
  unfold productPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact ofFn_deg _

private def subShort {d : ℕ} (a : Short G d) (b : G[X]) (hb : b.natDegree ≤ d) : Short G d :=
  ⟨a.val - b, (natDegree_sub_le a.val b).trans (max_le a.property hb)⟩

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
    (combined (fun j => unsatAir.weight xsem pts j i) (unsatAir.inactive i)).eval (eHom kap)
  let fst := P.first h
  ⟨initialChannels probeGeometry Record.excluded P (by decide) h,
   fun k =>
     let v := slotList cands k
     let pr := batch g (fun j i => eHom (data probeGeometry v j i))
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
    (combined (fun j => unsatAir.weight xsem pts j i) (unsatAir.inactive i)).eval (eHom kap)
  let snd := P.second h
  ⟨laterChannels probeGeometry Record.excluded P h,
   fun k =>
     let v := slotList cands k
     let pr := batch g (fun j i => eHom (data probeGeometry v j i))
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
  let rgt : Line₁ → G := fun i => mix V_ch a1 i.1 - ((lastBasis G).poly fin).eval (eHom (bHom (zNodeM i.1)))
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
    (combined (fun j => unsatAir.weight xsem pts j i) (unsatAir.inactive i)).eval (eHom kap)
  let fld := dual a1 (dual a0 wt)
  let V_ch := laterChannels probeGeometry Record.excluded P (restrict (by decide) h)
  let sndOut := (P.second (restrict (by decide) h)).val.eval a1
  let fin := P.final (restrict (by decide) h)
  let qClaim := (ofFn 21 (fun i => mix V_ch a1 (order q i).val.1)).eval rh
  let qWt : Tail → G := fun t => (ofFn 21 (fun i => unsatAir.queryWeight (order q i).val.1 t)).eval rh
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
    let lam : G := eHom (h ⟨.finalBatch, by decide⟩)
    let wt : Row → G := fun j =>
      (combined (fun l => unsatAir.weight xsem pts l j) (unsatAir.inactive j)).eval (eHom kap)
    let fld := dual a1 (dual a0 wt)
    let fin := P.final (restrict (by decide) h)
    let qWt : Tail → G := fun t => (ofFn 21 (fun j => unsatAir.queryWeight (order q j).val.1 t)).eval rh
    let lw := fld + lam • qWt
    let cert := P.certificate h i pre
    let tru := finalRoundPoly fin lw (fun j => eHom (pre j)) i
    fun _ => subShort cert tru (finalRoundPoly_deg _ _ _ _)

/-- Construct a concrete accounting strategy for ANY adaptive prover `P`. -/
def probeStrategy (P : Prover probeGeometry Record.excluded) :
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

private theorem probeTables (P : Prover probeGeometry Record.excluded)
    (r : Coins probeGeometry Record.excluded) :
    Tables probeGeometry unsatAir Record.excluded (run probeGeometry Record.excluded P r)
      r (probeStrategy P) bitsEquiv emptyLinks := by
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
      unfold unsatAir dot probeGeometry
      have hv : v = ∑ t : Tail, v t • Pi.single t (1 : G) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum, eval_finsetSum]
      refine sum_congr rfl fun t _ => ?_
      rw [map_smul, eval_smul, smul_eq_mul]
    · refine ⟨finalRoundPoly (run probeGeometry Record.excluded P r).final
        (lastWeight probeGeometry unsatAir Record.excluded r)
        (lastPoint probeGeometry Record.excluded r),
        finalRoundPoly_chain _ _ _, fun i => ⟨0, ?_⟩⟩
      dsimp only [msg, play, before, probeStrategy, stratFinalRounds, subShort]
      refine congrArg (((run probeGeometry Record.excluded P r).certificate i).val - ·) ?_
      apply finalRoundPoly_prefix
      intro j hj
      unfold prefixAt earlier lastPoint
      simp [show j < i from hj]; rfl
  · -- parity
    intro v hv hne
    obtain ⟨k, hk⟩ := mem_slotList (hcand .affineBatch (by decide) hv)
    obtain ⟨i, hi, hslope, hrec⟩ := mkDirection_spec (parityVec probeGeometry v)
      (γ probeGeometry Record.excluded r) hne
    have hch : (msg probeGeometry Record.excluded r (probeStrategy P) .affineBatch).checks (0, k) =
        mkDirection (parityVec probeGeometry v) := by
      dsimp only [msg, play, before, probeStrategy, stratAffineBatch]
      rw [if_pos rfl, hk]
    refine ⟨i, hi, (0, k), ?_, ?_⟩
    · rw [hch]; exact hslope
    · rw [hch]; exact hrec
  · -- values
    intro v hv _ hne
    obtain ⟨k, hk⟩ := mem_slotList (hcand .affineBatch (by decide) hv)
    obtain ⟨i, hi, hslope, hrec⟩ := mkDirection_spec
      (discrepancy probeGeometry unsatAir Record.excluded (run probeGeometry Record.excluded P r) r v)
      (γ probeGeometry Record.excluded r) hne
    have hch : (msg probeGeometry Record.excluded r (probeStrategy P) .affineBatch).checks (1, k) =
        mkDirection (discrepancy probeGeometry unsatAir Record.excluded (run probeGeometry Record.excluded P r) r v) := by
      dsimp only [msg, play, before, probeStrategy, stratAffineBatch]
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0), hk]; rfl
    refine ⟨i, hi, (1, k), ?_, ?_⟩
    · rw [hch]; exact hslope
    · rw [hch]; exact hrec
  · -- kappa
    intro v hv _
    obtain ⟨k, hk⟩ := mem_slotList (hcand .kappa (by decide) hv)
    refine ⟨k, ?_⟩
    dsimp only [msg, play, before, probeStrategy, stratKappa]
    rw [hk]; rfl
  · -- first
    intro v hv _
    obtain ⟨k, hk⟩ := mem_slotList (hcand .fold₀ (by decide) hv)
    refine ⟨k, ?_⟩
    dsimp only [msg, play, before, probeStrategy, stratFold0, subShort]
    rw [hk]
    unfold firstError
    exact congrArg (_ - ·) (congrArg₂ productPoly rfl rfl)
  · -- second
    intro v hv _
    obtain ⟨k, hk⟩ := mem_slotList (hcand .fold₁ (by decide) hv)
    refine ⟨k, ?_⟩
    dsimp only [msg, play, before, probeStrategy, stratFold1, subShort]
    rw [hk]
    unfold secondError
    exact congrArg (_ - ·) (congrArg₂ productPoly rfl rfl)
  · -- endpoint
    intro v _ hc j
    unfold trueAnswers forms unsatAir
    refine ⟨?_, ?_, ?_⟩
    · simpa [data, probeGeometry] using oodWeight_law (points probeGeometry Record.excluded r).1 (v j) (hc j)
    · simpa [data, probeGeometry] using oodWeight_law (points probeGeometry Record.excluded r).2.1 (v j) (hc j)
    · simpa [data, probeGeometry] using oodWeight_law (points probeGeometry Record.excluded r).2.2 (v j) (hc j)
  · -- semantic
    intro v _ _
    let θ : F := r .theta
    let z : Fin 10 → F := r .equality
    let μ : F := r .mu
    let η : F := r .eta
    let xsem : Fin 10 → F := r .masked
    have hconst_tbl : table probeGeometry unsatAir Record.excluded r bitsEquiv v =
        fun _ => semConst θ := rfl
    have hinterp : interp probeGeometry unsatAir Record.excluded r bitsEquiv v =
        semConst θ := by
      unfold interp
      rw [hconst_tbl]
      exact contract_const z (semConst θ) 10 _ le_rfl
    have hhel : (helperPoly probeGeometry unsatAir Record.excluded r bitsEquiv v).eval μ =
        semConst θ := by
      unfold helperPoly
      rw [hinterp, ofFn_eq_sum_monomial, eval_finsetSum, Fin.sum_univ_five]
      simp only [eval_monomial]
      change semConst θ * μ ^ 0 + 0 * μ ^ 1 + 0 * μ ^ 2 + 0 * μ ^ 3 + 0 * μ ^ 4 = semConst θ
      ring
    refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · intro ⟨i, hi⟩
      exact ⟨i, hi, 0, rfl⟩
    · intro i ⟨x, hx⟩
      refine ⟨x, hx, 0, ?_⟩
      change C (semConst θ) + C (0 : F) * X =
        erasePoly z (table probeGeometry unsatAir Record.excluded r bitsEquiv v) i x
      unfold erasePoly
      dsimp only
      rw [hconst_tbl, contract_const _ _ i.val _ (by omega),
        contract_const _ _ i.val _ (by omega), sub_self]
    · refine ⟨0, ?_⟩
      change ofFn 5 (Fin.cons (semConst θ) (fun _ => 0)) =
        helperPoly probeGeometry unsatAir Record.excluded r bitsEquiv v
      unfold helperPoly
      rw [hinterp]; rfl
    · refine ⟨0, ?_⟩
      change C (0 - (run probeGeometry Record.excluded P r).total) + C (semConst θ) * X =
        totalError probeGeometry unsatAir Record.excluded (run probeGeometry Record.excluded P r) r bitsEquiv v
      unfold totalError
      rw [hhel]; rfl
    · refine ⟨0, ?_⟩
      have htot : trueTotal probeGeometry unsatAir Record.excluded r bitsEquiv v =
          semConst θ * η := by
        unfold trueTotal
        change (0 : F) + (helperPoly probeGeometry unsatAir Record.excluded r bitsEquiv v).eval μ * η = _
        rw [zero_add, hhel]
      rw [htot]
      have hch := semRoundPoly_chain θ η z xsem
      convert hch using 1
      · funext i
        exact semRoundPoly_prefix θ η z (prefixAt i xsem) xsem i (fun j hj => by
          unfold prefixAt earlier; simp [show j < i from hj])
      · rfl
  · -- copy
    refine ⟨?_, fun _ _ => by simp [unsatAir, emptyLinks], ?_, ?_⟩
    · intro n hn hle h0
      have hM : (n : M) = 0 := bHom.injective (by simpa using h0)
      have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hM
      unfold p at hd; omega
    · intro _ _ _ ⟨i, hi, _⟩
      exact (Finset.notMem_empty i hi).elim
    · intro _ _ _
      constructor <;> intro _ _ <;> simp [emptyLinks, Links.numerator, Links.residues, Links.values, unsatAir]

/-! ### Part 6: Top-level probe theorems -/

private def anyScan : Scan :=
  ⟨(univ : Finset Line₁).toList, nodup_toList _, by ext x; simp⟩

attribute [-instance] Fintype.decidablePiFintype in
/-- Joint satisfiability & non-vacuity of `registered_bound` and `exact_fields`:
    conditionally on `BCH25_Theorem_4_6 G`, EVERY adaptive prover `P` has acceptance
    probability at most `R < 2^(-133)` on the concrete unsatisfiable relation `unsatRelation`. -/
theorem sound_probe_unsat_bound (bch25_theorem_4_6 : BCH25_Theorem_4_6 G)
    (P : Prover probeGeometry Record.excluded) :
    prob (event fun r : Coins probeGeometry Record.excluded =>
      Accept probeGeometry unsatAir Record.excluded (run probeGeometry Record.excluded P r) r) ≤ R ∧
    R < unit133 := by
  have hreg := registered_bound probeGeometry unsatAir Record.excluded (probeStrategy P)
    bitsEquiv emptyLinks P probeCodes anyScan (Equiv.refl Row) unsatRelation
    unsatRowLayout (probeTables P) bch25_theorem_4_6 card_f field_tower.2 Record.excluded_size
  refine ⟨(bind_event _ _ fun r hr =>
    occurs.mpr (no_witness probeGeometry unsatAir Record.excluded _ r anyScan (Equiv.refl Row)
      unsatRelation hr unsatRelation_no_witness)).trans hreg.1, hreg.2⟩

attribute [-instance] Fintype.decidablePiFintype in
/-- Also instantiate `Guarantee.exact_fields` directly via `assemble`. -/
theorem sound_probe_exact_fields (bch25_theorem_4_6 : BCH25_Theorem_4_6 G)
    (P : Prover probeGeometry Record.excluded) :
    prob (event fun r : Coins probeGeometry Record.excluded =>
      Unexplained probeGeometry unsatAir Record.excluded
        (run probeGeometry Record.excluded P r) r anyScan (Equiv.refl Row) unsatRelation) ≤ R ∧
    R < unit133 :=
  exact_fields probeGeometry unsatAir (register probeGeometry Record.excluded probeCodes P (probeStrategy P))
    P anyScan (Equiv.refl Row) unsatRelation probeCodes unsatRowLayout
    (fun r => assemble probeGeometry unsatAir Record.excluded r (probeStrategy P)
      bitsEquiv emptyLinks P probeCodes (probeTables P r))
    bch25_theorem_4_6

#print axioms probeCodes
#print axioms unsatRelation_no_witness
#print axioms unsatRowLayout
#print axioms sound_probe_unsat_bound
#print axioms sound_probe_exact_fields
end V2.Referee.Sound
