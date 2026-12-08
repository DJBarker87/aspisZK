import FixKeysLengths
import ProgramFiniteBind
import HonestCallInterface

/-!
# FixKeysGameHop — Generic ROM Game-Hop Lemma for `upload.rs` `create_with_seed` Nonce Keys

Proves the random-oracle model game-hop lemma replacing `upload.rs:46-77`'s nonce-key derivation
(`key_{c, i} := H (cwsAddr (base c) (seeds c i) (program c))` with intra-call duplicate-key
rejection) by independent uniform 256-bit keys `K : Fin n → Fin 8 → State` independent of the
oracle `H`.

Exact bound (`rom_upload_keys_game_hop`):
  `distributionDistance (real upload.rs) (ideal uniform 256-bit keys)`
  `≤ (Q_cws : ℚ) * (8 * n : ℚ) / 2^192`
  `  + ((Nat.choose (8 * n) 2 : Nat) : ℚ) / 2^192`
  `  + (28 * n : ℚ) / 2^256`

This module imports NO prover, field, or Aeneas definitions and is reusable by BOTH the privacy
theorem (`FixKeysTheorem`) and the redirect theorem (`AspisRREmit*`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.FixKeys

open Classical
open scoped BigOperators
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.T1AssemblyPivot (indicator)
open PTOP.PrivacyGame (average average_const average_equiv average_prod average_comm)
open HonestCall (Law distributionDistance)
open ManySpend.FiniteLaw

/-! ## 1. Basic `indicator`, `average`, and `distributionDistance` helpers -/

private theorem indicator_nonneg (P : Prop) : (0 : ℚ) ≤ indicator P := by
  by_cases h : P <;> simp only [indicator, h, ↓reduceIte, le_refl, zero_le_one]

private theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  by_cases h : P <;> simp only [indicator, h, ↓reduceIte, le_refl, zero_le_one]

private theorem indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  by_cases hP : P
  · simp only [indicator, hP, h hP, ↓reduceIte, le_refl]
  · simp only [indicator, hP, ↓reduceIte]; exact indicator_nonneg Q

private theorem indicator_or_le (P Q : Prop) :
    indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [indicator, hP, hQ]

private theorem indicator_exists_finset_le {ι : Type} (s : Finset ι) (P : ι → Prop) :
    indicator (∃ i ∈ s, P i) ≤ ∑ i ∈ s, indicator (P i) := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i₀, hi₀, hP₀⟩ := h
    rw [indicator, if_pos ⟨i₀, hi₀, hP₀⟩]
    have h1 : indicator (P i₀) = 1 := by simp only [indicator, hP₀, ↓reduceIte]
    rw [← h1]
    exact Finset.single_le_sum (fun i _ => indicator_nonneg (P i)) hi₀
  · rw [indicator, if_neg h]
    exact Finset.sum_nonneg (fun i _ => indicator_nonneg (P i))

private theorem indicator_exists_list_le {ι : Type} (l : List ι) (P : ι → Prop) :
    indicator (∃ x ∈ l, P x) ≤ (l.map (fun x => indicator (P x))).sum := by
  induction l with
  | nil => simp [indicator]
  | cons a t ih =>
    have hiff : (∃ x ∈ a :: t, P x) ↔ (P a ∨ ∃ x ∈ t, P x) := by
      simp [List.mem_cons]
    rw [show indicator (∃ x ∈ a :: t, P x) = indicator (P a ∨ ∃ x ∈ t, P x) by simp [hiff]]
    simp only [List.map_cons, List.sum_cons]
    exact (indicator_or_le _ _).trans (add_le_add le_rfl ih)

private theorem average_eq_sum_div {T : Type} [Fintype T] (f : T → ℚ) :
    average f = (∑ t : T, f t) / (Fintype.card T : ℚ) := rfl

private theorem average_nonneg {T : Type} [Fintype T] {f : T → ℚ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ average f :=
  div_nonneg (Finset.sum_nonneg (fun t _ => hf t)) (Nat.cast_nonneg _)

private theorem average_mono {T : Type} [Fintype T] {f g : T → ℚ} (h : ∀ t, f t ≤ g t) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => h t)) (Nat.cast_nonneg _)

private theorem average_add {T : Type} [Fintype T] (f g : T → ℚ) :
    average (fun t => f t + g t) = average f + average g := by
  simp only [average_eq_sum_div, Finset.sum_add_distrib, add_div]

private theorem average_sum {T ι : Type} [Fintype T] (s : Finset ι) (f : ι → T → ℚ) :
    average (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, average (f i) := by
  simp only [average_eq_sum_div, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem average_list_sum {T ι : Type} [Fintype T] (l : List ι) (f : ι → T → ℚ) :
    average (fun t => (l.map (fun x => f x t)).sum) = (l.map (fun x => average (f x))).sum := by
  induction l with
  | nil => simp [average_eq_sum_div]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [average_add, ih]

private theorem average_coord_marginal {ι B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype B] [Nonempty B] (i₀ : ι) (g : B → ℚ) :
    average (fun f : ι → B => g (f i₀)) = average g := by
  let e : _root_.Equiv (ι → B) (B × ({i : ι // i ≠ i₀} → B)) :=
    { toFun := fun f => (f i₀, fun j => f j.val)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun f => by funext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨b, r⟩ =>
        Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  have h1 : average (fun f : ι → B => g (f i₀)) =
      average (fun p : B × ({i : ι // i ≠ i₀} → B) => g p.1) :=
    average_equiv e (fun p => g p.1)
  rw [h1, average_prod]
  simp only [average_const]

private theorem average_pair_eq {ι B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype B] [Nonempty B] {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    average (fun f : ι → B => indicator (f i₁ = f i₂)) = 1 / (Fintype.card B : ℚ) := by
  let e : _root_.Equiv (ι → B) (B × (B × ({i : ι // i ≠ i₁ ∧ i ≠ i₂} → B))) :=
    { toFun := fun f => (f i₁, f i₂, fun j => f j.val)
      invFun := fun p i =>
        if h1 : i = i₁ then p.1
        else if h2 : i = i₂ then p.2.1
        else p.2.2 ⟨i, h1, h2⟩
      left_inv := fun f => by
        funext i
        by_cases h1 : i = i₁
        · subst h1; simp
        · by_cases h2 : i = i₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨b₁, b₂, r⟩ =>
        Prod.ext (by simp)
          (Prod.ext (by simp [hne.symm]) (funext fun ⟨j, hj1, hj2⟩ => by simp [hj1, hj2])) }
  have h1 : average (fun f : ι → B => indicator (f i₁ = f i₂)) =
      average (fun p : B × (B × ({i : ι // i ≠ i₁ ∧ i ≠ i₂} → B)) => indicator (p.1 = p.2.1)) :=
    average_equiv e (fun p => indicator (p.1 = p.2.1))
  rw [h1, average_prod]
  have hinner : ∀ b₁ : B,
      average (fun q : B × ({i : ι // i ≠ i₁ ∧ i ≠ i₂} → B) => indicator (b₁ = q.1)) =
        1 / (Fintype.card B : ℚ) := by
    intro b₁
    rw [average_prod]
    simp_rw [average_const]
    rw [average_eq_sum_div]
    have hsum : (∑ b₂ : B, indicator (b₁ = b₂)) = 1 := by
      rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ b₁)]
      · simp only [indicator, ↓reduceIte]
      · intro b₂ _ hne2
        simp only [indicator, hne2.symm, ↓reduceIte]
    rw [hsum]
  simp_rw [hinner]
  exact average_const _

private theorem dist_le_iff (a b c : ℚ) :
    distributionDistance a b ≤ c ↔ (a - b ≤ c ∧ b - a ≤ c) := by
  simp [distributionDistance, max_le_iff]

private theorem dist_le_one_of_unit {a b : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : distributionDistance a b ≤ 1 := by
  rw [dist_le_iff]; constructor <;> linarith

private theorem dist_expectation_le {T : Type} (L : Law T) (f g : T → ℚ) :
    distributionDistance (expectation L f) (expectation L g) ≤
      expectation L (fun t => distributionDistance (f t) (g t)) := by
  have haux : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      distributionDistance (listExpect xs f) (listExpect xs g) ≤
        listExpect xs (fun t => distributionDistance (f t) (g t)) := by
    intro xs
    induction xs with
    | nil => intro _; simp [listExpect, distributionDistance]
    | cons z zs ih =>
      intro hnn
      have hz0 : 0 ≤ z.2 := hnn z (by simp)
      have hzs := ih (fun w hw => hnn w (by simp [hw]))
      change distributionDistance (z.2 * f z.1 + listExpect zs f) (z.2 * g z.1 + listExpect zs g) ≤
        z.2 * distributionDistance (f z.1) (g z.1) +
          listExpect zs (fun t => distributionDistance (f t) (g t))
      rw [dist_le_iff] at hzs ⊢
      have h1 : f z.1 - g z.1 ≤ distributionDistance (f z.1) (g z.1) := le_max_left _ _
      have h2 : g z.1 - f z.1 ≤ distributionDistance (f z.1) (g z.1) := le_max_right _ _
      have hm1 : z.2 * (f z.1 - g z.1) ≤ z.2 * distributionDistance (f z.1) (g z.1) :=
        mul_le_mul_of_nonneg_left h1 hz0
      have hm2 : z.2 * (g z.1 - f z.1) ≤ z.2 * distributionDistance (f z.1) (g z.1) :=
        mul_le_mul_of_nonneg_left h2 hz0
      constructor <;> linarith
  exact haux L.weights L.nonnegative

private theorem dist_average_le {T : Type} [Fintype T] [Nonempty T] (f g : T → ℚ) :
    distributionDistance (average f) (average g) ≤
      average (fun t => distributionDistance (f t) (g t)) := by
  rw [← expectation_uniform, ← expectation_uniform, ← expectation_uniform]
  exact dist_expectation_le (uniformLaw T) f g

private theorem expectation_mono {T : Type} (L : Law T) {f g : T → ℚ} (h : ∀ t, f t ≤ g t) :
    expectation L f ≤ expectation L g := by
  have haux : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      listExpect xs f ≤ listExpect xs g := by
    intro xs
    induction xs with
    | nil => intro _; simp [listExpect]
    | cons z zs ih =>
      intro hnn
      change z.2 * f z.1 + listExpect zs f ≤ z.2 * g z.1 + listExpect zs g
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h z.1) (hnn z (by simp)))
        (ih (fun w hw => hnn w (by simp [hw])))
  exact haux L.weights L.nonnegative

private theorem expectation_swap_average {T A : Type} [Fintype A] [Nonempty A]
    (L : Law T) (f : T → A → ℚ) :
    expectation L (fun t => average (fun a => f t a)) =
      average (fun a => expectation L (fun t => f t a)) := by
  have haux : ∀ xs : List (T × ℚ),
      listExpect xs (fun t => average (fun a => f t a)) =
        average (fun a => listExpect xs (fun t => f t a)) := by
    intro xs
    induction xs with
    | nil => simp [listExpect, average_eq_sum_div]
    | cons z zs ih =>
      change z.2 * average (fun a => f z.1 a) + listExpect zs (fun t => average (fun a => f t a)) =
        average (fun a => z.2 * f z.1 a + listExpect zs (fun t => f t a))
      rw [ih, average_add]
      congr 1
      rw [average_eq_sum_div, average_eq_sum_div, mul_div_assoc', Finset.mul_sum]
  exact haux L.weights

private theorem average_indicator_unit {T : Type} [Fintype T] [Nonempty T] (P : T → Prop) :
    0 ≤ average (fun t => indicator (P t)) ∧ average (fun t => indicator (P t)) ≤ 1 := by
  refine ⟨average_nonneg (fun _ => indicator_nonneg _), ?_⟩
  calc average (fun t => indicator (P t))
      ≤ average (fun _ : T => (1 : ℚ)) := average_mono (fun _ => indicator_le_one _)
    _ = 1 := average_const 1

/-! ## 2. Polymorphic Counting Bounds (Abstract `B`, Zero `Fintype` Unfolding) -/

private theorem card_lt_pairs (M : Nat) :
    (Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)).card = Nat.choose M 2 := by
  let S := Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)
  let T := Finset.univ.filter (fun p : Fin M × Fin M => p.2 < p.1)
  let D := Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)
  have hcard_eq : S.card = T.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hdisjST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hdisjD : Disjoint (S ∪ T) D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with hlt | hgt
    · exact ne_of_lt hlt hp2
    · exact ne_of_gt hgt hp2
  have hpart : (S ∪ T) ∪ D = (Finset.univ : Finset (Fin M × Fin M)) := by
    ext ⟨a, b⟩
    simp only [S, T, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdiag : D.card = M := by
    have heq : D = Finset.univ.image (fun i : Fin M => (i, i)) := by
      ext ⟨a, b⟩; simp [D, eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp
  have htot : S.card + T.card + D.card = M * M := by
    rw [← Finset.card_union_of_disjoint hdisjST, ← Finset.card_union_of_disjoint hdisjD, hpart]
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hdiag, ← hcard_eq] at htot
  rw [Nat.choose_two_right]
  have hsub : M * (M - 1) = M * M - M := by
    cases M with
    | zero => simp
    | succ k => simp [Nat.mul_succ, Nat.succ_mul]
  rw [hsub]
  have h2 : 2 * S.card = M * M - M := by omega
  rw [← h2, Nat.mul_div_cancel_left _ (by decide)]

/-- Generic birthday collision bound for `M` independent uniform draws from `B`:
`Pr[¬ Injective f] ≤ Nat.choose M 2 / |B|`. -/
theorem not_injective_average_le (M : Nat) (B : Type) [Fintype B] [Nonempty B] :
    average (fun f : Fin M → B => indicator (¬ Function.Injective f)) ≤
      (Nat.choose M 2 : ℚ) / (Fintype.card B : ℚ) := by
  let pairs := Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)
  have himp : ∀ f : Fin M → B,
      ¬ Function.Injective f → ∃ p ∈ pairs, f p.1 = f p.2 := by
    intro f hni
    unfold Function.Injective at hni
    have hex : ∃ a b : Fin M, f a = f b ∧ a ≠ b := by
      by_contra hall
      apply hni
      intro a b hab
      by_contra hne
      exact hall ⟨a, b, hab, hne⟩
    obtain ⟨a, b, hab, hne⟩ := hex
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), by simp [pairs, hlt], hab⟩
    · exact ⟨(b, a), by simp [pairs, hgt], hab.symm⟩
  calc average (fun f : Fin M → B => indicator (¬ Function.Injective f))
      ≤ average (fun f : Fin M → B => indicator (∃ p ∈ pairs, f p.1 = f p.2)) :=
        average_mono (fun f => indicator_mono (himp f))
    _ ≤ average (fun f : Fin M → B => ∑ p ∈ pairs, indicator (f p.1 = f p.2)) :=
        average_mono (fun f => indicator_exists_finset_le pairs (fun p => f p.1 = f p.2))
    _ = ∑ p ∈ pairs, average (fun f : Fin M → B => indicator (f p.1 = f p.2)) :=
        average_sum pairs _
    _ = ∑ p ∈ pairs, (1 / (Fintype.card B : ℚ)) := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact average_pair_eq (ne_of_lt hlt)
    _ = (Nat.choose M 2 : ℚ) / (Fintype.card B : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_lt_pairs, mul_one_div]

/-- Polymorphic single-slot hit bound for an injective map `g : B → Y`:
`Pr_{s ← Unif(B)}[g s = y] ≤ 1 / |B|`. -/
private theorem single_inj_hit_le {B Y : Type} [Fintype B] [Nonempty B]
    (g : B → Y) (hg : Function.Injective g) (y : Y) :
    average (fun s : B => indicator (g s = y)) ≤ 1 / (Fintype.card B : ℚ) := by
  rw [average_eq_sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases h : ∃ s₀ : B, g s₀ = y
  · obtain ⟨s₀, hs₀⟩ := h
    have hsum : (∑ s : B, indicator (g s = y)) = 1 := by
      rw [Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ s₀)]
      · simp only [indicator, hs₀, ↓reduceIte]
      · intro s _ hne
        have hne' : g s ≠ y := fun heq => hne (hg (heq.trans hs₀.symm))
        simp only [indicator, hne', ↓reduceIte]
    rw [hsum]
  · have hsum : (∑ s : B, indicator (g s = y)) = 0 := by
      refine Finset.sum_eq_zero (fun s _ => ?_)
      have hne : g s ≠ y := fun heq => h ⟨s, heq⟩
      simp only [indicator, hne, ↓reduceIte]
    rw [hsum]; norm_num

/-- Polymorphic multi-slot query-hit bound: for any family of injective maps
`g : Fin n → Fin 8 → B → Y` and any target list `Lcws : List Y`,
`Pr_{seeds : Fin n → Fin 8 → B}[∃ c i, g c i (seeds c i) ∈ Lcws] ≤ |Lcws| * (8 * n) / |B|`. -/
private theorem poly_list_hit_average_le {n : Nat} {B Y : Type} [Fintype B] [Nonempty B]
    (g : Fin n → Fin 8 → B → Y) (hg : ∀ c i, Function.Injective (g c i)) (Lcws : List Y) :
    average (fun seeds : Fin n → Fin 8 → B =>
      indicator (∃ p : Fin n × Fin 8, g p.1 p.2 (seeds p.1 p.2) ∈ Lcws)) ≤
      (Lcws.length : ℚ) * (8 * n : ℚ) / (Fintype.card B : ℚ) := by
  have hslot : ∀ (p : Fin n × Fin 8) (q : Y),
      average (fun seeds : Fin n → Fin 8 → B =>
        indicator (g p.1 p.2 (seeds p.1 p.2) = q)) ≤ 1 / (Fintype.card B : ℚ) := by
    intro p q
    let eCur : _root_.Equiv (Fin n → Fin 8 → B) (Fin n × Fin 8 → B) :=
      (Equiv.curry (Fin n) (Fin 8) B).symm
    have heq : average (fun seeds : Fin n → Fin 8 → B =>
          indicator (g p.1 p.2 (seeds p.1 p.2) = q)) =
        average (fun f : Fin n × Fin 8 → B =>
          indicator (g p.1 p.2 (f p) = q)) :=
      average_equiv eCur (fun f => indicator (g p.1 p.2 (f p) = q))
    rw [heq, average_coord_marginal p (fun s => indicator (g p.1 p.2 s = q))]
    exact single_inj_hit_le (g p.1 p.2) (hg p.1 p.2) q
  have hmem : ∀ (seeds : Fin n → Fin 8 → B),
      (∃ p : Fin n × Fin 8, g p.1 p.2 (seeds p.1 p.2) ∈ Lcws) →
      ∃ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
        ∃ q ∈ Lcws, g p.1 p.2 (seeds p.1 p.2) = q := by
    rintro seeds ⟨p, hp⟩
    exact ⟨p, Finset.mem_univ p, g p.1 p.2 (seeds p.1 p.2), hp, rfl⟩
  calc average (fun seeds : Fin n → Fin 8 → B =>
        indicator (∃ p : Fin n × Fin 8, g p.1 p.2 (seeds p.1 p.2) ∈ Lcws))
      ≤ average (fun seeds : Fin n → Fin 8 → B =>
          indicator (∃ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
            ∃ q ∈ Lcws, g p.1 p.2 (seeds p.1 p.2) = q)) :=
        average_mono (fun seeds => indicator_mono (hmem seeds))
    _ ≤ average (fun seeds : Fin n → Fin 8 → B =>
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
            indicator (∃ q ∈ Lcws, g p.1 p.2 (seeds p.1 p.2) = q)) :=
        average_mono (fun seeds => indicator_exists_finset_le _ _)
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
          average (fun seeds : Fin n → Fin 8 → B =>
            indicator (∃ q ∈ Lcws, g p.1 p.2 (seeds p.1 p.2) = q)) :=
        average_sum _ _
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
          average (fun seeds : Fin n → Fin 8 → B =>
            (Lcws.map (fun q => indicator (g p.1 p.2 (seeds p.1 p.2) = q))).sum) :=
        Finset.sum_le_sum (fun p _ => average_mono (fun seeds => indicator_exists_list_le Lcws _))
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
          (Lcws.map (fun q => average (fun seeds : Fin n → Fin 8 → B =>
            indicator (g p.1 p.2 (seeds p.1 p.2) = q)))).sum := by
        refine Finset.sum_congr rfl (fun p _ => average_list_sum Lcws _)
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
          (Lcws.length : ℚ) * (1 / (Fintype.card B : ℚ)) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        have hlist : ∀ l : List Y,
            (l.map (fun q => average (fun seeds : Fin n → Fin 8 → B =>
              indicator (g p.1 p.2 (seeds p.1 p.2) = q)))).sum ≤
            (l.length : ℚ) * (1 / (Fintype.card B : ℚ)) := by
          intro l
          induction l with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith [hslot p q]
        exact hlist Lcws
    _ = (Lcws.length : ℚ) * (8 * n : ℚ) / (Fintype.card B : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Polymorphic intra-call duplicate-key bound:
`Pr_{K : Fin n → Fin 8 → B}[∃ c : Fin n, ¬ Injective (K c)] ≤ 28 * n / |B|`. -/
private theorem poly_dup_keys_average_le (n : Nat) (B : Type) [Fintype B] [Nonempty B] :
    average (fun K : Fin n → Fin 8 → B =>
      indicator (∃ c : Fin n, ¬ Function.Injective (K c))) ≤
      (28 * n : ℚ) / (Fintype.card B : ℚ) := by
  have himp : ∀ K : Fin n → Fin 8 → B,
      (∃ c : Fin n, ¬ Function.Injective (K c)) →
      ∃ c ∈ (Finset.univ : Finset (Fin n)), ¬ Function.Injective (K c) := by
    rintro K ⟨c, hc⟩; exact ⟨c, Finset.mem_univ c, hc⟩
  calc average (fun K : Fin n → Fin 8 → B =>
        indicator (∃ c : Fin n, ¬ Function.Injective (K c)))
      ≤ average (fun K : Fin n → Fin 8 → B =>
          indicator (∃ c ∈ (Finset.univ : Finset (Fin n)), ¬ Function.Injective (K c))) :=
        average_mono (fun K => indicator_mono (himp K))
    _ ≤ average (fun K : Fin n → Fin 8 → B =>
          ∑ c ∈ (Finset.univ : Finset (Fin n)), indicator (¬ Function.Injective (K c))) :=
        average_mono (fun K => indicator_exists_finset_le _ _)
    _ = ∑ c : Fin n, average (fun K : Fin n → Fin 8 → B => indicator (¬ Function.Injective (K c))) :=
        average_sum Finset.univ _
    _ = ∑ _c : Fin n, average (fun k : Fin 8 → B => indicator (¬ Function.Injective k)) := by
        refine Finset.sum_congr rfl (fun c _ =>
          average_coord_marginal c (fun k : Fin 8 → B => indicator (¬ Function.Injective k)))
    _ ≤ ∑ _c : Fin n, ((Nat.choose 8 2 : ℚ) / (Fintype.card B : ℚ)) :=
        Finset.sum_le_sum (fun _ _ => not_injective_average_le 8 B)
    _ = (28 * n : ℚ) / (Fintype.card B : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h28 : (Nat.choose 8 2 : ℚ) = 28 := by decide
        rw [h28]; ring

/-! ## 3. `upload.rs` Random-Oracle Law and Ideal Uniform-Key Law -/

/-- Extend a finite oracle table on `D` with `outside` outside `D`. -/
def extendTable (D : Finset Bytes) (outside : Bytes → State) (table : ↥D → State) : Bytes → State :=
  fun q => if hq : q ∈ D then table ⟨q, hq⟩ else outside q

/-- The finite set of all `≤ 8 * n` `create_with_seed` oracle inputs drawn across `n` calls. -/
def cwsSet {n : Nat} (base program : Fin n → State)
    (seeds : Fin n → Fin 8 → Seed32) : Finset Bytes :=
  Finset.univ.image (fun p : Fin n × Fin 8 => cwsAddr (base p.1) (seeds p.1 p.2) (program p.1))

/-- Random oracle law uniform on `D ∪ cwsSet base program seeds`, equal to `outside` elsewhere. -/
def uploadOracleLaw {n : Nat} (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State) (seeds : Fin n → Fin 8 → Seed32) :
    Law (Bytes → State) :=
  push (uniformLaw (↥(D ∪ cwsSet base program seeds) → State))
    (extendTable (D ∪ cwsSet base program seeds) outside)

/-- The `8 * n` nonce keys derived by `upload.rs:62`: `key_{c,i} = H(base_c || seed_{c,i} || program_c)`. -/
def uploadKeys {n : Nat} (H : Bytes → State) (base program : Fin n → State)
    (seeds : Fin n → Fin 8 → Seed32) : Fin n → Fin 8 → State :=
  fun c i => H (cwsAddr (base c) (seeds c i) (program c))

/-- Real `upload.rs` joint distribution over `(oracle H, 8n nonce keys, auxiliary coins)`. -/
def uploadRealLaw {n : Nat} {Aux : Type} (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State) (auxLaw : Law Aux) :
    Law ((Bytes → State) × (Fin n → Fin 8 → State) × Aux) :=
  bind (uniformLaw (Fin n → Fin 8 → Seed32)) (fun seeds =>
    bind (uploadOracleLaw D outside base program seeds) (fun H =>
      push auxLaw (fun aux => (H, uploadKeys H base program seeds, aux))))

/-- Ideal independent uniform 256-bit nonce-key joint distribution over `(oracle H, 8n keys, aux)`. -/
def uploadIdealLaw {n : Nat} {Aux : Type} (D : Finset Bytes) (outside : Bytes → State)
    (auxLaw : Law Aux) :
    Law ((Bytes → State) × (Fin n → Fin 8 → State) × Aux) :=
  bind (uniformLaw (↥D → State)) (fun table =>
    bind (uniformLaw (Fin n → Fin 8 → State)) (fun K =>
      push auxLaw (fun aux => (extendTable D outside table, K, aux))))

/-- All `8 * n` seeds drawn across the `n` calls are pairwise distinct. -/
def SeedsDistinct {n : Nat} (seeds : Fin n → Fin 8 → Seed32) : Prop :=
  Function.Injective (fun p : Fin n × Fin 8 => seeds p.1 p.2)

theorem cwsAddr_injective_of_seedsDistinct {n : Nat} (base program : Fin n → State)
    {seeds : Fin n → Fin 8 → Seed32} (hd : SeedsDistinct seeds) :
    Function.Injective (fun p : Fin n × Fin 8 => cwsAddr (base p.1) (seeds p.1 p.2) (program p.1)) := by
  intro p₁ p₂ h
  have hs : seeds p₁.1 p₁.2 = seeds p₂.1 p₂.2 := (cwsAddr_injective h).2.1
  exact hd hs

/-- Patch oracle `H` at every `create_with_seed` address `cwsAddr (base c) (seeds c i) (program c)`
to return `K c i`. -/
def patchOracle {n : Nat} (base program : Fin n → State)
    (seeds : Fin n → Fin 8 → Seed32) (K : Fin n → Fin 8 → State)
    (H : Bytes → State) (q : Bytes) : State :=
  if h : ∃ p : Fin n × Fin 8, q = cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) then
    K h.choose.1 h.choose.2
  else H q

theorem patchOracle_at_cws {n : Nat} (base program : Fin n → State)
    {seeds : Fin n → Fin 8 → Seed32} (hd : SeedsDistinct seeds)
    (K : Fin n → Fin 8 → State) (H : Bytes → State) (c : Fin n) (i : Fin 8) :
    patchOracle base program seeds K H (cwsAddr (base c) (seeds c i) (program c)) = K c i := by
  have hex : ∃ p : Fin n × Fin 8,
      cwsAddr (base c) (seeds c i) (program c) = cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) :=
    ⟨(c, i), rfl⟩
  simp only [patchOracle, hex, ↓reduceDIte]
  have heq : hex.choose = (c, i) :=
    cwsAddr_injective_of_seedsDistinct base program hd hex.choose_spec.symm
  simp [heq]

theorem patchOracle_uploadKeys {n : Nat} (base program : Fin n → State)
    {seeds : Fin n → Fin 8 → Seed32} (hd : SeedsDistinct seeds)
    (K : Fin n → Fin 8 → State) (H : Bytes → State) :
    uploadKeys (patchOracle base program seeds K H) base program seeds = K := by
  funext c i
  exact patchOracle_at_cws base program hd K H c i

theorem patchOracle_eq_of_not_mem {n : Nat} (base program : Fin n → State)
    (seeds : Fin n → Fin 8 → Seed32) (K : Fin n → Fin 8 → State)
    (H : Bytes → State) {q : Bytes} (hq : q ∉ cwsSet base program seeds) :
    patchOracle base program seeds K H q = H q := by
  have hno : ¬ ∃ p : Fin n × Fin 8, q = cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) := by
    rintro ⟨p, rfl⟩
    exact hq (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  simp only [patchOracle, hno, ↓reduceDIte]

/-! ## 4. Exact Distributional Identity When `SeedsDistinct seeds` -/

/-- When all `8 * n` seeds are pairwise distinct, sampling `H ← uploadOracleLaw D outside base program seeds`
produces the EXACT same distribution on `Bytes → State` as sampling `table ← Unif(D → State)` and
`K ← Unif(Fin n → Fin 8 → State)` independently and forming
`patchOracle base program seeds K (extendTable D outside table)`. -/
theorem uploadOracleLaw_eq_patchOracle {n : Nat} (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State) {seeds : Fin n → Fin 8 → Seed32} (hd : SeedsDistinct seeds)
    (f : (Bytes → State) → ℚ) :
    expectation (uploadOracleLaw D outside base program seeds) f =
      average (fun table : ↥D → State =>
        average (fun K : Fin n → Fin 8 → State =>
          f (patchOracle base program seeds K (extendTable D outside table)))) := by
  set S := cwsSet base program seeds
  set D' := D ∪ S
  set Dkeep := D \ S
  set Ddrop := D ∩ S
  let eD : _root_.Equiv (↥D → State) ((↥Dkeep → State) × (↥Ddrop → State)) :=
    { toFun := fun t =>
        (fun q => t ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩,
         fun q => t ⟨q.val, (Finset.mem_inter.mp q.property).1⟩)
      invFun := fun p q =>
        if hS : q.val ∈ S then p.2 ⟨q.val, Finset.mem_inter.mpr ⟨q.property, hS⟩⟩
        else p.1 ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property, hS⟩⟩
      left_inv := fun t => by
        funext ⟨q, hq⟩
        by_cases hS : q ∈ S <;> simp [hS]
      right_inv := fun ⟨tk, td⟩ =>
        Prod.ext
          (funext fun ⟨q, hq⟩ => by
            have hnot : q ∉ S := (Finset.mem_sdiff.mp hq).2
            simp [hnot])
          (funext fun ⟨q, hq⟩ => by
            have hmem : q ∈ S := (Finset.mem_inter.mp hq).2
            simp [hmem]) }
  let eD' : _root_.Equiv (↥D' → State) ((↥Dkeep → State) × (Fin n → Fin 8 → State)) :=
    { toFun := fun t =>
        (fun q => t ⟨q.val, Finset.mem_union_left S (Finset.mem_sdiff.mp q.property).1⟩,
         fun c i => t ⟨cwsAddr (base c) (seeds c i) (program c),
           Finset.mem_union_right D (Finset.mem_image.mpr ⟨(c, i), Finset.mem_univ _, rfl⟩)⟩)
      invFun := fun p q =>
        if hex : ∃ idx : Fin n × Fin 8,
            q.val = cwsAddr (base idx.1) (seeds idx.1 idx.2) (program idx.1) then
          p.2 hex.choose.1 hex.choose.2
        else
          p.1 ⟨q.val, Finset.mem_sdiff.mpr ⟨by
            rcases Finset.mem_union.mp q.property with hqD | hqS
            · exact hqD
            · exfalso
              obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hqS
              exact hex ⟨idx, hidx.symm⟩,
            fun hqS => by
              obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hqS
              exact hex ⟨idx, hidx.symm⟩⟩⟩
      left_inv := fun t => by
        funext ⟨q, hq⟩
        by_cases hex : ∃ idx : Fin n × Fin 8,
            q = cwsAddr (base idx.1) (seeds idx.1 idx.2) (program idx.1)
        · simp only [hex, ↓reduceDIte]
          congr 1
          exact Subtype.ext hex.choose_spec.symm
        · simp only [hex, ↓reduceDIte]
      right_inv := fun ⟨tk, K⟩ =>
        Prod.ext
          (funext fun q => by
            have hnot : ¬ ∃ idx : Fin n × Fin 8,
                q.val = cwsAddr (base idx.1) (seeds idx.1 idx.2) (program idx.1) := by
              rintro ⟨idx, hidx⟩
              exact (Finset.mem_sdiff.mp q.property).2
                (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx.symm⟩)
            simp only [hnot, ↓reduceDIte])
          (funext fun c => funext fun i => by
            have hex : ∃ idx : Fin n × Fin 8,
                cwsAddr (base c) (seeds c i) (program c) =
                  cwsAddr (base idx.1) (seeds idx.1 idx.2) (program idx.1) := ⟨(c, i), rfl⟩
            simp only [hex, ↓reduceDIte]
            have hEq : hex.choose = (c, i) :=
              cwsAddr_injective_of_seedsDistinct base program hd hex.choose_spec.symm
            simp [hEq]) }
  have hpt : ∀ (tk : ↥Dkeep → State) (td : ↥Ddrop → State) (K : Fin n → Fin 8 → State),
      patchOracle base program seeds K (extendTable D outside (eD.symm (tk, td))) =
        extendTable D' outside (eD'.symm (tk, K)) := by
    intro tk td K
    funext q
    by_cases hex : ∃ idx : Fin n × Fin 8,
        q = cwsAddr (base idx.1) (seeds idx.1 idx.2) (program idx.1)
    · have hqS : q ∈ S := by
        obtain ⟨idx, hidx⟩ := hex
        exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx.symm⟩
      have hqD' : q ∈ D' := Finset.mem_union_right D hqS
      simp only [patchOracle, extendTable, hex, hqD', ↓reduceDIte, eD', Equiv.coe_fn_symm_mk]
    · have hqNotS : q ∉ S := by
        intro hqS
        obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hqS
        exact hex ⟨idx, hidx.symm⟩
      by_cases hqD : q ∈ D
      · have hqD' : q ∈ D' := Finset.mem_union_left S hqD
        simp only [patchOracle, extendTable, hex, hqD, hqD', hqNotS, ↓reduceDIte,
          eD, eD', Equiv.coe_fn_symm_mk]
      · have hqNotD' : q ∉ D' := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hqD h1
          · exact hqNotS h2
        simp only [patchOracle, extendTable, hex, hqD, hqNotD', ↓reduceDIte]
  rw [uploadOracleLaw, expectation_push, expectation_uniform]
  have hLHS : average (fun t : ↥D' → State => f (extendTable D' outside t)) =
      average (fun tk : ↥Dkeep → State =>
        average (fun K : Fin n → Fin 8 → State =>
          f (extendTable D' outside (eD'.symm (tk, K))))) := by
    rw [← average_equiv eD'.symm (fun t => f (extendTable D' outside t)), average_prod]
  have hRHS : average (fun table : ↥D → State =>
        average (fun K : Fin n → Fin 8 → State =>
          f (patchOracle base program seeds K (extendTable D outside table)))) =
      average (fun tk : ↥Dkeep → State =>
        average (fun K : Fin n → Fin 8 → State =>
          f (extendTable D' outside (eD'.symm (tk, K))))) := by
    rw [← average_equiv eD.symm (fun table =>
      average (fun K => f (patchOracle base program seeds K (extendTable D outside table))))]
    rw [average_prod]
    congr 1; funext tk
    have hconst : ∀ td : ↥Ddrop → State,
        average (fun K : Fin n → Fin 8 → State =>
          f (patchOracle base program seeds K (extendTable D outside (eD.symm (tk, td))))) =
        average (fun K : Fin n → Fin 8 → State =>
          f (extendTable D' outside (eD'.symm (tk, K)))) := by
      intro td
      congr 1; funext K; rw [hpt tk td K]
    simp_rw [hconst]
    exact average_const _
  rw [hLHS, hRHS]

/-! ## 5. Instantiated `Seed32` and `State` Bounds -/

/-- Seed collision bound across all `8 * n` slots (intra- and cross-call):
`Pr_{seeds}[¬ SeedsDistinct seeds] ≤ Nat.choose (8 * n) 2 / 2^192`. -/
theorem not_seedsDistinct_average_le (n : Nat) :
    average (fun seeds : Fin n → Fin 8 → Seed32 => indicator (¬ SeedsDistinct seeds)) ≤
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 := by
  let eIdx : _root_.Equiv (Fin (8 * n)) (Fin n × Fin 8) :=
    ((Equiv.prodComm (Fin n) (Fin 8)).trans finProdFinEquiv).symm
  let eFun : _root_.Equiv (Fin n → Fin 8 → Seed32) (Fin (8 * n) → Seed32) :=
    (Equiv.curry (Fin n) (Fin 8) Seed32).symm.trans (Equiv.arrowCongr eIdx.symm (Equiv.refl Seed32))
  have hiff : ∀ seeds : Fin n → Fin 8 → Seed32,
      SeedsDistinct seeds ↔ Function.Injective (eFun seeds) := by
    intro seeds
    constructor
    · intro h a b hab
      exact eIdx.injective (h (by simpa [eFun, Function.uncurry] using hab))
    · intro h p₁ p₂ hp
      have h' : eFun seeds (eIdx.symm p₁) = eFun seeds (eIdx.symm p₂) := by
        simpa [eFun, Function.uncurry] using hp
      exact eIdx.symm.injective (h h')
  have heq : average (fun seeds : Fin n → Fin 8 → Seed32 => indicator (¬ SeedsDistinct seeds)) =
      average (fun f : Fin (8 * n) → Seed32 => indicator (¬ Function.Injective f)) := by
    have h1 : (fun seeds : Fin n → Fin 8 → Seed32 => indicator (¬ SeedsDistinct seeds)) =
        (fun seeds => indicator (¬ Function.Injective (eFun seeds))) := by
      funext seeds; simp only [hiff]
    rw [h1]
    exact average_equiv eFun (fun f => indicator (¬ Function.Injective f))
  rw [heq, ← seed32_card_rat]
  exact not_injective_average_le (8 * n) Seed32

/-- Multi-query `create_with_seed` hitting bound:
`Pr_{seeds}[∃ c i, cwsAddr (base c) (seeds c i) (program c) ∈ L]`
`≤ |(L.filter IsCwsInput)| * (8 * n) / 2^192`. -/
theorem cws_list_hit_average_le {n : Nat} (base program : Fin n → State) (L : List Bytes) :
    average (fun seeds : Fin n → Fin 8 → Seed32 =>
      indicator (∃ p : Fin n × Fin 8, cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈ L)) ≤
      ((L.filter (fun q => decide (IsCwsInput q))).length : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := by
  let Lcws := L.filter (fun q => decide (IsCwsInput q))
  have hmono : ∀ seeds : Fin n → Fin 8 → Seed32,
      indicator (∃ p : Fin n × Fin 8, cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈ L) ≤
      indicator (∃ p : Fin n × Fin 8, cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈ Lcws) := by
    intro seeds
    refine indicator_mono ?_
    rintro ⟨p, hp⟩
    exact ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (isCwsInput_of_cwsAddr _ _ _)⟩⟩
  refine (average_mono hmono).trans ?_
  rw [← seed32_card_rat]
  exact poly_list_hit_average_le (fun c _ s => cwsAddr (base c) s (program c))
    (fun c _ s₁ s₂ h => (cwsAddr_injective h).2.1) Lcws

/-- Intra-call duplicate-key refusal probability under independent uniform 256-bit keys:
`Pr_{K}[∃ c : Fin n, ¬ Injective (K c)] ≤ 28 * n / 2^256`. -/
theorem dup_keys_average_le (n : Nat) :
    average (fun K : Fin n → Fin 8 → State =>
      indicator (∃ c : Fin n, ¬ Function.Injective (K c))) ≤
      (28 * n : ℚ) / (2 : ℚ) ^ 256 := by
  rw [← state_card_rat]
  exact poly_dup_keys_average_le n State

/-! ## 6. Main ROM Game-Hop Theorem -/

/-- **ROM Game-Hop Lemma (`upload.rs:46-77` → Independent Uniform 256-bit Keys)**:
For any `n` honest calls, any finite oracle carrier `D`, any `outside : Bytes → State`, any
per-call `base, program : Fin n → State`, any independent auxiliary randomness `auxLaw`, any real
and ideal campaign evaluations `F_real`, `F_ideal`, and any oracle query trace `Q` such that:
1. `hdup`: `F_real` and `F_ideal` agree whenever all `n` calls have pairwise-distinct 8-key tuples
   (so `upload.rs:64-66` duplicate-key rejection is the sole divergence between `F_real` and `F_ideal`),
2. `htrace`: `F_ideal H₁ K aux = F_ideal H₂ K aux` whenever `H₁` and `H₂` agree on `Q H₁ K aux`,
3. `hbudget`: at most `Q_cws` queries in `Q H K aux` have `create_with_seed` form (`IsCwsInput`),

replacing `key_{c, i} := H (cwsAddr (base c) (seeds c i) (program c))` + duplicate-key refusal by
independent uniform 256-bit keys `K` changes any event's probability by at most:
`(Q_cws : ℚ) * (8 * n : ℚ) / 2^192 + (Nat.choose (8 * n) 2 : ℚ) / 2^192 + (28 * n : ℚ) / 2^256`. -/
theorem rom_upload_keys_game_hop
    {n : Nat} {Aux α : Type}
    (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State)
    (auxLaw : Law Aux)
    (F_real F_ideal : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → α)
    (Q : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → List Bytes)
    (Q_cws : Nat)
    (hdup : ∀ H K aux, (∀ c : Fin n, Function.Injective (K c)) →
      F_real H K aux = F_ideal H K aux)
    (htrace : ∀ H₁ H₂ K aux, (∀ q ∈ Q H₁ K aux, H₁ q = H₂ q) →
      F_ideal H₁ K aux = F_ideal H₂ K aux)
    (hbudget : ∀ H K aux, ((Q H K aux).filter (fun q => decide (IsCwsInput q))).length ≤ Q_cws)
    (test : α → Prop) :
    distributionDistance
      ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real x.1 x.2.1 x.2.2)))
      ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal x.1 x.2.1 x.2.2))) ≤
      (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 +
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
      (28 * n : ℚ) / (2 : ℚ) ^ 256 := by
  have hReal : (uploadRealLaw D outside base program auxLaw).mass
        (fun x => test (F_real x.1 x.2.1 x.2.2)) =
      expectation auxLaw (fun aux =>
        average (fun seeds : Fin n → Fin 8 → Seed32 =>
          expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))))) := by
    rw [mass_expectation, uploadRealLaw, expectation_bind, expectation_uniform]
    simp_rw [expectation_bind, expectation_push]
    rw [expectation_swap_average]
    congr 1; funext seeds
    simp_rw [uploadOracleLaw, expectation_push, expectation_uniform]
    exact (expectation_swap_average auxLaw _).symm
  have hIdeal : (uploadIdealLaw D outside auxLaw).mass
        (fun x => test (F_ideal x.1 x.2.1 x.2.2)) =
      expectation auxLaw (fun aux =>
        average (fun table : ↥D → State =>
          average (fun K : Fin n → Fin 8 → State =>
            indicator (test (F_ideal (extendTable D outside table) K aux))))) := by
    rw [mass_expectation, uploadIdealLaw, expectation_bind, expectation_uniform]
    simp_rw [expectation_bind, expectation_uniform, expectation_push]
    rw [expectation_swap_average]
    congr 1; funext table
    exact (expectation_swap_average auxLaw _).symm
  rw [hReal, hIdeal]
  have hper_aux : ∀ aux : Aux,
      distributionDistance
        (average (fun seeds : Fin n → Fin 8 → Seed32 =>
          expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux)))))
        (average (fun table : ↥D → State =>
          average (fun K : Fin n → Fin 8 → State =>
            indicator (test (F_ideal (extendTable D outside table) K aux))))) ≤
        (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 +
        (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
        (28 * n : ℚ) / (2 : ℚ) ^ 256 := by
    intro aux
    let pIdeal : ℚ := average (fun table : ↥D → State =>
      average (fun K : Fin n → Fin 8 → State =>
        indicator (test (F_ideal (extendTable D outside table) K aux))))
    have hpIdeal_eq : pIdeal = average (fun _seeds : Fin n → Fin 8 → Seed32 => pIdeal) :=
      (average_const pIdeal).symm
    have hper_seed : ∀ seeds : Fin n → Fin 8 → Seed32,
        distributionDistance
          (expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))))
          pIdeal ≤
          indicator (¬ SeedsDistinct seeds) +
          average (fun table : ↥D → State =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux))) +
          average (fun K : Fin n → Fin 8 → State =>
            indicator (∃ c : Fin n, ¬ Function.Injective (K c))) := by
      intro seeds
      by_cases hd : SeedsDistinct seeds
      · rw [uploadOracleLaw_eq_patchOracle D outside base program hd]
        simp_rw [patchOracle_uploadKeys base program hd]
        have hstep1 :
            distributionDistance
              (average (fun table : ↥D → State =>
                average (fun K : Fin n → Fin 8 → State =>
                  indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))))
              pIdeal ≤
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                distributionDistance
                  (indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))
                  (indicator (test (F_ideal (extendTable D outside table) K aux))))) := by
          refine (dist_average_le _ _).trans ?_
          exact average_mono (fun table => dist_average_le _ _)
        have hstep2 : ∀ (table : ↥D → State) (K : Fin n → Fin 8 → State),
            distributionDistance
              (indicator (test (F_real (patchOracle base program seeds K
                (extendTable D outside table)) K aux)))
              (indicator (test (F_ideal (extendTable D outside table) K aux))) ≤
            indicator (∃ p : Fin n × Fin 8,
              cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                Q (extendTable D outside table) K aux) +
            indicator (∃ c : Fin n, ¬ Function.Injective (K c)) := by
          intro table K
          let P_hit : Prop := ∃ p : Fin n × Fin 8,
            cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
              Q (extendTable D outside table) K aux
          let P_dk : Prop := ∃ c : Fin n, ¬ Function.Injective (K c)
          change _ ≤ indicator P_hit + indicator P_dk
          by_cases hhit : P_hit
          · have h1 : distributionDistance
                (indicator (test (F_real (patchOracle base program seeds K
                  (extendTable D outside table)) K aux)))
                (indicator (test (F_ideal (extendTable D outside table) K aux))) ≤ 1 :=
              dist_le_one_of_unit (indicator_nonneg _) (indicator_le_one _)
                (indicator_nonneg _) (indicator_le_one _)
            have h2 : indicator P_hit = 1 := by simp only [indicator, hhit, ↓reduceIte]
            linarith [indicator_nonneg P_dk]
          · by_cases hdk : P_dk
            · have h1 : distributionDistance
                  (indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))
                  (indicator (test (F_ideal (extendTable D outside table) K aux))) ≤ 1 :=
                dist_le_one_of_unit (indicator_nonneg _) (indicator_le_one _)
                  (indicator_nonneg _) (indicator_le_one _)
              have h2 : indicator P_dk = 1 := by simp only [indicator, hdk, ↓reduceIte]
              linarith [indicator_nonneg P_hit]
            · have hall_inj : ∀ c : Fin n, Function.Injective (K c) := by
                intro c; by_contra hni; exact hdk ⟨c, hni⟩
              have hagree : ∀ q ∈ Q (extendTable D outside table) K aux,
                  extendTable D outside table q =
                    patchOracle base program seeds K (extendTable D outside table) q := by
                intro q hq
                have hnot : q ∉ cwsSet base program seeds := by
                  intro hmem
                  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
                  exact hhit ⟨p, hp.symm ▸ hq⟩
                exact (patchOracle_eq_of_not_mem base program seeds K _ hnot).symm
              have heqF :
                  F_real (patchOracle base program seeds K (extendTable D outside table)) K aux =
                    F_ideal (extendTable D outside table) K aux := by
                rw [hdup _ K aux hall_inj]
                exact (htrace _ _ K aux hagree).symm
              rw [heqF]
              simp only [distributionDistance, sub_self, max_self]
              linarith [indicator_nonneg P_hit, indicator_nonneg P_dk]
        have hstep3 :
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux) +
                indicator (∃ c : Fin n, ¬ Function.Injective (K c)))) =
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux))) +
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ c : Fin n, ¬ Function.Injective (K c))) := by
          simp_rw [average_add]
          rw [average_const]
        have hcomb :
            distributionDistance
              (average (fun table : ↥D → State =>
                average (fun K : Fin n → Fin 8 → State =>
                  indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))))
              pIdeal ≤
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux))) +
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ c : Fin n, ¬ Function.Injective (K c))) := by
          refine hstep1.trans ?_
          rw [← hstep3]
          exact average_mono (fun table => average_mono (fun K => hstep2 table K))
        have hnd : indicator (¬ SeedsDistinct seeds) = 0 := by
          simp only [indicator, hd, not_true_eq_false, ↓reduceIte]
        linarith
      · have hL0 : 0 ≤ expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))) := by
          rw [uploadOracleLaw, expectation_push, expectation_uniform]
          exact average_nonneg (fun _ => indicator_nonneg _)
        have hL1 : expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))) ≤ 1 := by
          rw [uploadOracleLaw, expectation_push, expectation_uniform]
          exact (average_indicator_unit _).2
        have hR0 : 0 ≤ pIdeal :=
          average_nonneg (fun _ => average_nonneg (fun _ => indicator_nonneg _))
        have hR1 : pIdeal ≤ 1 := by
          calc pIdeal
              ≤ average (fun _ : ↥D → State => (1 : ℚ)) :=
                average_mono (fun _ => (average_indicator_unit _).2)
            _ = 1 := average_const 1
        have h1 : distributionDistance _ pIdeal ≤ 1 := dist_le_one_of_unit hL0 hL1 hR0 hR1
        have hnd : indicator (¬ SeedsDistinct seeds) = 1 := by
          simp only [indicator, hd, not_false_eq_true, ↓reduceIte]
        have hnn1 : 0 ≤ average (fun table : ↥D → State =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux))) :=
          average_nonneg (fun _ => average_nonneg (fun _ => indicator_nonneg _))
        have hnn2 : 0 ≤ average (fun K : Fin n → Fin 8 → State =>
            indicator (∃ c : Fin n, ¬ Function.Injective (K c))) :=
          average_nonneg (fun _ => indicator_nonneg _)
        linarith
    have hhit_avg :
        average (fun seeds : Fin n → Fin 8 → Seed32 =>
          average (fun table : ↥D → State =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux)))) ≤
        (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := by
      rw [average_comm]
      have hinner : ∀ table : ↥D → State,
          average (fun seeds : Fin n → Fin 8 → Seed32 =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux))) ≤
          (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := by
        intro table
        rw [average_comm]
        calc average (fun K : Fin n → Fin 8 → State =>
              average (fun seeds : Fin n → Fin 8 → Seed32 =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux)))
            ≤ average (fun _K : Fin n → Fin 8 → State =>
                (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192) := by
              refine average_mono (fun K => ?_)
              refine (cws_list_hit_average_le base program (Q (extendTable D outside table) K aux)).trans ?_
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hbudget (extendTable D outside table) K aux
          _ = (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := average_const _
      calc average (fun table : ↥D → State => _)
          ≤ average (fun _table : ↥D → State => (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192) :=
            average_mono hinner
        _ = (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := average_const _
    have hmain :
        distributionDistance
          (average (fun seeds : Fin n → Fin 8 → Seed32 =>
            expectation (uploadOracleLaw D outside base program seeds) (fun H =>
              indicator (test (F_real H (uploadKeys H base program seeds) aux)))))
          pIdeal ≤
        average (fun seeds : Fin n → Fin 8 → Seed32 => indicator (¬ SeedsDistinct seeds)) +
        average (fun seeds : Fin n → Fin 8 → Seed32 =>
          average (fun table : ↥D → State =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux)))) +
        average (fun K : Fin n → Fin 8 → State =>
          indicator (∃ c : Fin n, ¬ Function.Injective (K c))) := by
      conv_lhs => rw [hpIdeal_eq]
      refine (dist_average_le _ _).trans ?_
      refine (average_mono hper_seed).trans ?_
      rw [average_add, average_add, average_const]
    linarith [hmain, not_seedsDistinct_average_le n, hhit_avg, dup_keys_average_le n]
  calc distributionDistance
        (expectation auxLaw _) (expectation auxLaw _)
      ≤ expectation auxLaw (fun aux => distributionDistance _ _) := dist_expectation_le auxLaw _ _
    _ ≤ expectation auxLaw (fun _aux =>
          (Q_cws : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 +
          (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
          (28 * n : ℚ) / (2 : ℚ) ^ 256) := expectation_mono auxLaw hper_aux
    _ = _ := expectation_const auxLaw _

/-- Corollary using total oracle query budget `Q_tot` (since `(L.filter _).length ≤ L.length`). -/
theorem rom_upload_keys_game_hop_total
    {n : Nat} {Aux α : Type}
    (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State)
    (auxLaw : Law Aux)
    (F_real F_ideal : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → α)
    (Q : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → List Bytes)
    (Q_tot : Nat)
    (hdup : ∀ H K aux, (∀ c : Fin n, Function.Injective (K c)) →
      F_real H K aux = F_ideal H K aux)
    (htrace : ∀ H₁ H₂ K aux, (∀ q ∈ Q H₁ K aux, H₁ q = H₂ q) →
      F_ideal H₁ K aux = F_ideal H₂ K aux)
    (hbudget : ∀ H K aux, (Q H K aux).length ≤ Q_tot)
    (test : α → Prop) :
    distributionDistance
      ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real x.1 x.2.1 x.2.2)))
      ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal x.1 x.2.1 x.2.2))) ≤
      (Q_tot : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 +
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
      (28 * n : ℚ) / (2 : ℚ) ^ 256 :=
  rom_upload_keys_game_hop D outside base program auxLaw F_real F_ideal Q Q_tot hdup htrace
    (fun H K aux => (List.length_filter_le _ _).trans (hbudget H K aux)) test

#print axioms uploadOracleLaw_eq_patchOracle
#print axioms not_seedsDistinct_average_le
#print axioms cws_list_hit_average_le
#print axioms dup_keys_average_le
#print axioms rom_upload_keys_game_hop
#print axioms rom_upload_keys_game_hop_total

end PTOP.R2L.FixKeys
end
