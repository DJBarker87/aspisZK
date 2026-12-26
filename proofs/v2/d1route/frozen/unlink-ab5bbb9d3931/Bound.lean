import unlink.Rows

/-!
# Multi-Account and Single-Key D1 Unlinkability Campaign Bound

Proves:
1. `totalRun`: every permutation `π` and account-key tuple `b : AccountKey a`
   admits a consistent run `(v, mv, h)` for any UTXO-valid `Plan c`.
2. `minorisePlan`: real-world acceptance probability of any event `E` is at
   least `(1 - R / p^6)` times its ideal-world probability, handling the
   transcript-dependent active `mid` count `|Canon r v| ≤ n` via exact
   cancellation of `|Visible|^{|Canon|}` against `|W|^{|ActIdx|}`.
3. `matching`: for any `a ≥ 1` accounts and any two UTXO-valid plans `P, Q : Plan c`
   under budget `t < 2^128`,
     `|accept P E - accept Q E| ≤ multiAccountLoss a n t = (2 (a + 5n) t + 1) / p^6`.
4. `singleKeyMatching`: specialisation to `a = 1` (the real V2 single-key
   wallet reusing one static `nk` and `owner_key` across all deposits and
   change notes):
     `|accept P E - accept Q E| ≤ singleKeyLoss n t = ((10n + 2) t + 1) / p^6`
   with **zero** `1 / p^4` prefix-collision penalty.
-/

noncomputable section
namespace V2Model.FG.Unlink
open V2.Sound Chain Capacity Finset
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

/-! ## 1. Polymorphic Variable-Index Game Framework (No Concrete `W` Unfolding) -/

/-- A game whose active private call index set `Idx v o` and hidden mid-state
type `MV v o` may depend on the public transcript `(v, o)` (as needed for
deduplicating repeated `mid` calls under key reuse). -/
structure VarGame (A D V B O : Type) where
  play : V → Equiv.Perm A → O
  log : O → List (Row A)
  Idx : V → O → Type
  Slot : V → O → Type
  MV : V → O → Type
  [fIdx : ∀ v o, Fintype (Idx v o)]
  [fSlot : ∀ v o, Fintype (Slot v o)]
  [fMV : ∀ v o, Fintype (MV v o)]
  keys : ∀ {v o}, (Slot v o → D) → B
  x : ∀ v o, MV v o → (Slot v o → D) → Idx v o → A
  y : ∀ v o, MV v o → (Slot v o → D) → Idx v o → A
  recorded : ∀ v π e, e ∈ log (play v π) → agrees π e
  stable : ∀ v π ρ, (∀ e ∈ log (play v π), agrees ρ e) → play v ρ = play v π
  det : ∀ {π v₁ v₂} {mv₁ : MV v₁ (play v₁ π)} {mv₂ : MV v₂ (play v₂ π)}
    {h₁ : Slot v₁ (play v₁ π) → D} {h₂ : Slot v₂ (play v₂ π) → D},
    (∀ idx, π (x v₁ (play v₁ π) mv₁ h₁ idx) = y v₁ (play v₁ π) mv₁ h₁ idx) →
    (∀ idx, π (x v₂ (play v₂ π) mv₂ h₂ idx) = y v₂ (play v₂ π) mv₂ h₂ idx) →
    keys h₁ = keys h₂ →
    ∃ hv : v₁ = v₂,
      (hv ▸ mv₁ : MV v₂ (play v₂ π)) = mv₂ ∧
      (hv ▸ h₁ : Slot v₂ (play v₂ π) → D) = h₂

attribute [instance] VarGame.fIdx VarGame.fSlot VarGame.fMV

section Poly
variable {A D V B O : Type}
variable [Fintype A] [Fintype D] [Fintype V] [Fintype B]

def varTranscripts (G : VarGame A D V B O) : Finset (V × O) :=
  univ.image fun z : V × Equiv.Perm A => (z.1, G.play z.1 z.2)

def varSelected (G : VarGame A D V B O) (E : V → O → Prop) : Finset (V × O) :=
  (varTranscripts G).filter fun t => E t.1 t.2

def varIdeal (G : VarGame A D V B O) (E : V → O → Prop) : Finset (V × Equiv.Perm A) :=
  univ.filter fun z => E z.1 (G.play z.1 z.2)

def varObserved (G : VarGame A D V B O) (E : V → O → Prop) : Finset (Equiv.Perm A × B) :=
  univ.filter fun z =>
    ∃ (v : V) (mv : G.MV v (G.play v z.1)) (h : G.Slot v (G.play v z.1) → D),
      G.keys h = z.2 ∧
      (∀ idx, z.1 (G.x v (G.play v z.1) mv h idx) = G.y v (G.play v z.1) mv h idx) ∧
      E v (G.play v z.1)

def varAccept (G : VarGame A D V B O) (E : V → O → Prop) : ℝ :=
  ((varObserved G E).card : ℝ) / (Nat.card (Equiv.Perm A × B) : ℝ)

omit [Fintype D] [Fintype B] in
private theorem varReplay (G : VarGame A D V B O) {t : V × O} (ht : t ∈ varTranscripts G)
    {π : Equiv.Perm A} (hp : π ∈ fibre (G.log t.2)) : G.play t.1 π = t.2 := by
  obtain ⟨⟨v, ρ⟩, _, rfl⟩ := mem_image.mp ht
  exact G.stable v ρ π (mem_filter.mp hp).2

omit [Fintype D] [Fintype B] in
theorem varPartition (G : VarGame A D V B O) (E : V → O → Prop) :
    ∑ t ∈ varSelected G E, (fibre (G.log t.2)).card = (varIdeal G E).card := by
  let f (z : V × Equiv.Perm A) := (z.1, G.play z.1 z.2)
  symm
  rw [← card_sigma]
  apply card_bij (fun z _ => ⟨f z, z.2⟩)
  · intro z hz
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨z, mem_univ _, rfl⟩,
      (mem_filter.mp hz).2⟩, mem_filter.mpr ⟨mem_univ _, G.recorded _ _⟩⟩
  · intro x _ y _ eq
    exact Prod.ext (congrArg (fun z => z.1.1) eq) (congrArg (fun z => z.2) eq)
  · rintro ⟨⟨v, o⟩, π⟩ hm
    obtain ⟨ht, hp⟩ := mem_sigma.mp hm
    have e : G.play v π = o := varReplay G (mem_filter.mp ht).1 hp
    subst o
    exact ⟨(v, π), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩

private theorem varWitness (G : VarGame A D V B O) (E : V → O → Prop) {z : Equiv.Perm A × B}
    (hz : z ∈ varObserved G E) :
    ∃ (v : V) (mv : G.MV v (G.play v z.1)) (h : G.Slot v (G.play v z.1) → D),
      G.keys h = z.2 ∧
      (∀ idx, z.1 (G.x v (G.play v z.1) mv h idx) = G.y v (G.play v z.1) mv h idx) ∧
      E v (G.play v z.1) := (mem_filter.mp hz).2

theorem varOpposite (G : VarGame A D V B O) (E : V → O → Prop) :
    varObserved G (fun v o => ¬ E v o) ⊆ (varObserved G E)ᶜ := by
  intro z hz
  apply mem_compl.mpr
  intro hm
  obtain ⟨v₁, mv₁, h₁, hk₁, hr₁, he₁⟩ := varWitness G _ hz
  obtain ⟨v₂, mv₂, h₂, hk₂, hr₂, he₂⟩ := varWitness G _ hm
  obtain ⟨rfl, _, _⟩ := G.det hr₁ hr₂ (hk₁.trans hk₂.symm)
  exact he₁ he₂

omit [Fintype A] in
private theorem safeSeparate {K I : Type} [Fintype K] [Fintype I]
    {log : List (Row A)} {x y : (K → D) → I → A} {win : (K → D) → Prop} {h : K → D}
    (hh : h ∈ safe log x y win) : separate log (x h) (y h) :=
  (mem_filter.mp hh).2.1

private theorem varSigmaExt {A D V B O : Type} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    [DecidableEq O] (G : VarGame A D V B O)
    {v₁ v₂ : V} {π : Equiv.Perm A}
    {mv₁ : G.MV v₁ (G.play v₁ π)} {mv₂ : G.MV v₂ (G.play v₂ π)}
    {h₁ : G.Slot v₁ (G.play v₁ π) → D} {h₂ : G.Slot v₂ (G.play v₂ π) → D}
    (hdet : ∃ hv : v₁ = v₂,
      (hv ▸ mv₁ : G.MV v₂ (G.play v₂ π)) = mv₂ ∧
      (hv ▸ h₁ : G.Slot v₂ (G.play v₂ π) → D) = h₂) :
    (⟨(v₁, G.play v₁ π), mv₁, h₁, π⟩ :
      Σ t : V × O, Σ _ : G.MV t.1 t.2, Σ _ : G.Slot t.1 t.2 → D, Equiv.Perm A) =
    ⟨(v₂, G.play v₂ π), mv₂, h₂, π⟩ := by
  rcases hdet with ⟨rfl, rfl, rfl⟩
  rfl

theorem varMinorise [Nonempty A] [Nonempty D] [Nonempty V] [Nonempty B]
    (G : VarGame A D V B O) (E : V → O → Prop) (R : ℕ)
    (hreg : ∀ t ∈ varTranscripts G, ∀ mv : G.MV t.1 t.2,
      Regular (G.x t.1 t.2 mv) (G.y t.1 t.2 mv) (fun _ => False))
    (hcap : ∀ t ∈ varTranscripts G,
      exclusions (Fintype.card (G.Idx t.1 t.2)) (G.log t.2).length ≤ R)
    (hsplit : ∀ t : V × O,
      Nat.card (G.MV t.1 t.2) * Nat.card (G.Slot t.1 t.2 → D) * Nat.card V =
      Nat.card B * Nat.card (G.Idx t.1 t.2 → A)) :
    (((Fintype.card D - R : ℕ) : ℝ) / (Fintype.card D : ℝ)) *
      (((varIdeal G E).card : ℝ) / ((Fintype.card V * Fintype.card (Equiv.Perm A) : ℕ) : ℝ)) ≤
      varAccept G E := by
  let win {v o} : (G.Slot v o → D) → Prop := fun _ => False
  let cand (t : V × O) (mv : G.MV t.1 t.2) :=
    safe (G.log t.2) (G.x t.1 t.2 mv) (G.y t.1 t.2 mv) win
  let ext (t : V × O) (mv : G.MV t.1 t.2) (h : G.Slot t.1 t.2 → D) :=
    full (G.log t.2) (G.x t.1 t.2 mv h) (G.y t.1 t.2 mv h)
  let extCount (t : V × O) : ℕ :=
    ∑ mv : G.MV t.1 t.2, ∑ h ∈ cand t mv, (ext t mv h).card
  let allExt := (varSelected G E).sigma fun t =>
    (univ : Finset (G.MV t.1 t.2)).sigma fun mv => (cand t mv).sigma (ext t mv)
  have hcardAll : allExt.card = ∑ t ∈ varSelected G E, extCount t := by
    simp only [allExt, extCount, card_sigma]
  have hinj : allExt.card ≤ (varObserved G E).card := by
    apply card_le_card_of_injOn (fun z => (z.2.2.2, G.keys z.2.2.1))
    · rintro ⟨⟨v, o⟩, mv, h, π⟩ hm
      obtain ⟨ht, m1⟩ := mem_sigma.mp hm
      obtain ⟨_, m2⟩ := mem_sigma.mp m1
      obtain ⟨_, he⟩ := mem_sigma.mp m2
      obtain ⟨hp, hx⟩ := mem_filter.mp he
      have hre : G.play v π = o := varReplay G (mem_filter.mp ht).1 hp
      subst hre
      exact mem_filter.mpr ⟨mem_univ _, v, mv, h, rfl, hx, (mem_filter.mp ht).2⟩
    · rintro ⟨⟨v₁, o₁⟩, mv₁, h₁, π₁⟩ hm₁ ⟨⟨v₂, o₂⟩, mv₂, h₂, π₂⟩ hm₂ heq
      obtain ⟨rfl, hk⟩ := Prod.mk.inj heq
      obtain ⟨ht₁, m1₁⟩ := mem_sigma.mp hm₁
      obtain ⟨_, m2₁⟩ := mem_sigma.mp m1₁
      obtain ⟨_, he₁⟩ := mem_sigma.mp m2₁
      obtain ⟨hp₁, hx₁⟩ := mem_filter.mp he₁
      have hr₁ : G.play v₁ π₁ = o₁ := varReplay G (mem_filter.mp ht₁).1 hp₁
      obtain ⟨ht₂, m1₂⟩ := mem_sigma.mp hm₂
      obtain ⟨_, m2₂⟩ := mem_sigma.mp m1₂
      obtain ⟨_, he₂⟩ := mem_sigma.mp m2₂
      obtain ⟨hp₂, hx₂⟩ := mem_filter.mp he₂
      have hr₂ : G.play v₂ π₁ = o₂ := varReplay G (mem_filter.mp ht₂).1 hp₂
      subst hr₁; subst hr₂
      exact varSigmaExt G (G.det hx₁ hx₂ hk)
  have hper (t : V × O) (ht : t ∈ varSelected G E) :
      ((Fintype.card D - R : ℕ) : ℝ) *
        ((Fintype.card B : ℝ) / (Fintype.card V : ℝ)) *
        ((fibre (G.log t.2)).card : ℝ) ≤
      (Fintype.card D : ℝ) * (extCount t : ℝ) := by
    have ht0 : t ∈ varTranscripts G := (mem_filter.mp ht).1
    have hmv (mv : G.MV t.1 t.2) :
        (Fintype.card D - R) * Fintype.card (G.Slot t.1 t.2 → D) * (fibre (G.log t.2)).card ≤
        Fintype.card D * Fintype.card (G.Idx t.1 t.2 → A) *
          ∑ h ∈ cand t mv, (ext t mv h).card := by
      have hhid := hidden (G.log t.2) (G.x t.1 t.2 mv) (G.y t.1 t.2 mv) win (hreg t ht0 mv)
      have hsz : (Fintype.card D - R) * Fintype.card (G.Slot t.1 t.2 → D) ≤
          Fintype.card D * (cand t mv).card := by
        have hb := hhid.trans (Nat.mul_le_mul_right _ (hcap t ht0))
        rw [Nat.sub_mul, mul_comm _ (Fintype.card D), mul_comm _ (Fintype.card D)] at hb
        rw [Nat.sub_mul]
        dsimp only [cand]
        omega
      refine (Nat.mul_le_mul_right _ hsz).trans ?_
      rw [mul_assoc, mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Finset.mul_sum, ← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro h hh
      exact completions _ _ _ (safeSeparate hh)
    have hsum_nat :
        (Fintype.card D - R) * (Fintype.card (G.MV t.1 t.2) * Fintype.card (G.Slot t.1 t.2 → D)) *
          (fibre (G.log t.2)).card ≤
        Fintype.card D * Fintype.card (G.Idx t.1 t.2 → A) * extCount t := by
      have hs := sum_le_sum (s := (univ : Finset (G.MV t.1 t.2))) (fun mv _ => hmv mv)
      rw [sum_const, card_univ, smul_eq_mul, ← Finset.mul_sum] at hs
      refine le_trans (le_of_eq ?_) hs
      ring
    have hWpos : (0 : ℝ) < (Fintype.card (G.Idx t.1 t.2 → A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hratio :
        ((Fintype.card (G.MV t.1 t.2) * Fintype.card (G.Slot t.1 t.2 → D) : ℕ) : ℝ) /
          (Fintype.card (G.Idx t.1 t.2 → A) : ℝ) =
        (Fintype.card B : ℝ) / (Fintype.card V : ℝ) := by
      rw [div_eq_div_iff hWpos.ne' hVpos.ne']
      have hs := hsplit t
      simp only [Nat.card_eq_fintype_card] at hs
      exact_mod_cast hs
    have hsum_R :
        ((Fintype.card D - R : ℕ) : ℝ) *
          ((Fintype.card (G.MV t.1 t.2) * Fintype.card (G.Slot t.1 t.2 → D) : ℕ) : ℝ) *
          ((fibre (G.log t.2)).card : ℝ) ≤
        (Fintype.card D : ℝ) * (Fintype.card (G.Idx t.1 t.2 → A) : ℝ) * (extCount t : ℝ) := by
      exact_mod_cast hsum_nat
    have hdiv := div_le_div_of_nonneg_right hsum_R hWpos.le
    calc
      ((Fintype.card D - R : ℕ) : ℝ) *
          ((Fintype.card B : ℝ) / (Fintype.card V : ℝ)) * ((fibre (G.log t.2)).card : ℝ)
        = (((Fintype.card D - R : ℕ) : ℝ) *
            ((Fintype.card (G.MV t.1 t.2) * Fintype.card (G.Slot t.1 t.2 → D) : ℕ) : ℝ) *
            ((fibre (G.log t.2)).card : ℝ)) / (Fintype.card (G.Idx t.1 t.2 → A) : ℝ) := by
          rw [← hratio]; ring
      _ ≤ ((Fintype.card D : ℝ) * (Fintype.card (G.Idx t.1 t.2 → A) : ℝ) * (extCount t : ℝ)) /
            (Fintype.card (G.Idx t.1 t.2 → A) : ℝ) := hdiv
      _ = (Fintype.card D : ℝ) * (extCount t : ℝ) := by
          field_simp [hWpos.ne']
  have htotal := sum_le_sum hper
  rw [← Finset.mul_sum, ← Finset.mul_sum] at htotal
  have hpart : (∑ t ∈ varSelected G E, ((fibre (G.log t.2)).card : ℝ)) =
      ((varIdeal G E).card : ℝ) := by exact_mod_cast varPartition G E
  have hext_le : (∑ t ∈ varSelected G E, (extCount t : ℝ)) ≤ ((varObserved G E).card : ℝ) := by
    exact_mod_cast (hcardAll ▸ hinj)
  rw [hpart] at htotal
  have hcomb := htotal.trans (mul_le_mul_of_nonneg_left hext_le (Nat.cast_nonneg _))
  have hDpos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hOpos : (0 : ℝ) < (Fintype.card (Equiv.Perm A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold varAccept
  rw [Nat.card_eq_fintype_card, Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hcomb hVpos.le
  have hlhs :
      ((Fintype.card D - R : ℕ) : ℝ) *
        ((Fintype.card B : ℝ) / (Fintype.card V : ℝ)) * ((varIdeal G E).card : ℝ) *
        (Fintype.card V : ℝ) =
      ((Fintype.card D - R : ℕ) : ℝ) * ((varIdeal G E).card : ℝ) * (Fintype.card B : ℝ) := by
    field_simp [hVpos.ne']
  rw [hlhs] at hmul
  nlinarith [mul_le_mul_of_nonneg_right hmul hOpos.le]

theorem varGap [Nonempty A] [Nonempty D] [Nonempty V] [Nonempty B]
    (G H : VarGame A D V B O) (E : V → O → Prop) (R : ℕ)
    (hplay : G.play = H.play)
    (hg_reg : ∀ t ∈ varTranscripts G, ∀ mv : G.MV t.1 t.2,
      Regular (G.x t.1 t.2 mv) (G.y t.1 t.2 mv) (fun _ => False))
    (hh_reg : ∀ t ∈ varTranscripts H, ∀ mv : H.MV t.1 t.2,
      Regular (H.x t.1 t.2 mv) (H.y t.1 t.2 mv) (fun _ => False))
    (hg_cap : ∀ t ∈ varTranscripts G,
      exclusions (Fintype.card (G.Idx t.1 t.2)) (G.log t.2).length ≤ R)
    (hh_cap : ∀ t ∈ varTranscripts H,
      exclusions (Fintype.card (H.Idx t.1 t.2)) (H.log t.2).length ≤ R)
    (hg_split : ∀ t : V × O,
      Nat.card (G.MV t.1 t.2) * Nat.card (G.Slot t.1 t.2 → D) * Nat.card V =
      Nat.card B * Nat.card (G.Idx t.1 t.2 → A))
    (hh_split : ∀ t : V × O,
      Nat.card (H.MV t.1 t.2) * Nat.card (H.Slot t.1 t.2 → D) * Nat.card V =
      Nat.card B * Nat.card (H.Idx t.1 t.2 → A)) :
    |varAccept G E - varAccept H E| ≤ (R : ℝ) / (Fintype.card D : ℝ) := by
  have oneWay (G₁ G₂ : VarGame A D V B O) (hp : G₁.play = G₂.play)
      (h1r : ∀ t ∈ varTranscripts G₁, ∀ mv, Regular (G₁.x t.1 t.2 mv) (G₁.y t.1 t.2 mv) (fun _ => False))
      (h2r : ∀ t ∈ varTranscripts G₂, ∀ mv, Regular (G₂.x t.1 t.2 mv) (G₂.y t.1 t.2 mv) (fun _ => False))
      (h1c : ∀ t ∈ varTranscripts G₁, exclusions (Fintype.card (G₁.Idx t.1 t.2)) (G₁.log t.2).length ≤ R)
      (h2c : ∀ t ∈ varTranscripts G₂, exclusions (Fintype.card (G₂.Idx t.1 t.2)) (G₂.log t.2).length ≤ R)
      (h1s : ∀ t : V × O, Nat.card (G₁.MV t.1 t.2) * Nat.card (G₁.Slot t.1 t.2 → D) * Nat.card V =
        Nat.card B * Nat.card (G₁.Idx t.1 t.2 → A))
      (h2s : ∀ t : V × O, Nat.card (G₂.MV t.1 t.2) * Nat.card (G₂.Slot t.1 t.2 → D) * Nat.card V =
        Nat.card B * Nat.card (G₂.Idx t.1 t.2 → A)) :
      varAccept G₁ E - varAccept G₂ E ≤ (R : ℝ) / (Fintype.card D : ℝ) := by
    have hm1 := varMinorise G₁ (fun v o => ¬ E v o) R h1r h1c h1s
    have hm2 := varMinorise G₂ E R h2r h2c h2s
    have hopp : varAccept G₁ (fun v o => ¬ E v o) ≤ 1 - varAccept G₁ E := by
      unfold varAccept
      have hsub := card_le_card (varOpposite G₁ E)
      have htot : (varObserved G₁ E)ᶜ.card + (varObserved G₁ E).card =
          Nat.card (Equiv.Perm A × B) := by
        rw [Nat.card_eq_fintype_card, card_compl_add_card]
      have hpos : (0 : ℝ) < (Nat.card (Equiv.Perm A × B) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have h1 : ((varObserved G₁ (fun v o => ¬ E v o)).card : ℝ) + ((varObserved G₁ E).card : ℝ) ≤
          (Nat.card (Equiv.Perm A × B) : ℝ) := by
        exact_mod_cast (Nat.add_le_add_right hsub _).trans_eq htot
      rw [le_sub_iff_add_le, ← add_div, div_le_one hpos]
      exact h1
    have hcomp : varIdeal G₁ (fun v o => ¬ E v o) = (varIdeal G₂ E)ᶜ := by
      ext z; simp [varIdeal, hp]
    have hsum :
        (((Fintype.card D - R : ℕ) : ℝ) / (Fintype.card D : ℝ)) * 1 ≤
        (1 - varAccept G₁ E) + varAccept G₂ E := by
      have hadd := add_le_add (hm1.trans hopp) hm2
      rw [← mul_add, ← add_div] at hadd
      have hnum : ((varIdeal G₁ (fun v o => ¬ E v o)).card : ℝ) + ((varIdeal G₂ E).card : ℝ) =
          ((Fintype.card V * Fintype.card (Equiv.Perm A) : ℕ) : ℝ) := by
        have hc : (varIdeal G₁ (fun v o => ¬ E v o)).card + (varIdeal G₂ E).card =
            Fintype.card V * Fintype.card (Equiv.Perm A) := by
          rw [hcomp, card_compl_add_card, Fintype.card_prod]
        exact_mod_cast hc
      rw [hnum, div_self (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero))] at hadd
      exact hadd
    have hDpos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsubR : (1 : ℝ) - (R : ℝ) / (Fintype.card D : ℝ) ≤
        ((Fintype.card D - R : ℕ) : ℝ) / (Fintype.card D : ℝ) := by
      by_cases hle : R ≤ Fintype.card D
      · rw [Nat.cast_sub hle, sub_div, div_self hDpos.ne']
      · have h0 : Fintype.card D - R = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0, Nat.cast_zero, zero_div, sub_nonpos]
        exact (one_le_div hDpos).mpr (by exact_mod_cast (le_of_not_ge hle))
    linarith
  exact abs_sub_le_iff.mpr
    ⟨oneWay G H hplay hg_reg hh_reg hg_cap hh_cap hg_split hh_split,
     oneWay H G hplay.symm hh_reg hg_reg hh_cap hg_cap hh_split hg_split⟩

end Poly

private theorem splitCardPoly {T Vis J P C : Type}
    [Fintype T] [Fintype Vis] [Fintype J] [Fintype P] [Fintype C] :
    Nat.card (C → Vis) * Nat.card (J ⊕ (P ⊕ C) → T) * Nat.card (P → Vis) =
    Nat.card (J → T) * Nat.card (P ⊕ C → T × Vis) := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
    pow_add, mul_pow]
  ring

/-! ## 2. Existence of a Consistent Run for Every `(π, b)` -/

variable {n a : ℕ} {O : Type} {c : Reader n a O}

/-- Non-dependent evaluation step: given `(π, b)`, every random draw admits a
consistent run `(v, mv, h)` under `P : Plan c`. -/
theorem totalRun (P : Plan c) (π : Oracle) (b : AccountKey a) :
    ∃ (v : PubView n a) (mv : MidVis (P.route v (c.play v π)) v)
      (h : ActTape (P.route v (c.play v π)) v),
      actKeys h = b ∧ realRun P π v mv h := by
  let recMid (w : W) : Tail × Visible := (w.2.1, w.1, w.2.2)
  let recPub (p : PubIdx n a) (w : W) : Tail × Visible :=
    if isChangeIdx p then w else (w.2.1, w.1, w.2.2)
  let pubAns (v : PubView n a) (ht : PubIdx n a → Tail) (p : PubIdx n a) : W :=
    if isChangeIdx p then (ht p, v p) else ((v p).1, ht p, (v p).2)
  let midAns (mv : Fin n → Visible) (hm : Fin n → Tail) (i : Fin n) : W :=
    ((mv i).1, hm i, (mv i).2)
  let tailOf (ht : PubIdx n a → Tail) : Source n → Tail
    | .inl s => s.2
    | .inr j => ht (.inr (j, .change))
  let evalPub (v : PubView n a) (ht : PubIdx n a → Tail)
      (mv : Fin n → Visible) (hm : Fin n → Tail) : PubIdx n a → W
    | .inl u => (b u, tag 0x41530001 10, P.suffix u, 0, 0)
    | .inr (i, .serial) =>
      let r := P.route v (c.play v π)
      let k := midRep r v i
      ((mv k).1 + tailOf ht (r.source i), hm k, (mv k).2)
    | .inr (i, .change) =>
      (addTag (v (.inr (i, .serial))).1 (domain false), ht (.inr (i, .serial)),
        (v (.inr (i, .serial))).2)
    | .inr (i, .recipient) =>
      (addTag (v (.inr (i, .serial))).1 (domain true), ht (.inr (i, .serial)),
        (v (.inr (i, .serial))).2)
    | .inr (i, .commit) =>
      let o := c.play v π
      let bs := P.base v o i
      (bs.1 + ht (.inr (i, .change)), bs.2.1, absorb bs ((P.route v o).amount i) (P.asset v o i))
  let evalMid (v : PubView n a) (i : Fin n) : W :=
    let r := P.route v (c.play v π)
    (b (r.ownerAt i), tag 0x41530002 20, P.suffix (r.ownerAt i), inputHead v (r.source i), 0)
  have step : ∀ m : ℕ, ∃ (v : PubView n a) (ht : PubIdx n a → Tail)
      (mv : Fin n → Visible) (hm : Fin n → Tail),
      (∀ p, pubOrder p < m → π (evalPub v ht mv hm p) = pubAns v ht p) ∧
      (∀ i, 5 * i.val + 1 < m → π (evalMid v i) = midAns mv hm i) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨v, ht, mv, hm, hp, hmd⟩ := ih
      let yP := fun p => π (evalPub v ht mv hm p)
      let yM := fun i => π (evalMid v i)
      let v' := fun p => (recPub p (yP p)).2
      let ht' := fun p => (recPub p (yP p)).1
      let mv' := fun i => (recMid (yM i)).2
      let hm' := fun i => (recMid (yM i)).1
      have okP (p : PubIdx n a) : pubAns v' ht' p = yP p := by
        simp only [pubAns, v', ht', recPub]; split <;> rfl
      have okM (i : Fin n) : midAns mv' hm' i = yM i := rfl
      have eqP (p : PubIdx n a) (hl : pubOrder p < m) : ht' p = ht p ∧ v' p = v p := by
        have h1 : recPub p (pubAns v ht p) = (ht p, v p) := by
          simp only [recPub, pubAns]; split <;> rfl
        have h2 : recPub p (yP p) = (ht p, v p) := by
          dsimp only [yP]; rw [hp p hl]; exact h1
        exact Prod.mk.inj h2
      have eqM (i : Fin n) (hl : 5 * i.val + 1 < m) : hm' i = hm i ∧ mv' i = mv i := by
        have h2 : recMid (yM i) = (hm i, mv i) := by
          dsimp only [yM]; rw [hmd i hl]
        exact Prod.mk.inj h2
      have bef (i : Fin n) (hi : 5 * i.val + 1 ≤ m) :
          (P.route v' (c.play v' π)).ownerAt i = (P.route v (c.play v π)).ownerAt i ∧
          (P.route v' (c.play v' π)).source i = (P.route v (c.play v π)).source i :=
        P.before v' v π i (fun p hpl => (eqP p (Nat.lt_of_lt_of_le hpl hi)).2)
      have ihead (i : Fin n) (hi : 5 * i.val + 1 ≤ m) :
          inputHead v' ((P.route v' (c.play v' π)).source i) =
          inputHead v ((P.route v (c.play v π)).source i) := by
        rw [(bef i hi).2]
        cases hs : (P.route v (c.play v π)).source i with
        | inl s => rfl
        | inr j =>
          have hlt := (P.route v (c.play v π)).past i j hs
          exact congrArg (fun x : Visible => x.2.2.1)
            (eqP (.inr (j, .change)) (by simp only [pubOrder]; omega)).2
      have itail (i : Fin n) (hi : 5 * i.val + 1 ≤ m) :
          tailOf ht' ((P.route v' (c.play v' π)).source i) =
          tailOf ht ((P.route v (c.play v π)).source i) := by
        rw [(bef i hi).2]
        cases hs : (P.route v (c.play v π)).source i with
        | inl s => rfl
        | inr j =>
          have hlt := (P.route v (c.play v π)).past i j hs
          exact (eqP (.inr (j, .change)) (by simp only [pubOrder]; omega)).1
      refine ⟨v', ht', mv', hm', ?_, ?_⟩
      · intro p hpl
        rw [okP]
        apply congrArg π
        rcases p with u | ⟨i, s⟩
        · rfl
        · cases s with
          | serial =>
            have hi : 5 * i.val + 1 < m := by simp only [pubOrder] at hpl; omega
            have hrep : midRep (P.route v' (c.play v' π)) v' i =
                midRep (P.route v (c.play v π)) v i := by
              have hle_eq : ∀ k : Fin n, k ≤ i →
                  (sameMid (P.route v' (c.play v' π)) v' k i ↔
                   sameMid (P.route v (c.play v π)) v k i) := by
                intro k hk
                have hk' : 5 * k.val + 1 ≤ m := by omega
                simp only [sameMid, (bef k hk').1, (bef i (by omega)).1, ihead k hk',
                  ihead i (by omega)]
              apply le_antisymm
              · have hm1 := midRep_mem (P.route v (c.play v π)) v i
                have hle1 := midRep_le (P.route v (c.play v π)) v i
                exact midRep_min _ _ ((hle_eq _ hle1).mpr hm1)
              · have hm2 := midRep_mem (P.route v' (c.play v' π)) v' i
                have hle2 := midRep_le (P.route v' (c.play v' π)) v' i
                exact midRep_min _ _ ((hle_eq _ hle2).mp hm2)
            have hk_lt : 5 * (midRep (P.route v (c.play v π)) v i).val + 1 < m := by
              have := midRep_le (P.route v (c.play v π)) v i
              omega
            have heqM := eqM _ hk_lt
            simp only [evalPub, hrep, heqM.1, heqM.2, itail i (by omega)]
          | change =>
            have hser := eqP (.inr (i, .serial)) (by simp only [pubOrder] at hpl ⊢; omega)
            simp only [evalPub, hser.1, hser.2]
          | recipient =>
            have hser := eqP (.inr (i, .serial)) (by simp only [pubOrder] at hpl ⊢; omega)
            simp only [evalPub, hser.1, hser.2]
          | commit =>
            have hchg := eqP (.inr (i, .change)) (by simp only [pubOrder] at hpl ⊢; omega)
            have hout := P.output v' v π i (fun q hq =>
              (eqP q (by simp only [pubOrder] at hpl; omega)).2)
            simp only [evalPub, hout.1, hout.2.1, hout.2.2, hchg.1]
      · intro i hil
        rw [okM]
        apply congrArg π
        simp only [evalMid, (bef i (by omega)).1, ihead i (by omega)]
  obtain ⟨v, ht, mv, hm, hp, hmd⟩ := step (5 * n + 1)
  let r := P.route v (c.play v π)
  let mv' : MidVis r v := fun k => mv k.val
  let h' : ActTape r v := Sum.elim b (Sum.elim ht (fun k => hm k.val))
  refine ⟨v, mv', h', rfl, ?_⟩
  intro idx
  rcases idx with (u | ⟨i, s⟩) | k
  · exact hp (.inl u) (by simp [pubOrder])
  · have htail_eq : ∀ src, inputTail h' src = tailOf ht src := by
      intro src; cases src <;> rfl
    cases s with
    | serial =>
      simpa only [actCall, actAnswer, evalPub, pubAns, mv', h', htail_eq,
        Sum.elim_inr, Sum.elim_inl] using
        hp (.inr (i, .serial)) (by simp [pubOrder]; omega)
    | change =>
      simpa only [actCall, actAnswer, evalPub, pubAns, mv', h',
        Sum.elim_inr, Sum.elim_inl] using
        hp (.inr (i, .change)) (by simp [pubOrder]; omega)
    | recipient =>
      simpa only [actCall, actAnswer, evalPub, pubAns, mv', h',
        Sum.elim_inr, Sum.elim_inl] using
        hp (.inr (i, .recipient)) (by simp [pubOrder]; omega)
    | commit =>
      simpa only [actCall, actAnswer, evalPub, pubAns, mv', h',
        Sum.elim_inr, Sum.elim_inl] using
        hp (.inr (i, .commit)) (by simp [pubOrder]; omega)
  · simpa only [actCall, actAnswer, evalMid, midAns, mv', h', Sum.elim_inr, Sum.elim_inl, actKeys] using
      hmd k.val (by omega)

/-! ## 3. Instantiation to Multi-Account / Single-Key D1 Plans -/

def planGame (P : Plan c) : VarGame W Tail (PubView n a) (AccountKey a) O where
  play := c.play
  log := c.log
  Idx v o := ActIdx (P.route v o) v
  Slot v o := ActSlot (P.route v o) v
  MV v o := MidVis (P.route v o) v
  keys h := actKeys h
  x v o mv h := actCall P v o mv h
  y v _o mv h := actAnswer v mv h
  recorded := c.recorded
  stable := c.stable
  det r₁ r₂ hk := deterministicRun P r₁ r₂ hk

def observedPlan (P : Plan c) (E : PubView n a → O → Prop) : Finset (Oracle × AccountKey a) :=
  varObserved (planGame P) E

def accept (P : Plan c) (E : PubView n a → O → Prop) : ℝ :=
  varAccept (planGame P) E

private theorem varAccept_eq_div_natCard {A D V B O : Type}
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [DecidableEq O]
    (G : VarGame A D V B O) (E : V → O → Prop) :
    varAccept G E = ((varObserved G E).card : ℝ) / (Nat.card (Equiv.Perm A × B) : ℝ) := by
  unfold varAccept
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

theorem accept_eq_div_natCard (P : Plan c) (E : PubView n a → O → Prop) :
    accept P E = ((observedPlan P E).card : ℝ) / (Nat.card (Oracle × AccountKey a) : ℝ) :=
  varAccept_eq_div_natCard (planGame P) E

/-- Total primitive work charged on a run: public permutation calls, extra
receipts (SHA-256 blocks, envelope hashes, Merkle updates), and at most
`a + 5n` private Poseidon2-24 calls (`a` owner hashes + up to `5n` spend calls). -/
def cost {k : ℕ} (c : Reader n a O) (o : O) (r : Work.Receipt k) : ℕ :=
  Work.charge ((c.log o).map fun _ => Work.Call.permute (k := k) .outside) + r.total + (a + 5 * n)

/-- Pathwise work budget in the Poseidon2-24 cryptanalytic regime (`t < 2^128`). -/
structure Budget (c : Reader n a O) (t : ℕ) (k : ℕ) where
  extra : PubView n a → Oracle → Work.Receipt k
  paid : ∀ v π, cost c (c.play v π) (extra v π) ≤ t
  regime : t < 2 ^ 128

/-- Ideal-permutation distinguishing bound for `n` spends across `a` accounts
within total work `t`: `(2 (a + 5n) t + 1) / p^6` (when `a + 5n ≤ t`). -/
def multiAccountLoss (a n t : ℕ) : ℝ :=
  (exclusions (a + 5 * n) (t - (a + 5 * n)) : ℝ) / ((V2.Sound.p ^ 6 : ℕ) : ℝ)

/-- Single-key wallet (`a = 1`) distinguishing bound:
`((10n + 2) t + 1) / p^6` (when `5n + 1 ≤ t`). -/
def singleKeyLoss (n t : ℕ) : ℝ := multiAccountLoss 1 n t

/-- Fresh-key (`a = n`) distinguishing bound: `(12 n t + 1) / p^6` (when `6n ≤ t`). -/
def loss (n t : ℕ) : ℝ := multiAccountLoss n n t

private theorem activeCard_le (r : Routing n a) (v : PubView n a) :
    Fintype.card (ActIdx r v) ≤ a + 5 * n := by
  have hc : Fintype.card (Canon r v) ≤ n := by
    calc Fintype.card (Canon r v)
      ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
      _ = n := Fintype.card_fin n
  simp only [ActIdx, PubIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pubStage_card]
  omega

private theorem exclusions_mono {m₁ m₂ q₁ q₂ : ℕ} (hm : m₁ ≤ m₂) (hq : q₁ ≤ q₂) :
    exclusions m₁ q₁ ≤ exclusions m₂ q₂ := by
  unfold exclusions
  have h1 : m₁ * q₁ ≤ m₂ * q₂ := Nat.mul_le_mul hm hq
  have h2 : m₁ * m₁ ≤ m₂ * m₂ := Nat.mul_le_mul hm hm
  omega

private theorem generatedVar {A D V B O : Type} [Fintype A] [Fintype V]
    (G : VarGame A D V B O) (x) (hx : x ∈ varTranscripts G) :
    ∃ v π, (v, G.play v π) = x := by
  obtain ⟨⟨v, π⟩, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨v, π, rfl⟩

private theorem budget_cap {k t : ℕ} (P : Plan c) (b : Budget c t k) :
    ∀ x ∈ varTranscripts (planGame P),
      exclusions (Fintype.card ((planGame P).Idx x.1 x.2)) ((planGame P).log x.2).length ≤
      exclusions (a + 5 * n) (t - (a + 5 * n)) := by
  intro x hx
  obtain ⟨v, π, rfl⟩ := generatedVar (planGame P) x hx
  have hpaid := b.paid v π
  have hcalc : cost c (c.play v π) (b.extra v π) =
      (c.log (c.play v π)).length + (b.extra v π).total + (a + 5 * n) := by
    simp [cost, Work.charge, Work.price, List.map_const']
  rw [hcalc] at hpaid
  have hlen : ((planGame P).log (v, (planGame P).play v π).2).length ≤ t - (a + 5 * n) := by
    change (c.log (c.play v π)).length ≤ t - (a + 5 * n)
    omega
  exact exclusions_mono (activeCard_le _ _) hlen

private theorem planSplit (P : Plan c) (x : PubView n a × O) :
    Nat.card ((planGame P).MV x.1 x.2) *
      Nat.card ((planGame P).Slot x.1 x.2 → Tail) *
      Nat.card (PubView n a) =
    Nat.card (AccountKey a) * Nat.card ((planGame P).Idx x.1 x.2 → W) :=
  splitCardPoly (T := Tail) (Vis := Visible) (J := Fin a) (P := PubIdx n a)
    (C := Canon (P.route x.1 x.2) x.1)

/-- Main unified multi-account D1 unlinkability theorem: for ANY `a ≥ 1`
accounts (including `a = 1` single-key wallet and `a = n` fresh-key wallet)
and any two UTXO-valid plans `P, Q : Plan c`,
  `|accept P E - accept Q E| ≤ multiAccountLoss a n t = (2 (a + 5n) t + 1) / p^6`. -/
theorem matching [NeZero a] {k t : ℕ} (P Q : Plan c) (b : Budget c t k)
    (E : PubView n a → O → Prop) :
    |accept P E - accept Q E| ≤ multiAccountLoss a n t := by
  unfold multiAccountLoss accept
  rw [← limbs]
  exact varGap (planGame P) (planGame Q) E _ rfl
    (fun x _ mv => sparse P x.1 x.2 mv)
    (fun x _ mv => sparse Q x.1 x.2 mv)
    (budget_cap P b)
    (budget_cap Q b)
    (planSplit P)
    (planSplit Q)

/-- Single-key V2 wallet (`a = 1`) D1 unlinkability theorem: when one account
reuses its single static `nk` and `owner_key` across all `n` spends and change
notes (matching `note_format_v2.rs`, `browser_flow_v2.rs`, `flow-worker.js`),
any adaptive observer seeing `owner_key`, all nullifiers, all commitments, all
recipient salts, and making up to `t - (5n + 1)` oracle queries has
distinguishing gap at most `singleKeyLoss n t = ((10n + 2) t + 1) / p^6`. -/
theorem singleKeyMatching {k t : ℕ} {c : Reader n 1 O} (P Q : Plan c) (b : Budget c t k)
    (E : PubView n 1 → O → Prop) :
    |accept P E - accept Q E| ≤ singleKeyLoss n t :=
  matching P Q b E

#print axioms varPartition
#print axioms varOpposite
#print axioms varMinorise
#print axioms varGap
#print axioms totalRun
#print axioms matching
#print axioms singleKeyMatching
end V2Model.FG.Unlink
