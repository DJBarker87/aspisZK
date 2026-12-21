import d1route.Bound
import redirect3.Owner

noncomputable section
namespace V2Model.FG.Routed
open Capacity Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {A D V B O : Type} [Fintype A] [Fintype D] [Fintype V] [Fintype B]

/-- In the event, compare the guesses with the same account keys
that generated the transcript. The reader sees only the public part. -/
def observedKeys (G : VarGame A D V B O) (test : V → O → B → Prop) :=
  univ.filter fun z : Equiv.Perm A × B =>
    ∃ (v : V) (mv : G.MV v (G.play v z.1)) (h : G.Slot v (G.play v z.1) → D),
      G.keys h = z.2 ∧
      (∀ idx, z.1 (G.x v (G.play v z.1) mv h idx) = G.y v (G.play v z.1) mv h idx) ∧
      test v (G.play v z.1) z.2

theorem observed_iff {G : VarGame A D V B O} {test : V → O → B → Prop}
    {z : Equiv.Perm A × B} :
    z ∈ observedKeys G test ↔
    ∃ (v : V) (mv : G.MV v (G.play v z.1)) (h : G.Slot v (G.play v z.1) → D),
      G.keys h = z.2 ∧
      (∀ idx, z.1 (G.x v (G.play v z.1) mv h idx) = G.y v (G.play v z.1) mv h idx) ∧
      test v (G.play v z.1) z.2 := by simp only [observedKeys,mem_filter,mem_univ,true_and]

omit [Fintype D] [Fintype B] in
private theorem selected {G : VarGame A D V B O} {E : V → O → Prop} {t}
    (ht : t ∈ varSelected G E) : t ∈ varTranscripts G := (mem_filter.mp ht).1

omit [Fintype A] in
private theorem avoids {J K : Type} [Fintype J] [Fintype K] {l : List (Row A)}
    {x y : (K → D) → J → A} {w : (K → D) → Prop} {h}
    (e : h ∈ safe l x y w) : ¬ w h := (mem_filter.mp e).2.2

def rate (G : VarGame A D V B O) (test : V → O → B → Prop) : ℝ :=
  ((observedKeys G test).card : ℝ) / (Nat.card (Equiv.Perm A × B) : ℝ)

/-- Adapt the UNLINK2 fibre count to remove every tape on which a candidate
matches. The public transcript determines the number of distinct mid states. -/
theorem lowerMiss [Nonempty A] [Nonempty D] [Nonempty V] [Nonempty B]
    (G : VarGame A D V B O) (test : V → O → B → Prop) (R : ℕ)
    (size : ∀ t ∈ varTranscripts G, ∀ mv : G.MV t.1 t.2,
      (Fintype.card (G.Slot t.1 t.2 → D) -
        (safe (G.log t.2) (G.x t.1 t.2 mv) (G.y t.1 t.2 mv)
          (fun h => test t.1 t.2 (G.keys h))).card) * Fintype.card D ≤
        R * Fintype.card (G.Slot t.1 t.2 → D))
    (hsplit : ∀ t : V × O,
      Nat.card (G.MV t.1 t.2) * Nat.card (G.Slot t.1 t.2 → D) * Nat.card V =
      Nat.card B * Nat.card (G.Idx t.1 t.2 → A)) :
    (((Fintype.card D - R : ℕ) : ℝ) / (Fintype.card D : ℝ)) *
      (((varIdeal G (fun _ _ => True)).card : ℝ) / ((Fintype.card V * Fintype.card (Equiv.Perm A) : ℕ) : ℝ)) ≤
      rate G (fun v o b => ¬ test v o b) := by
  let E : V → O → Prop := fun _ _ => True
  let cand (t : V × O) (mv : G.MV t.1 t.2) :=
    safe (G.log t.2) (G.x t.1 t.2 mv) (G.y t.1 t.2 mv) (fun h => test t.1 t.2 (G.keys h))
  let ext (t : V × O) (mv : G.MV t.1 t.2) (h : G.Slot t.1 t.2 → D) :=
    full (G.log t.2) (G.x t.1 t.2 mv h) (G.y t.1 t.2 mv h)
  let extCount (t : V × O) : ℕ :=
    ∑ mv : G.MV t.1 t.2, ∑ h ∈ cand t mv, (ext t mv h).card
  let allExt := (varSelected G E).sigma fun t =>
    (univ : Finset (G.MV t.1 t.2)).sigma fun mv => (cand t mv).sigma (ext t mv)
  have hcardAll : allExt.card = ∑ t ∈ varSelected G E, extCount t := by
    simp only [allExt, extCount, card_sigma]
  have hinj : allExt.card ≤ (observedKeys G (fun v o b => ¬ test v o b)).card := by
    apply card_le_card_of_injOn (fun z => (z.2.2.2, G.keys z.2.2.1))
    · rintro ⟨⟨v, o⟩, mv, h, π⟩ hm
      obtain ⟨ht, m1⟩ := mem_sigma.mp hm
      obtain ⟨_, m2⟩ := mem_sigma.mp m1
      obtain ⟨hc, he⟩ := mem_sigma.mp m2
      obtain ⟨hp, hx⟩ := mem_filter.mp he
      have hre : G.play v π = o := varReplay G (selected ht) hp
      subst hre
      exact observed_iff.mpr ⟨v, mv, h, rfl, hx, avoids hc⟩
    · rintro ⟨⟨v₁, o₁⟩, mv₁, h₁, π₁⟩ hm₁ ⟨⟨v₂, o₂⟩, mv₂, h₂, π₂⟩ hm₂ heq
      obtain ⟨rfl, hk⟩ := Prod.mk.inj heq
      obtain ⟨ht₁, m1₁⟩ := mem_sigma.mp hm₁
      obtain ⟨_, m2₁⟩ := mem_sigma.mp m1₁
      obtain ⟨_, he₁⟩ := mem_sigma.mp m2₁
      obtain ⟨hp₁, hx₁⟩ := mem_filter.mp he₁
      have hr₁ : G.play v₁ π₁ = o₁ := varReplay G (selected ht₁) hp₁
      obtain ⟨ht₂, m1₂⟩ := mem_sigma.mp hm₂
      obtain ⟨_, m2₂⟩ := mem_sigma.mp m1₂
      obtain ⟨_, he₂⟩ := mem_sigma.mp m2₂
      obtain ⟨hp₂, hx₂⟩ := mem_filter.mp he₂
      have hr₂ : G.play v₂ π₁ = o₂ := varReplay G (selected ht₂) hp₂
      subst hr₁; subst hr₂
      exact varSigmaExt G (G.det hx₁ hx₂ hk)
  have hper (t : V × O) (ht : t ∈ varSelected G E) :
      ((Fintype.card D - R : ℕ) : ℝ) *
        ((Fintype.card B : ℝ) / (Fintype.card V : ℝ)) *
        ((fibre (G.log t.2)).card : ℝ) ≤
      (Fintype.card D : ℝ) * (extCount t : ℝ) := by
    have ht0 : t ∈ varTranscripts G := (selected ht)
    have hmv (mv : G.MV t.1 t.2) :
        (Fintype.card D - R) * Fintype.card (G.Slot t.1 t.2 → D) * (fibre (G.log t.2)).card ≤
        Fintype.card D * Fintype.card (G.Idx t.1 t.2 → A) *
          ∑ h ∈ cand t mv, (ext t mv h).card := by
      have hsz : (Fintype.card D - R) * Fintype.card (G.Slot t.1 t.2 → D) ≤
          Fintype.card D * (cand t mv).card := by
        have hb := size t ht0 mv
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
  have hext_le : (∑ t ∈ varSelected G E, (extCount t : ℝ)) ≤ ((observedKeys G (fun v o b => ¬ test v o b)).card : ℝ) := by
    exact_mod_cast (hcardAll ▸ hinj)
  rw [hpart] at htotal
  have hcomb := htotal.trans (mul_le_mul_of_nonneg_left hext_le (Nat.cast_nonneg _))
  have hDpos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hOpos : (0 : ℝ) < (Fintype.card (Equiv.Perm A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold rate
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

theorem upperHit [Nonempty A] [Nonempty D] [Nonempty V] [Nonempty B]
    (G : VarGame A D V B O) (test : V → O → B → Prop) (R : ℕ)
    (size : ∀ t ∈ varTranscripts G, ∀ mv : G.MV t.1 t.2,
      (Fintype.card (G.Slot t.1 t.2 → D) -
        (safe (G.log t.2) (G.x t.1 t.2 mv) (G.y t.1 t.2 mv)
          (fun h => test t.1 t.2 (G.keys h))).card) * Fintype.card D ≤
        R * Fintype.card (G.Slot t.1 t.2 → D))
    (split : ∀ t : V × O,
      Nat.card (G.MV t.1 t.2) * Nat.card (G.Slot t.1 t.2 → D) * Nat.card V =
      Nat.card B * Nat.card (G.Idx t.1 t.2 → A)) :
    rate G test ≤ (R : ℝ) / Fintype.card D := by
  let miss := fun v o b => ¬ test v o b
  have disj : Disjoint (observedKeys G test) (observedKeys G miss) := by
    apply disjoint_left.mpr
    intro z hz hn
    obtain ⟨v,m,h,e,p,hit⟩ := observed_iff.mp hz
    obtain ⟨w,l,g,f,q,no⟩ := observed_iff.mp hn
    obtain ⟨rfl,_,_⟩ := G.det p q (e.trans f.symm)
    exact no hit
  have total : rate G test + rate G miss ≤ 1 := by
    unfold rate
    rw [← add_div, ← Nat.cast_add, ← card_union_of_disjoint disj, Nat.card_eq_fintype_card]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  have low := lowerMiss G test R size split
  have all : varIdeal G (fun _ _ => True) = univ := by simp [varIdeal]
  rw [all,card_univ,Fintype.card_prod,div_self (by positivity),mul_one] at low
  have h : (1 : ℝ) - (R : ℝ) / Fintype.card D ≤ rate G miss := by
    refine le_trans ?_ low
    have p : (0 : ℝ) < Fintype.card D := by positivity
    rw [← div_self p.ne' , ← sub_div]
    apply div_le_div_of_nonneg_right _ p.le
    rw [sub_le_iff_le_add]
    exact_mod_cast (show Fintype.card D ≤ Fintype.card D - R + R by omega)
  linarith

#print axioms lowerMiss
#print axioms upperHit
end V2Model.FG.Routed
