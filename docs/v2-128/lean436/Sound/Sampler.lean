import Sound.Campaign
import Sound.OOD
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp

open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def event (P : A → Prop) : Finset A := {a | P a}

@[simp] theorem occurs {P : A → Prop} {a} : a ∈ event P ↔ P a := by simp [event]

theorem mass_eq (P : A → Prop) :
    prob (event P) = (∑ a, if P a then (1:ℚ) else 0) / Fintype.card A := by
  simp [prob, event]

theorem transport (e : A ≃ B) (P : B → Prop) :
    prob (event fun a => P (e a)) = prob (event P) := by
  rw [mass_eq, mass_eq, Fintype.card_congr e, ← e.sum_comp
    (fun b => if P b then (1:ℚ) else 0)]

theorem independent (P : A → Prop) (Q : B → Prop) :
    prob (event fun w : A × B => P w.1 ∧ Q w.2) = prob (event P) * prob (event Q) := by
  rw [mass_eq, mass_eq, mass_eq, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm,
    Fintype.sum_prod_type, sum_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : P a <;> simp [h]

theorem sections [Nonempty A] [Nonempty B] (e : C ≃ B × A) (D : A → Finset B) {r : ℚ}
    (h : ∀ a, prob (D a) ≤ r) :
    prob (event fun w => (e w).1 ∈ D (e w).2) ≤ r := by
  rw [transport e (fun t => t.1 ∈ D t.2), mass_eq, Fintype.sum_prod_type,
    sum_comm, Fintype.card_prod, Nat.cast_mul, ← div_div]
  have h' (a : A) : prob (event fun b => b ∈ D a) ≤ r := by
    simpa only [show event (fun b => b ∈ D a) = D a by ext; simp] using h a
  simp only [mass_eq] at h'
  have hh := sum_le_sum (s := univ) (fun a _ => h' a)
  simp only [div_eq_mul_inv, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at hh
  rw [div_le_iff₀ (by positivity), mul_comm r, div_eq_mul_inv]
  exact hh

theorem single_mass (x : A) :
    prob (event fun a => a = x) = 1 / (Fintype.card A : ℚ) := by
  rw [mass_eq]
  simp

theorem certain [Nonempty A] : prob (event fun _ : A => True) = 1 := by
  simp [prob, event, Fintype.card_ne_zero]

theorem independent_draw [Nonempty A] [Nonempty B] (e : C ≃ A × B)
    {I : Type} [Fintype I] (past : B → I) {K : Type} (f : A → K)
    (hf : Function.Injective f)
    {r : ℚ} (hr : 1 / (Fintype.card A : ℚ) ≤ r) :
    Fresh (fun w => past (e w).2) (fun w => f (e w).1) r := by
  intro i x
  have sub : ({w : C | past (e w).2 = i ∧ f (e w).1 = x} : Finset C) ⊆
      event (fun w => f (e w).1 = x ∧ past (e w).2 = i) := by
    intro w hw
    obtain ⟨hp, he⟩ := (mem_filter.mp hw).2
    exact occurs.mpr ⟨he, hp⟩
  apply (prob_mono sub).trans
  rw [transport e (fun w => f w.1 = x ∧ past w.2 = i), independent (fun a => f a = x) (fun b => past b = i)]
  have h : prob {w : C | past (e w).2 = i} = prob (event fun b => past b = i) := by
    rw [show ({w : C | past (e w).2 = i} : Finset C) = event (fun w => past (e w).2 = i) by ext; simp]
    rw [transport e (fun t => past t.2 = i)]
    simpa only [true_and, certain, one_mul] using independent (fun _ : A => True) (fun b => past b = i)
  simp only [h]
  apply mul_le_mul_of_nonneg_right _ (by unfold prob; positivity)
  apply le_trans _ hr
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_one.mpr fun a ha b hb =>
    hf ((occurs.mp ha).trans (occurs.mp hb).symm) :
    (event fun a => f a = x).card ≤ 1)

theorem field_atom (h : Nat.card A = (2^31-1)^5) :
    1 / (Fintype.card A : ℚ) ≤ atom := by
  rw [Nat.card_eq_fintype_card] at h
  have hb : (Fintype.card A : ℚ) = base^5 := by
    rw [h, Nat.cast_pow, Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))]
    push_cast
    rfl
  rw [hb, atom, le_div_iff₀ (pow_pos (by norm_num) _), one_div, inv_mul_eq_div]
  exact Nat.le_ceil _

theorem extension_atom (h : Nat.card A = (2^31-1)^10)
    (hb : Nat.card B = (2^31-1)^5) :
    1 / (Fintype.card A : ℚ) ≤ atom^2 := by
  have eq : Fintype.card A = Fintype.card B ^ 2 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h, hb, ← pow_mul]
  rw [eq, Nat.cast_pow, ← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) (field_atom hb) _

/-- The three coordinates are uniform on the complement of a set of p parameters. -/
abbrev Outside (m : Finset A) := {x : A // x ∉ m}

theorem outside_atom [Nonempty A]
    (m : Finset A) (hm : m.card = 2^31-1) (hf : Nat.card A = (2^31-1)^5)
    [Nonempty (Outside m)] : 1 / (Fintype.card (Outside m) : ℚ) ≤ accepted := by
  have size : Fintype.card (Outside m) + m.card = Fintype.card A := by
    unfold Outside
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel (card_le_univ _)]
  have sm : (m.card : ℚ) = base := by
    rw [hm, Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))]
    push_cast
    rfl
  have eq : (Fintype.card (Outside m) : ℚ) + base = Fintype.card A := by
    rw [← sm, ← Nat.cast_add, size]
  have n := field_atom hf
  rw [div_le_iff₀ (by positivity)] at n
  have pos : 0 < 1 - base * atom := by
    have h := small_atom
    have eq' : base < (2:ℚ)^70 :=
      (sub_lt_self _ zero_lt_one).trans_le (pow_le_pow_right₀ (by norm_num) (by decide))
    have ha := lt_of_lt_of_le (by norm_num : (0:ℚ) < 1) n
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right eq'
      (pos_of_mul_pos_left ha (by positivity))).trans_le (by rw [mul_comm]; exact h))
  rw [accepted, div_le_div_iff₀ (by positivity) pos, one_mul]
  rw [← eq, mul_add] at n
  rw [mul_comm base, sub_le_iff_le_add]
  exact n

abbrev Sample := ↥((univ : Finset Line₁).powersetCard 21)

theorem sample_size : Fintype.card Sample = N.choose 21 := by
  rw [Fintype.card_coe, card_powersetCard, card_univ]
  simp only [Line₁, Line₂, Fintype.card_prod, Fintype.card_fin, N]

instance sample_nonempty : Nonempty Sample := Fintype.card_pos_iff.mp
  (sample_size.symm ▸ Nat.choose_pos (show 21 ≤ N by decide) : 0 < Fintype.card Sample)

theorem sample_bound {I : Type} [Fintype I] (length : Fintype.card I = N) (S : Finset I) :
    prob (event fun w : ↥((univ : Finset I).powersetCard 21) => S.card ≤ 25487 ∧ w.val ⊆ S) ≤ H := by
  by_cases h : S.card ≤ 25487
  · apply sampling h Subtype.val
    · intro t ht
      rw [← length, ← card_univ, ← card_powersetCard, ← Fintype.card_coe]
      unfold prob
      apply div_le_div_of_nonneg_right _ (by positivity)
      have le : ({w : ↥((univ : Finset I).powersetCard 21) | w.val = t} : Finset ↥((univ : Finset I).powersetCard 21)).card ≤ 1 :=
        Finset.card_le_one.mpr fun _ hu _ hv => Subtype.ext
          ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
      exact_mod_cast le
    · exact fun w hw => ⟨(occurs.mp hw).2, (mem_powersetCard.mp w.property).2⟩
  · simp only [event, h, false_and, filter_false, prob, card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

#print axioms field_atom
#print axioms outside_atom
#print axioms sample_bound
#print axioms sections
#print axioms independent_draw
end V2.Sound
