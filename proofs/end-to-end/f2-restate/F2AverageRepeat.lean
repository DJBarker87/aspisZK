import F2AverageSwap

/-! Lower bound on the probability of a genuine collision for iid draws
from a finite alphabet. Equal inputs are explicitly removed. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical Finset HonestCall ManySpend.FiniteLaw
open AspisV8R19.OracleResampling (mean)
open PTOP.T1AssemblyPivot (indicator)
open F2Morning (uniformLaw_mass_card)
attribute [local irreducible] Finset.univ
variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B]

theorem repeated_mass (f : A → B) (n : Nat) :
    let d := (uniformLaw (Fin n → A)).mass (repeated f)
    (n.choose 2 : ℚ) * (1 - d)^2 ≤ Fintype.card B * d := by
  intro d
  have hc := repeated_count f n
  let T := Fin n → A
  have split := card_filter_add_card_filter_not (s := (univ : Finset T)) (repeated f)
  rw [card_univ] at split
  have ht : (0:ℚ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hs := congrArg Nat.cast (α := ℕ) (β := ℚ) split
  push_cast at hs
  have h := (Nat.cast_le (α := ℚ)).mpr hc
  push_cast at h
  unfold d
  rw [uniformLaw_mass_card]
  change _ * (1 - _ / (Fintype.card T : ℚ))^2 ≤ _ * (_ / (Fintype.card T : ℚ))
  rw [← sub_eq_of_eq_add' hs.symm] at h
  field_simp
  linarith only [h]

def distinctCollision (f : A → B) {n : Nat} (x : Fin n → A) : Prop :=
  ∃ i j, i < j ∧ x i ≠ x j ∧ f (x i) = f (x j)

theorem distinct_mass (f : A → B) (n : Nat) (r : ℚ) (hr : r ≤ 1)
    (hk : 0 < n.choose 2)
    (h : (Fintype.card B : ℚ) * r ≤ (n.choose 2 : ℚ) * (1-r)^2) :
    r - (n.choose 2 : ℚ) / Fintype.card A ≤
      (uniformLaw (Fin n → A)).mass (distinctCollision f) := by
  let L := uniformLaw (Fin n → A)
  have hd : r ≤ L.mass (repeated f) := by
    by_contra! he
    have hs := pow_lt_pow_left₀ (sub_lt_sub_left he 1) (sub_nonneg.mpr hr) (by decide : 2 ≠ 0)
    have ht := mul_lt_mul_of_pos_left hs (by exact_mod_cast hk : (0:ℚ) < n.choose 2)
    exact (not_lt_of_ge (repeated_mass f n)) (lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg _)).trans h) ht)
  have he : L.mass (repeated id) ≤ (n.choose 2 : ℚ) / Fintype.card A := by
    rw [mass_expectation, expectation_uniform]
    convert AspisRR.Round124.birthday_generic (A := A) n using 1
    unfold PTOP.PrivacyGame.average mean
    congr 2
    funext t
    simp [indicator,repeated]
    split
    · exact ite_eq_left ‹_›
    · exact ite_eq_right ‹_›
  have hsub : L.mass (repeated f) ≤ L.mass (fun x => distinctCollision f x ∨ repeated id x) := by
    apply AspisRR.RealDelivered.mass_mono_support
    rintro x _ ⟨i,j,lt,e⟩
    by_cases eq : x i = x j
    · exact Or.inr ⟨i,j,lt,eq⟩
    · exact Or.inl ⟨i,j,lt,eq,e⟩
  have hu := AspisRR.RealComposition.mass_or_le L (distinctCollision f) (repeated id)
  exact sub_le_iff_le_add.mpr (hd.trans (hsub.trans (hu.trans (add_le_add le_rfl he))))

#print axioms repeated_mass
#print axioms distinct_mass
end AspisE2E.F2Average
