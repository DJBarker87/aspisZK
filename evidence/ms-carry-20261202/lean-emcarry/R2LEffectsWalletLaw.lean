import R2LEffectsBoundary

noncomputable section
namespace PTOP.R2L
open Classical
open scoped BigOperators
open AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
set_option autoImplicit false

/-- Pure finite-law fact: a normalized law bounded by the uniform atom at
EVERY point is exactly uniform. No enumeration of the finite carrier occurs. -/
theorem uniform_of_atom_bound {A : Type} [Fintype A] [Nonempty A]
    (nu : A → ℚ) (total : ∑ a, nu a = 1)
    (bound : ∀ a, nu a ≤ 1 / (Fintype.card A : ℚ)) :
    ∀ a, nu a = 1 / (Fintype.card A : ℚ) := by
  have card : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have uniformTotal : (∑ _ : A, 1 / (Fintype.card A : ℚ)) = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel card
  intro a
  apply le_antisymm (bound a)
  by_contra below
  have strict : nu a < 1 / (Fintype.card A : ℚ) := lt_of_not_ge below
  have smaller := Finset.sum_lt_sum (s := Finset.univ)
    (fun b _ => bound b) ⟨a,Finset.mem_univ a,strict⟩
  rw [total,uniformTotal] at smaller
  exact (lt_irrefl (1 : ℚ)) smaller

/-- Expands WalletSamplingLaw's actual content: 264 independent coordinates,
eight nonce atoms bounded by 2^-190, and 256 exactly uniform 256-bit values.
It is CONDITIONAL on that wallet law, not a theorem about OS randomness or a
payment witness. Independence from the oracle is separately the product sampling
space used by the security experiment and must be attached to the OS source. -/
theorem wallet_full_coordinate_law {F E : Type} [Field F] [Field E]
    (m : ModelData F E) (law : WalletSamplingLaw m) :
    Fintype.card CoinCoord50 = 264 ∧
    ((Finset.univ : Finset CoinCoord50).filter nonceKey63).card = 8 ∧
    ((Finset.univ : Finset CoinCoord50).filter (fun cn => ¬nonceKey63 cn)).card = 256 ∧
    (∀ pc, m.mu pc = ∏ cn, m.nu cn (pc cn)) ∧
    (∀ cn, nonceKey63 cn → ∀ b, m.nu cn b ≤ 1 / (2 ^ 190 : ℚ)) ∧
    (∀ cn, ¬nonceKey63 cn → ∀ b, m.nu cn b = 1 / (2 ^ 256 : ℚ)) := by
  refine ⟨coinCoord_card50,nonceKey_card63,nonNonce_card63,law.prod,law.keyBound,?_⟩
  intro cn nonkey b
  have equal := uniform_of_atom_bound (m.nu cn) (law.total cn) (law.coinUniform cn nonkey) b
  simpa only [class_width50,Nat.cast_pow,Nat.cast_ofNat] using equal

#print axioms uniform_of_atom_bound
#print axioms wallet_full_coordinate_law
end PTOP.R2L
end
