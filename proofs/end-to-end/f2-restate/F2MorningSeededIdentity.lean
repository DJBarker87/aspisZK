import F2MorningSaltSampler

/-! Exact uniformity is impossible for a deterministic key derived from
one uniformly sampled 32-byte seed. Count seed preimages symbolically. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open scoped BigOperators
open Classical HonestCall ManySpend.FiniteLaw AspisE2E.F2Keyed
open AspisE2E.MerkleForest (poseidon2DigestCard)
open AspisE2E.WitnessHardnessN1
open AspisE2E.F2WitnessIdeal (mass_true)
open PTOP.PrivacyGame (average)
open PTOP.T1AssemblyPivot (indicator)

attribute [local irreducible] Finset.univ

abbrev IdentitySeed := Fin (2 ^ 256)

theorem keyCard_not_dvd_identitySeedCount : ¬ poseidon2DigestCard ∣ 2 ^ 256 := by
  have hOdd : Odd poseidon2DigestCard := by
    change Odd ((2 ^ 31 - 1 : Nat) ^ 8)
    exact (Nat.odd_iff.mpr (by norm_num : (2 ^ 31 - 1 : Nat) % 2 = 1)).pow
  have hGt : 1 < poseidon2DigestCard := by
    unfold poseidon2DigestCard
    norm_num
  intro hDvd
  obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hDvd
  cases n with
  | zero =>
    rw [hn, pow_zero] at hGt
    exact (lt_irrefl 1) hGt
  | succ n =>
    have hMod := Nat.odd_iff.mp hOdd
    rw [hn, pow_succ] at hMod
    simp at hMod

private theorem card_dvd_of_uniform_fibre {count total : Nat} (hTotal : 0 < total)
    (h : (count : ℚ) / (total : ℚ) = 1 / p8) :
    poseidon2DigestCard ∣ total := by
  have hTotal' : (total : ℚ) ≠ 0 := by exact_mod_cast hTotal.ne'
  have he := (div_eq_div_iff hTotal' p8_pos.ne').mp h
  simp only [one_mul, p8] at he
  refine ⟨count, ?_⟩
  exact_mod_cast (he.symm.trans (mul_comm _ _))

theorem uniformLaw_mass_card {A : Type} [Fintype A] [Nonempty A] (E : A → Prop) :
    (uniformLaw A).mass E = ((Finset.univ.filter E).card : ℚ) / Fintype.card A := by
  rw [mass_expectation, expectation_uniform]
  unfold average
  congr 1
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A failed seed derivation may be represented by `none`. Without
conditioning, each successful key still has an integer number of seeds. -/
theorem seededIdentity_outcome_mass_ne_uniform
    (derive : IdentitySeed → Option Key) (k : Key) :
    (uniformLaw IdentitySeed).mass (fun seed => derive seed = some k) ≠ 1 / p8 := by
  intro h
  rw [uniformLaw_mass_card, Fintype.card_fin] at h
  exact keyCard_not_dvd_identitySeedCount (card_dvd_of_uniform_fibre (by positivity) h)

/-- Exact key uniformity fails even when the derivation always returns. -/
theorem seededIdentity_no_exact_uniform {A : Type}
    (derive : IdentitySeed → Key) (aux : IdentitySeed → A) :
    ¬ KeyUniformIndep (uniformLaw IdentitySeed) derive aux := by
  intro h
  let k : Key := fun _ => 0
  apply seededIdentity_outcome_mass_ne_uniform (some ∘ derive) k
  simpa only [and_true, mass_true, Function.comp_apply, Option.some.injEq] using h k (fun _ => True)

/-- Arbitrary additional tape coordinates or conditional oracle draws
do not change this obstruction when the challenged key is the fixed
derivation of a uniformly distributed seed coordinate. -/
theorem sigmaD_seededIdentity_no_exact_uniform {I A : Type} {D : I → Type}
    (Phi : Law I) (L : ∀ i, Law (D i)) (seed : I → IdentitySeed)
    (hSeed : ∀ E : IdentitySeed → Prop,
      Phi.mass (fun i => E (seed i)) = (uniformLaw IdentitySeed).mass E)
    (derive : IdentitySeed → Key) (aux : (Σ i, D i) → A) :
    ¬ KeyUniformIndep (Law.sigmaD Phi L)
      (fun ω => derive (seed ω.1)) aux := by
  intro hU
  let k : Key := fun _ => 0
  have hm := sigmaD_traceUniform_marginal Phi L (fun i => derive (seed i)) aux hU k
  rw [hSeed (fun s => derive s = k)] at hm
  apply seededIdentity_outcome_mass_ne_uniform (some ∘ derive) k
  simpa only [Function.comp_apply, Option.some.injEq] using hm

/-- Conditioning on success changes the denominator. Exact uniformity
requires the successful seed count to be a multiple of the key count. -/
theorem seededIdentity_acceptedCount_dvd_of_uniform
    (derive : IdentitySeed → Option Key) (k : Key)
    (hPositive : 0 < (Finset.univ.filter (fun seed => (derive seed).isSome)).card)
    (h : ((Finset.univ.filter (fun seed => derive seed = some k)).card : ℚ) /
      ((Finset.univ.filter (fun seed => (derive seed).isSome)).card : ℚ) = 1 / p8) :
    poseidon2DigestCard ∣ (Finset.univ.filter (fun seed => (derive seed).isSome)).card :=
  card_dvd_of_uniform_fibre hPositive h

#print axioms keyCard_not_dvd_identitySeedCount
#print axioms seededIdentity_outcome_mass_ne_uniform
#print axioms seededIdentity_no_exact_uniform
#print axioms sigmaD_seededIdentity_no_exact_uniform
#print axioms seededIdentity_acceptedCount_dvd_of_uniform
end AspisE2E.F2Morning
