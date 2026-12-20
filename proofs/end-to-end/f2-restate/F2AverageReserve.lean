import F2AverageOriginal

/-! Reassign the optional probe allowance to scanning longer prefixes.
Neither a new collision event nor a new hash distribution is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1
open UtxoConservation (epsP2Coll)
open PTOP.T1AssemblyPivot (indicator)

theorem block_tail (r : ℚ) (d : Nat) (hr : 0 ≤ r)
    (hd : 1 ≤ (d : ℚ) * (16 * (1-r))) :
    r^(d*512) ≤ (16/17 : ℚ)^512 := by
  have h : 0 ≤ 1-r := by
    by_contra! hn
    have e := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) d)
      (show 16*(1-r) ≤ 0 by linarith)
    linarith
  have b : 17/16 ≤ (1+(1-r))^d :=
    le_trans (by linarith only [hd] : 17/16 ≤ 1 + (d:ℚ)*(1-r))
      (one_add_mul_le_pow (by linarith) d)
  have c : r^d * (17/16) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left b (pow_nonneg hr d)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hr (by linarith)) (by nlinarith [sq_nonneg (1-r)])
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hr d) (by linarith only [c]) _

def scarce (d : Nat) (a : Tuple) :=
  (d:ℚ) * (16 * (1 - (uniformLaw Key).mass (rejects a.commit))) < 1

def regular {I : Type} (d : Nat) (a : Record I) := marked a ∧ ¬ scarce d (tupleOf a)

theorem regular_mass {I : Type} {m d : Nat} {Phi : Law (Record I)}
    (g : Generated (d*512) m Phi) :
    Phi.mass (regular d) ≤ m * (16/17 : ℚ)^512 := by
  rw [mass_expectation]
  induction g with
  | done m out =>
    rw [expectation_push]
    simp [indicator,regular,marked,expectation_const]
    positivity
  | mix m L next h ih =>
    rw [expectation_bind]
    exact expectation_le_const _ _ _ ih
  | slot m fuel a ok after next h ih =>
    let q : ℚ := (16/17)^512
    let E := fun t => fired (d*512) a ok t ∧ ¬ scarce d a
    have he : (ManySpend.PublicSampler.tapeLaw referenceFill fuel).mass E ≤ q := by
      by_cases hs : scarce d a
      · rw [mass_expectation]
        simp [E,hs,indicator,expectation_const]
        unfold q
        positivity
      apply (AspisRR.RealDelivered.mass_mono_support _ _ (fired (d*512) a ok)
        (fun _ _ e => e.1)).trans
      exact (available_prefix_le fuel _ a.commit ok).trans
        (block_tail _ d (AspisRR.RealHidden.mass_nonneg _ _) (le_of_not_gt hs))
    rw [expectation_bind]
    apply le_trans (b := expectation (ManySpend.PublicSampler.tapeLaw referenceFill fuel)
      (fun t => m*q + indicator (E t)))
    · apply expectation_mono
      intro t
      by_cases ht : fired (d*512) a ok t
      · rw [ite_eq_left ht,expectation_push]
        simp [regular,marked,tupleOf,E,ht,expectation_const]
        unfold q
        positivity
      · simp only [E,ht,false_and,indicator,ite_false,add_zero]
        exact ih t ht
    · rw [expectation_add,expectation_const,← mass_expectation,Nat.cast_succ]
      rw [add_mul,one_mul]
      exact add_le_add le_rfl he

set_option exponentiation.threshold 512 in
theorem reserve (N m : Nat) (hn : 3*2^110 ≤ N) (hm : m ≤ 2^21) :
    (m:ℚ) * (16/17 : ℚ)^512 ≤ 5/3 * epsP2Coll N := by
  have hl : (3*2^110 : ℚ) ≤ N := by exact_mod_cast hn
  have hq := pow_le_pow_left₀ (by norm_num) hl 2
  have hu : (m:ℚ) ≤ 2^21 := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℚ) ≤ (16/17)^512)).trans
  norm_num [epsP2Coll,MerkleForest.poseidon2BirthdayBound,MerkleForest.poseidon2DigestCard]
  linarith only [hq]

theorem reassign (m : Nat) (hm : m ≤ 2^21) :
    3*(m*(2^80*512)) ≤ 3*(m*4096 + 2^110) := by omega

#print axioms block_tail
#print axioms regular_mass
#print axioms reserve
#print axioms reassign
end AspisE2E.F2Average
