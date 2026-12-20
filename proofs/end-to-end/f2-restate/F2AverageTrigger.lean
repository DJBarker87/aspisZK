import F2AverageBatch
import F2AverageJoin

/-! Price one optional supplemental batch, after the first 4096-rejection
prefix. A failed fill need not trigger a batch. Any departure from the
weighted reference is charged explicitly in the campaign theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 (Key p8)
open AspisV8R19.OracleResampling (mean)
open PTOP.T1AssemblyPivot (indicator)
attribute [local irreducible] Finset.univ

theorem batch_collision (f : Key → Key) (n : Nat)
    (hr : 15/16 ≤ (uniformLaw Key).mass (rejects f))
    (hn : n = 2^110) :
    3/8 ≤ (uniformLaw (Fin n → Key)).mass (distinctCollision f) := by
  let L := uniformLaw (Fin n → Key)
  have hd := batch_repeat f n hr hn
  have he : L.mass (repeated id) ≤ (n.choose 2 : ℚ) / Fintype.card Key := by
    rw [mass_expectation, expectation_uniform]
    convert AspisRR.Round124.birthday_generic (A := Key) n using 1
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
  have ht : (19/50 : ℚ) ≤ L.mass (distinctCollision f) + (n.choose 2 : ℚ) / Fintype.card Key :=
    hd.trans (hsub.trans (hu.trans (add_le_add le_rfl he)))
  have hdiag : (n.choose 2 : ℚ) / Fintype.card Key ≤ 1/200 := by
    rw [F2WitnessIdeal.card_key_q,hn,Nat.choose_two_right]
    norm_num [p8,MerkleForest.poseidon2DigestCard]
  change 3/8 ≤ L.mass (distinctCollision f)
  linarith only [ht,hdiag]

def trigger (f : Key → Key) (k : Nat) : ℚ := ((uniformLaw Key).mass (rejects f)) ^ k

def batchHit (f : Key → Key) (k n : Nat) : ℚ :=
  trigger f k * (uniformLaw (Fin n → Key)).mass (distinctCollision f)

theorem trigger_tail (f : Key → Key) (k n : Nat) (hk : k = 4096) (hn : n = 2^110) :
    3/8 * trigger f k ≤ batchHit f k n + 3/8 * (1/2^240) := by
  have hp := AspisRR.RealHidden.mass_nonneg (uniformLaw Key) (rejects f)
  have hpos : 0 ≤ trigger f k := pow_nonneg hp _
  by_cases hr : 15/16 ≤ (uniformLaw Key).mass (rejects f)
  · apply le_add_of_le_of_nonneg _ (by norm_num)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (batch_collision f n hr hn) hpos
  apply le_add_of_nonneg_of_le (mul_nonneg hpos (AspisRR.RealHidden.mass_nonneg _ _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold trigger
  apply (pow_le_pow_left₀ hp (le_of_not_ge hr) k).trans
  rw [show k = 16 * 256 by omega, pow_mul]
  apply (pow_le_pow_left₀ (by positivity) (by norm_num : (15/16 : ℚ)^16 ≤ 1/2) 256).trans
  norm_num

theorem trigger_weighted {H : Type} (S : Finset H) (w : H → ℚ) (c : H → Key → Key)
    (hw : ∀ h ∈ S, 0 ≤ w h) (hs : ∑ h ∈ S, w h ≤ 2^21)
    (k n : Nat) (hk : k = 4096) (hn : n = 2^110) :
    3/8 * (∑ h ∈ S, w h * trigger (c h) k) ≤
      (∑ h ∈ S, w h * batchHit (c h) k n) + 3/8 * (1/2^219) := by
  have he : (∑ h ∈ S, w h) * (1/2^240) ≤ 1/2^219 :=
    (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℚ) ≤ 1/2^240)).trans (by norm_num)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num)))
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h hh
  have hm := mul_le_mul_of_nonneg_left (trigger_tail (c h) k n hk hn) (hw h hh)
  linarith only [hm]

theorem trigger_cost (loops calls batch : Nat) (hl : loops ≤ 2^21)
    (hc : calls ≤ loops * 4096) (hb : batch ≤ 2^110) :
    3 * (calls + batch) + 2^109 ≤ 2^112 := by omega

#print axioms batch_collision
#print axioms trigger_tail
#print axioms trigger_weighted
#print axioms trigger_cost
end AspisE2E.F2Average
