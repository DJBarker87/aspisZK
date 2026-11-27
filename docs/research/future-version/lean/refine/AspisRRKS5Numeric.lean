import AspisRRKS4Numeric

/-! RR-KS round 5, arithmetic only.  The campaign expression in the attacker's count `Q` when
every verifier pass is charged `verifierCharge40` for its row reads and `capMax` for each of at
most 909 NODE reads of the Merkle part (the leaf reads being rejected by the decoder):

  `campRhs5 Q k = kappa (Q + (k+1)*1111) + Q * capMax + k * perSub5`,
  `perSub5      = verifierCharge40 + 909 * capMax + 2^-126 + 2^-454`.

`perSub5` lies between `25.8 / 2^100` and `25.9 / 2^100`.  The comparison with the contract
figure `(Q + k) / 2^100` therefore holds when `26 k + 1 <= Q` (`campRhs5_le_work`) and fails
below `24 k` (`bound5_exceeds_work`).  No probability statement is made in this file. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS5
open AspisR1 AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts AspisPerStep.RowCharge
open AspisRR.RoundKS4

/-- The per-submission term with the leaf reads rejected. -/
def perSub5 : ℚ :=
  verifierCharge40 + 909 * capMax + 1 / (2:ℚ)^126 + 1 / (2:ℚ)^454

/-- The campaign expression in the attacker's count. -/
def campRhs5 (Q k : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q + (k + 1) * 1111) + (Q : ℚ) * capMax + (k : ℚ) * perSub5

theorem perSub5_le : perSub5 ≤ 259 / (10 * 2^100) := by
  have hc := AspisNumeric.capMax_le_tight
  have hv := AspisNumeric.verifierCharge40_le_tight
  have ht := AspisNumeric.scan_le
  unfold perSub5
  generalize 1 / (2:ℚ)^454 = T at ht ⊢
  norm_num at hc hv ht ⊢
  linarith

theorem perSub5_ge : 258 / (10 * (2:ℚ)^100) ≤ perSub5 := by
  have hc := AspisNumeric.capMax_ge
  have hv := AspisNumeric.verifierCharge40_ge
  unfold perSub5
  have h1 : (0:ℚ) ≤ 1 / (2:ℚ)^126 := by positivity
  have h2 : (0:ℚ) ≤ 1 / (2:ℚ)^454 := by positivity
  generalize 1 / (2:ℚ)^126 = S at h1 ⊢
  generalize 1 / (2:ℚ)^454 = T at h2 ⊢
  norm_num at hc hv ⊢
  linarith

theorem campRhs5_le (Q k : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100) :
    campRhs5 Q k ≤ ((3 / 100 : ℚ) * Q + 26 * k + 1 / 10) / 2^100 := by
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have hq : (Q:ℚ) ≤ 2^100 := by exact_mod_cast hQ
  have hkk : (k:ℚ) ≤ 2^100 := by exact_mod_cast hk
  have hc := AspisNumeric.capMax_le_tight
  have hps := perSub5_le
  unfold campRhs5 BinCombinedMerkleCollision.kappa
  push_cast
  have hx0 : (0:ℚ) ≤ (Q:ℚ) + ((k:ℚ) + 1) * 1111 := by positivity
  have hx1 : (Q:ℚ) + ((k:ℚ) + 1) * 1111 ≤ 2^111 := by
    have : (2:ℚ)^111 = 2048 * 2^100 := by norm_num
    rw [this]
    nlinarith
  have hxx : ((Q:ℚ) + ((k:ℚ) + 1) * 1111)^2 ≤ ((Q:ℚ) + ((k:ℚ) + 1) * 1111) * 2^111 := by
    nlinarith
  have hkap : 6 * ((Q:ℚ) + ((k:ℚ) + 1) * 1111)^2 / (256^32 : ℚ) ≤
      ((Q:ℚ) + ((k:ℚ) + 1) * 1111) * (6 / 2^145) := by
    have e : (256^32 : ℚ) = 2^256 := by norm_num
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : ((Q:ℚ) + ((k:ℚ) + 1) * 1111) * (6 / 2^145) * 2^256 =
        6 * (((Q:ℚ) + ((k:ℚ) + 1) * 1111) * 2^111) := by ring
    rw [e2]
    nlinarith
  have h2 : (Q:ℚ) * capMax ≤ (Q:ℚ) * (9063 / (10000 * 2^105)) :=
    mul_le_mul_of_nonneg_left hc hq0
  have h3 : (k:ℚ) * perSub5 ≤ (k:ℚ) * (259 / (10 * 2^100)) :=
    mul_le_mul_of_nonneg_left hps hk0
  have f1 : (0:ℚ) ≤ 3 / (100 * 2^100) - 6 / 2^145 - 9063 / (10000 * 2^105) := by norm_num
  have f2 : (0:ℚ) ≤ 26 / 2^100 - 6666 / 2^145 - 259 / (10 * 2^100) := by norm_num
  have f3 : (0:ℚ) ≤ 1 / (10 * 2^100) - 6666 / 2^145 := by norm_num
  have g1 := mul_nonneg hq0 f1
  have g2 := mul_nonneg hk0 f2
  have e3 : (((3 / 100 : ℚ) * Q + 26 * k + 1 / 10) / 2^100) =
      (Q:ℚ) * (3 / (100 * 2^100)) + (k:ℚ) * (26 / 2^100) + 1 / (10 * 2^100) := by ring
  rw [e3]
  nlinarith

theorem campRhs5_le_work (Q k : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100) (hreg : 26 * k + 1 ≤ Q) :
    campRhs5 Q k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  refine (campRhs5_le Q k hQ hk).trans ?_
  have h : (26 : ℚ) * k + 1 ≤ Q := by exact_mod_cast hreg
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- Where the contract figure is NOT reached by this bound: for `Q < 24 k` the proved expression
exceeds `(Q + k) / 2^100`. -/
theorem bound5_exceeds_work (Q k : Nat) (hk : 1 ≤ k) (hQ : Q < 24 * k) :
    ((Q : ℚ) + (k : ℚ)) / 2^100 < campRhs5 Q k := by
  have hk' : (1:ℚ) ≤ k := by exact_mod_cast hk
  have hQ' : (Q:ℚ) < 24 * k := by exact_mod_cast hQ
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have hkap := kappa_nonneg4 (Q + (k + 1) * 1111)
  have hc : 0 ≤ capMax := capMax_nonneg
  have hp := perSub5_ge
  have h1 : (0:ℚ) ≤ (Q:ℚ) * capMax := mul_nonneg hq0 hc
  have h2 : (k:ℚ) * (258 / (10 * (2:ℚ)^100)) ≤ (k:ℚ) * perSub5 :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  unfold campRhs5
  have hpos : (0:ℚ) < 1 / 2^100 := by positivity
  have e : ((Q : ℚ) + (k : ℚ)) / 2^100 = ((Q:ℚ) + k) * (1 / 2^100) := by ring
  have e2 : (k:ℚ) * (258 / (10 * (2:ℚ)^100)) = (25.8 * k) * (1 / 2^100) := by ring
  have h4 : ((Q:ℚ) + k) * (1 / 2^100) < (25.8 * k) * (1 / 2^100) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  rw [e]
  linarith

#print axioms perSub5_le
#print axioms perSub5_ge
#print axioms campRhs5_le
#print axioms campRhs5_le_work
#print axioms bound5_exceeds_work
end AspisRR.RoundKS5
end
