import AspisRRKS3Numeric

/-! RR-KS round 4, arithmetic only.  The campaign expression in the ATTACKER's count `Q`
(the adversary's own reads), where every verifier pass is charged `verifierCharge40` for its row
reads and `capMax` for each of at most 1111 reads of the pass:

  `campRhs4 Q k = kappa (Q + (k+1)*1111) + Q * capMax + k * perSubAtt`,
  `perSubAtt    = verifierCharge40 + 1111 * capMax + 2^-126 + 2^-454`.

`perSubAtt` lies between `31 / 2^100` and `31.7 / 2^100`: a pass is charged about 31 units of
`2^-100`, because `1111 * capMax` is `31.46 / 2^100`.  The comparison with the contract figure
`(Q + k) / 2^100` therefore holds only when `Q` is large against `k`
(`campRhs4_le_work`, `32 k + 1 <= Q`), and fails below `30 k` (`bound_exceeds_work`).  No
probability statement is made in this file. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS4
open AspisR1 AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts AspisPerStep.RowCharge

/-- The per-submission term in the attacker's count. -/
def perSubAtt : ℚ :=
  verifierCharge40 + 1111 * capMax + 1 / (2:ℚ)^126 + 1 / (2:ℚ)^454

/-- The campaign expression in the attacker's count. -/
def campRhs4 (Q k : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q + (k + 1) * 1111) + (Q : ℚ) * capMax + (k : ℚ) * perSubAtt

theorem perSubAtt_le : perSubAtt ≤ 317 / (10 * 2^100) := by
  have hc := AspisNumeric.capMax_le_tight
  have hv := AspisNumeric.verifierCharge40_le_tight
  have ht := AspisNumeric.scan_le
  unfold perSubAtt
  generalize 1 / (2:ℚ)^454 = T at ht ⊢
  norm_num at hc hv ht ⊢
  linarith

theorem perSubAtt_ge : 31 / (2:ℚ)^100 ≤ perSubAtt := by
  have hc := AspisNumeric.capMax_ge
  have hv := AspisNumeric.verifierCharge40_ge
  unfold perSubAtt
  have h1 : (0:ℚ) ≤ 1 / (2:ℚ)^126 := by positivity
  have h2 : (0:ℚ) ≤ 1 / (2:ℚ)^454 := by positivity
  generalize 1 / (2:ℚ)^126 = S at h1 ⊢
  generalize 1 / (2:ℚ)^454 = T at h2 ⊢
  norm_num at hc hv ⊢
  linarith

theorem kappa_nonneg4 (n : Nat) : 0 ≤ BinCombinedMerkleCollision.kappa n := by
  unfold BinCombinedMerkleCollision.kappa
  positivity

theorem campRhs4_le (Q k : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100) :
    campRhs4 Q k ≤ ((3 / 100 : ℚ) * Q + 32 * k + 1 / 10) / 2^100 := by
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have hq : (Q:ℚ) ≤ 2^100 := by exact_mod_cast hQ
  have hkk : (k:ℚ) ≤ 2^100 := by exact_mod_cast hk
  have hc := AspisNumeric.capMax_le_tight
  have hps := perSubAtt_le
  unfold campRhs4 BinCombinedMerkleCollision.kappa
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
  have h3 : (k:ℚ) * perSubAtt ≤ (k:ℚ) * (317 / (10 * 2^100)) :=
    mul_le_mul_of_nonneg_left hps hk0
  have f1 : (0:ℚ) ≤ 3 / (100 * 2^100) - 6 / 2^145 - 9063 / (10000 * 2^105) := by norm_num
  have f2 : (0:ℚ) ≤ 32 / 2^100 - 6666 / 2^145 - 317 / (10 * 2^100) := by norm_num
  have f3 : (0:ℚ) ≤ 1 / (10 * 2^100) - 6666 / 2^145 := by norm_num
  have g1 := mul_nonneg hq0 f1
  have g2 := mul_nonneg hk0 f2
  have e3 : (((3 / 100 : ℚ) * Q + 32 * k + 1 / 10) / 2^100) =
      (Q:ℚ) * (3 / (100 * 2^100)) + (k:ℚ) * (32 / 2^100) + 1 / (10 * 2^100) := by ring
  rw [e3]
  nlinarith

theorem campRhs4_le_work (Q k : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100) (hreg : 32 * k + 1 ≤ Q) :
    campRhs4 Q k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  refine (campRhs4_le Q k hQ hk).trans ?_
  have h : (32 : ℚ) * k + 1 ≤ Q := by exact_mod_cast hreg
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- Where the contract figure is NOT reached by this bound: for `Q < 30 k` the proved expression
exceeds `(Q + k) / 2^100`. -/
theorem bound_exceeds_work (Q k : Nat) (hk : 1 ≤ k) (hQ : Q < 30 * k) :
    ((Q : ℚ) + (k : ℚ)) / 2^100 < campRhs4 Q k := by
  have hk' : (1:ℚ) ≤ k := by exact_mod_cast hk
  have hQ' : (Q:ℚ) < 30 * k := by exact_mod_cast hQ
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have hkap := kappa_nonneg4 (Q + (k + 1) * 1111)
  have hc : 0 ≤ capMax := capMax_nonneg
  have hp := perSubAtt_ge
  have h1 : (0:ℚ) ≤ (Q:ℚ) * capMax := mul_nonneg hq0 hc
  have h2 : (k:ℚ) * (31 / (2:ℚ)^100) ≤ (k:ℚ) * perSubAtt :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  unfold campRhs4
  have hpos : (0:ℚ) < 1 / 2^100 := by positivity
  have e : ((Q : ℚ) + (k : ℚ)) / 2^100 = ((Q:ℚ) + k) * (1 / 2^100) := by ring
  have e2 : (k:ℚ) * (31 / (2:ℚ)^100) = (31 * k) * (1 / 2^100) := by ring
  have h4 : ((Q:ℚ) + k) * (1 / 2^100) < (31 * k) * (1 / 2^100) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  rw [e]
  linarith

theorem work_ge_one (Q k : Nat) (h : 2^100 ≤ Q + k) : (1:ℚ) ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  have h' : (2:ℚ)^100 ≤ (Q:ℚ) + k := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  linarith

#print axioms perSubAtt_le
#print axioms perSubAtt_ge
#print axioms campRhs4_le
#print axioms campRhs4_le_work
#print axioms bound_exceeds_work
#print axioms work_ge_one
end AspisRR.RoundKS4
end
