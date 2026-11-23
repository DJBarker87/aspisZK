import AspisNumeric

/-! RR-KS round 3, arithmetic only.  The white-box campaign expression

  `campRhs N k = kappa (N + 1111) + N * capMax + k * (verifierCharge40 + 2^-126 + 2^-454)`

and its comparison with the owner's additive form `(N + k) / 2^100`.  No probability statement
is made in this file.  The terms are classified as SHARED (a function of the log length `N`) and
PER-VERIFICATION (a constant paid once per submission). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS3
open AspisR1 AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts AspisPerStep.RowCharge

/-- SHARED terms of the per-proof endpoint: driven by the oracle log (collision at the log
length plus the verifier's reads, and one `capMax` per read of the log). -/
def sharedTerm (N : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (N + 1111) + (N : ℚ) * capMax

/-- PER-VERIFICATION terms of the per-proof endpoint: charged once per verification pass
(the verifier-row charge, the extractor-bank abort, the query-scan failure); no dependence on
the adversary's queries. -/
def perVerTerm : ℚ := verifierCharge40 + 1 / (2:ℚ)^126 + 1 / (2:ℚ)^454

/-- The white-box campaign expression: shared terms once at the total log length, the
per-verification terms once per submission. -/
def campRhs (N k : Nat) : ℚ := sharedTerm N + (k : ℚ) * perVerTerm

/-- The per-proof endpoint `AspisNumeric.rhs` is the shared terms plus one set of
per-verification terms. -/
theorem rhs_split (Q : Nat) : AspisNumeric.rhs Q = sharedTerm Q + perVerTerm := by
  unfold AspisNumeric.rhs sharedTerm perVerTerm
  ring

/-- One submission: the campaign expression is the per-proof endpoint. -/
theorem campRhs_one (N : Nat) : campRhs N 1 = AspisNumeric.rhs N := by
  rw [rhs_split]; unfold campRhs; push_cast; ring

/-- The per-verification terms are `Q`-free, and the shared terms do not contain a
per-verification constant: the split is by dependence on the log length. -/
theorem sharedTerm_zero : sharedTerm 0 = BinCombinedMerkleCollision.kappa 1111 := by
  unfold sharedTerm; simp

theorem perVerTerm_le : perVerTerm ≤ 152 / (1000 * 2^100) := by
  have hv := AspisNumeric.verifierCharge40_le
  have h1 : 1 / (2:ℚ)^126 ≤ 1 / 2^126 := le_refl _
  have h2 := AspisNumeric.scan_le
  unfold perVerTerm
  generalize 1 / (2:ℚ)^454 = T at h2 ⊢
  norm_num at hv h2 ⊢
  linarith

theorem perVerTerm_nonneg : 0 ≤ perVerTerm := by
  have hv := AspisNumeric.verifierCharge40_ge
  unfold perVerTerm
  have : (0:ℚ) ≤ 150 / (1000 * 2^100) := by positivity
  have h1 : (0:ℚ) ≤ 1 / (2:ℚ)^126 := by positivity
  have h2 : (0:ℚ) ≤ 1 / (2:ℚ)^454 := by positivity
  linarith

/-- The campaign expression against the work form, with the margin: the first submission costs
one unit, each further submission at most `152/1000` of a unit. -/
theorem campRhs_le_margin (N k : Nat) (hk : 1 ≤ k) (hN : N ≤ 2^150) :
    campRhs N k ≤ (((N : ℚ) + 1) + ((k : ℚ) - 1) * (152 / 1000)) / 2^100 := by
  have h1 := AspisNumeric.rhs_per_query N hN
  have h2 := perVerTerm_le
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hsplit := rhs_split N
  unfold campRhs
  have e : sharedTerm N + (k : ℚ) * perVerTerm =
      (sharedTerm N + perVerTerm) + ((k : ℚ) - 1) * perVerTerm := by ring
  rw [e, ← hsplit]
  have h3 : ((k : ℚ) - 1) * perVerTerm ≤ ((k : ℚ) - 1) * (152 / (1000 * 2^100)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have e2 : (((N : ℚ) + 1) + ((k : ℚ) - 1) * (152 / 1000)) / 2^100 =
      ((N : ℚ) + 1) / 2^100 + ((k : ℚ) - 1) * (152 / (1000 * 2^100)) := by ring
  rw [e2]
  linarith

/-- THE ADDITIVE FORM: `campRhs N k <= (N + k) / 2^100` for `1 <= k` and `N <= 2^150`. -/
theorem campRhs_le_work (N k : Nat) (hk : 1 ≤ k) (hN : N ≤ 2^150) :
    campRhs N k ≤ ((N : ℚ) + (k : ℚ)) / 2^100 := by
  refine (campRhs_le_margin N k hk hN).trans ?_
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem campRhs_pos (N k : Nat) (hk : 1 ≤ k) : 0 < campRhs N k := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hs : 0 ≤ sharedTerm N := by
    unfold sharedTerm BinCombinedMerkleCollision.kappa
    have : 0 ≤ capMax := AspisPerStep.RowStarts.capMax_nonneg
    positivity
  have hv := AspisNumeric.verifierCharge40_ge
  have hp : 0 < perVerTerm := by
    unfold perVerTerm
    have : (0:ℚ) < 150 / (1000 * 2^100) := by positivity
    have h1 : (0:ℚ) ≤ 1 / (2:ℚ)^126 := by positivity
    have h2 : (0:ℚ) ≤ 1 / (2:ℚ)^454 := by positivity
    linarith
  unfold campRhs
  positivity

/-- D4 at the campaign endpoint: with `t = N + k` and `eps = campRhs N k`, `t / eps >= 2^100`. -/
theorem d4_ratio (N k : Nat) (hk : 1 ≤ k) (hN : N ≤ 2^150) :
    (2:ℚ)^100 ≤ ((N : ℚ) + (k : ℚ)) / campRhs N k := by
  have hp := campRhs_pos N k hk
  rw [le_div_iff₀ hp]
  have h := campRhs_le_work N k hk hN
  rw [le_div_iff₀ (by positivity : (0:ℚ) < 2^100)] at h
  linarith

#print axioms rhs_split
#print axioms campRhs_one
#print axioms perVerTerm_le
#print axioms campRhs_le_margin
#print axioms campRhs_le_work
#print axioms campRhs_pos
#print axioms d4_ratio
end AspisRR.RoundKS3
end
