import AspisRRKS7Campaign
import AspisRRKS5Numeric

/-! RR-KS round 7, arithmetic and the D4 derivation in terms of the expected pass weight.

For `P` with `PassExpected P` (module `AspisRRKS7Campaign`) and `P <= pi / 2^100`:

* `campRhs7_le`: `campRhs7 P Q k <= ((3/100) Q + (pi + 1/1000) k + 1/10) / 2^100`
  (for `Q, k <= 2^100`);
* `campaign_D4_attacker3`: the win probability is at most `(Q + k) / 2^100`, `t = Q + k`, whenever
  `(pi - 999/1000) k + 1/10 <= (97/100) Q`;
* `campaign_D4_all`: for `pi <= 899/1000` and every `k >= 1`, every `Q`: the same, no condition on
  `Q` beyond the count `hadv`.  So D4 for every `Q_tot <= 2^150` and `k >= 1` follows exactly from a
  pass bound of at most `0.899 / 2^100`; and for a larger `pi` the displayed regime is the remaining
  condition.
* `pass_expected_pathwise`'s value `verifierCharge40 + 909 capMax` has `pi = 25.9` (`passPath_le`),
  giving the regime of round 5 (`campaign_D4_pathwise`).
* `passTarget`: ARITHMETIC ONLY. The value `verifierCharge40 + 66 capMax + 909 (23/1024 + 1/256) capMax`
  (at most `2.7 / 2^100`, `passTarget_le`) is what a pass-level lemma would give if at most 66 node
  reads of a pass consumed answers the attacker had read before and every other node read consumed a
  fresh answer.  `PassExpected passTarget` is NOT proved; `passTarget_regime` only says what D4 would
  need if it were.  No bit figure. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS7
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts AspisPerStep.RowCharge
open AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS5

theorem campRhs7_le (P π : ℚ) (hP : P ≤ π / 2^100) (Q k : Nat) (hQ : Q ≤ 2^100)
    (hk : k ≤ 2^100) :
    campRhs7 P Q k ≤ ((3 / 100 : ℚ) * Q + (π + 1 / 1000) * k + 1 / 10) / 2^100 := by
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have hq : (Q:ℚ) ≤ 2^100 := by exact_mod_cast hQ
  have hkk : (k:ℚ) ≤ 2^100 := by exact_mod_cast hk
  have hc := AspisNumeric.capMax_le_tight
  have ht := AspisNumeric.scan_le
  unfold campRhs7 perSub7 BinCombinedMerkleCollision.kappa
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
  have h3 : (k:ℚ) * P ≤ (k:ℚ) * (π / 2^100) := mul_le_mul_of_nonneg_left hP hk0
  have h4 : (k:ℚ) * (1 / (2:ℚ)^454) ≤ (k:ℚ) * (1 / (2:ℚ)^126) :=
    mul_le_mul_of_nonneg_left ht hk0
  have f1 : (0:ℚ) ≤ 3 / (100 * 2^100) - 6 / 2^145 - 9063 / (10000 * 2^105) := by norm_num
  have f2 : (0:ℚ) ≤ 1 / (1000 * 2^100) - 6666 / 2^145 - 2 / 2^126 := by norm_num
  have f3 : (0:ℚ) ≤ 1 / (10 * 2^100) - 6666 / 2^145 := by norm_num
  have g1 := mul_nonneg hq0 f1
  have g2 := mul_nonneg hk0 f2
  have e3 : (((3 / 100 : ℚ) * Q + (π + 1 / 1000) * k + 1 / 10) / 2^100) =
      (Q:ℚ) * (3 / (100 * 2^100)) + (k:ℚ) * (π / 2^100) + (k:ℚ) * (1 / (1000 * 2^100)) +
        1 / (10 * 2^100) := by ring
  rw [e3]
  nlinarith

theorem campRhs7_le_work (P π : ℚ) (hP : P ≤ π / 2^100) (Q k : Nat) (hQ : Q ≤ 2^100)
    (hk : k ≤ 2^100) (hreg : (π - 999 / 1000) * k + 1 / 10 ≤ (97 / 100) * Q) :
    campRhs7 P Q k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  refine (campRhs7_le P π hP Q k hQ hk).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- D4 in the attacker's count, `t = Q + k`, from a pass bound `P <= pi / 2^100`: the win
probability is at most `t / 2^100` whenever `(pi - 999/1000) k + 1/10 <= (97/100) Q`. -/
theorem campaign_D4_attacker3 (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (P π : ℚ)
    (hP : PassExpected P) (hπ : P ≤ π / 2^100)
    (hreg : (π - 999 / 1000) * k + 1 / 10 ≤ (97 / 100) * Q)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  by_cases hbig : 2^100 ≤ Q + k
  · exact (campaignWin_le_one D A k).trans (work_ge_one Q k hbig)
  · have hQ : Q ≤ 2^100 := by omega
    have hk : k ≤ 2^100 := by omega
    have h := campaign_attacker_count3_scan D A k Q P hP hadv
    have hs : (0 : ℚ) ≤ (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) :=
      mul_nonneg (Nat.cast_nonneg _) queryScan_nonneg
    exact (by linarith : campaignWin D AspisR33.dV_aspisR33 A k ≤ campRhs7 P Q k).trans
      (campRhs7_le_work P π hπ Q k hQ hk hreg)

/-- For a pass bound of at most `0.899 / 2^100`, D4 holds for every `Q` and every `k >= 1`. -/
theorem campaign_D4_all (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (P π : ℚ)
    (hP : PassExpected P) (hπ : P ≤ π / 2^100) (hπ' : π ≤ 899 / 1000) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  apply campaign_D4_attacker3 D A k Q P π hP hπ _ hadv
  have hk' : (1:ℚ) ≤ k := by exact_mod_cast hk1
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  nlinarith

theorem passPath_le : verifierCharge40 + 909 * capMax ≤ (259 / 10 : ℚ) / 2^100 := by
  have hc := AspisNumeric.capMax_le_tight
  have hv := AspisNumeric.verifierCharge40_le_tight
  norm_num at hc hv ⊢
  linarith

/-- The round 5 regime, as an instance of the expected-weight theorem. -/
theorem campaign_D4_pathwise (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hreg : (259 / 10 - 999 / 1000 : ℚ) * k + 1 / 10 ≤ (97 / 100) * Q)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 :=
  campaign_D4_attacker3 D A k Q _ (259 / 10) pass_expected_pathwise passPath_le hreg hadv

/-- ARITHMETIC ONLY: the pass weight a pass-level lemma would give if at most 66 node reads consumed
an answer the attacker had read before and every other node read consumed a fresh answer
(`(23/1024) capMax` for a digest-right read, `capMax / 256` for a digest-left read, both charged). -/
def passTarget : ℚ :=
  verifierCharge40 + 66 * capMax + 909 * ((23 / 1024 + 1 / 256) * capMax)

theorem passTarget_le : passTarget ≤ (27 / 10 : ℚ) / 2^100 := by
  have hc := AspisNumeric.capMax_le_tight
  have hv := AspisNumeric.verifierCharge40_le_tight
  unfold passTarget
  norm_num at hc hv ⊢
  linarith

theorem passTarget_ge : (26 / 10 : ℚ) / 2^100 ≤ passTarget := by
  have hc := AspisNumeric.capMax_ge
  have hv := AspisNumeric.verifierCharge40_ge
  unfold passTarget
  norm_num at hc hv ⊢
  linarith

/-- What D4 would need at `passTarget` (not a probability statement). -/
theorem passTarget_regime (Q k : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hreg : (1701 / 1000 : ℚ) * k + 1 / 10 ≤ (97 / 100) * Q) :
    campRhs7 passTarget Q k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  apply campRhs7_le_work passTarget (27 / 10) passTarget_le Q k hQ hk
  linarith

/-- Below the regime the expression exceeds the contract figure: for `P >= 2.6 / 2^100` and
`Q + 1 < 1.5 k` the displayed bound is above `(Q + k) / 2^100`. -/
theorem campRhs7_exceeds (P : ℚ) (hP : (26 / 10 : ℚ) / 2^100 ≤ P) (Q k : Nat) (hk : 1 ≤ k)
    (hQ : (Q : ℚ) < (15 / 10) * k) :
    ((Q : ℚ) + (k : ℚ)) / 2^100 < campRhs7 P Q k := by
  have hk' : (1:ℚ) ≤ k := by exact_mod_cast hk
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have hkap := AspisRR.RoundKS4.kappa_nonneg4 (Q + (k + 1) * 1111)
  have hc : 0 ≤ capMax := capMax_nonneg
  have h1 : (0:ℚ) ≤ (Q:ℚ) * capMax := mul_nonneg hq0 hc
  have h2 : (k:ℚ) * ((26 / 10 : ℚ) / 2^100) ≤ (k:ℚ) * P :=
    mul_le_mul_of_nonneg_left hP (by linarith)
  have h5 : (0:ℚ) ≤ (k:ℚ) * (1 / (2:ℚ)^126 + 1 / (2:ℚ)^454) := by positivity
  unfold campRhs7 perSub7
  have hpos : (0:ℚ) < 1 / 2^100 := by positivity
  have e : ((Q : ℚ) + (k : ℚ)) / 2^100 = ((Q:ℚ) + k) * (1 / 2^100) := by ring
  have e2 : (k:ℚ) * ((26 / 10 : ℚ) / 2^100) = (2.6 * k) * (1 / 2^100) := by ring
  have h4 : ((Q:ℚ) + k) * (1 / 2^100) < (2.6 * k) * (1 / 2^100) :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  rw [e]
  nlinarith

#print axioms campRhs7_le
#print axioms campRhs7_le_work
#print axioms campaign_D4_attacker3
#print axioms campaign_D4_all
#print axioms passPath_le
#print axioms campaign_D4_pathwise
#print axioms passTarget_le
#print axioms passTarget_ge
#print axioms passTarget_regime
#print axioms campRhs7_exceeds
end AspisRR.RoundKS7
end
