import Cost3.ByteExtractor
import Cost2.Security

/-!
# Security bounds for the scaled-layout and self-contained byte-oracle extractors (`Cost3/Security.lean`)

This module derives security bounds for both Cost3 extractors:
- `extractCampaignV3M` (grouped RO / shared trie): `C_log = 513`, `C_acc3 = 99,014,690,126`;
- `extractByteCampaignV3M` (self-contained byte oracle, indexing `z` and replaying transcripts
  functionally inside `CostM`): `C_log_byte = 5,912`, `C_acc_byte = 99,014,419,355`.

It proves:
1. composition with `V2.Sound.campaign` (`campaign_security_with_extractor3`), with the scaled
   byte-oracle theorem (`byteOracle_security_with_extractor3`), and with the self-contained
   byte-oracle theorem `v2_costed_full_byteOracle` (`full_byteOracle_security_with_extractor3`);
2. `byteOracleBound3_le_combined`: the byte-oracle bound exceeds the campaign bound by at
   most `Q * readLimit / 2^95`, using `factor - 1 < 2^-95` (`factor_small`);
3. every row of the security table for all three bounds (`combinedBoundShared3`,
   `byteOracleBound3`, and `fullByteOracleBound3`), plus `k = 2^116` multi-extraction with `U`.
-/

namespace V2.Cost3.Security

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.GeomDec V2.Cost V2.Cost2 V2.Cost2.Security V2.Cost3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Proved per-acceptance extraction cost on the scaled layout. -/
def C_acc3 : ℕ := perAcceptanceCost3.total

theorem C_acc3_eq : C_acc3 = 99014690126 := perAcceptanceCost3_exact.2.2

/-- Total proved work of `extractCampaignV3M` on a log of at most `Q + A + 1369 k` entries. -/
def extractorWorkShared3 (Q A k : ℕ) : ℕ :=
  C_log * totalOracleCalls Q A k + C_acc3 * k

def reductionWorkShared3 (Q A k U : ℕ) : ℕ :=
  U + extractorWorkShared3 Q A k

/-- Campaign bound (`Sound.Campaign` plus the Poseidon2 term at the scaled extractor's work). -/
def combinedBoundShared3 (Q A k h U : ℕ) : ℚ :=
  (Q : ℚ) * readLimit + (k : ℚ) * submitLimit +
    J (totalOracleCalls Q A k) + poseidonBound (reductionWorkShared3 Q A k U) h

/-- Right-hand side of the byte-oracle composition, including `RO.factor`. -/
def byteOracleBound3 (Q k h U : ℕ) : ℚ :=
  (Q : ℚ) * (factor * readLimit) + J Q + poseidonBound (U + C_log * Q + C_acc3 * k) h

/-! ### Theorem-level link between `extractCampaignV3M` and the bounds -/

theorem extractCampaignV3M_work_le {X : Type} {Q A k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (hl : l.length ≤ totalOracleCalls Q A k)
    (subs : Fin k → WireSubmission) (scan : Scan) :
    (extractCampaignV3M tableA tableB l subs scan).cost.total ≤ extractorWorkShared3 Q A k := by
  have h := extractCampaignV3M_total_bound tableA tableB l subs scan
  unfold extractorWorkShared3
  rw [C_log_eq, C_acc3_eq]
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 513 hl) _)

/-- Composition with `V2.Sound.campaign` at the actual cost of `extractCampaignV3M`. -/
theorem campaign_security_with_extractor3 {Ω X : Type} [Fintype Ω]
    (Q k h U : ℕ) (soundFail semFail : Finset Ω)
    (read : Fin Q → Test → Finset Ω) (submit : Fin k → Test → Finset Ω)
    (sha : ℕ → Finset Ω) (weight : Fin Q → Test → ℚ)
    (pos : ∀ j i, 0 ≤ weight j i) (total : ∀ j, ∑ i ∈ tests, weight j i ≤ 1)
    (reads : ∀ j i, prob (read j i) ≤ weight j i * Sound.cost i)
    (submissions : ∀ j i, prob (submit j i) ≤ Sound.cost i)
    (binding : ∀ i ∈ Finset.range (Q + 1369 * k),
      prob (sha i) ≤ ((i : ℚ) + 2 * ((i : ℚ) + 1)) / 2 ^ 256)
    (accounted : soundFail ⊆
      (unionAll (fun j => groups (read j)) ∪ unionAll (fun j => groups (submit j))) ∪
      (Finset.range (Q + 1369 * k)).biUnion sha)
    (l : Log Exchange.Bytes X) (hl : l.length ≤ Q + 1369 * k)
    (subs : Fin k → WireSubmission) (scan : Scan)
    (hsem : prob semFail ≤
      poseidonBound (U + (extractCampaignV3M v2TableA v2TableB l subs scan).cost.total) h) :
    prob (soundFail ∪ semFail) ≤ combinedBoundShared3 Q 0 k h U := by
  have hcamp := Sound.campaign Q k soundFail read submit sha weight pos total reads submissions
    binding accounted
  have hl' : l.length ≤ totalOracleCalls Q 0 k := by
    simpa [totalOracleCalls] using hl
  have hpose := hsem.trans (poseidonBound_mono
    (Nat.add_le_add_left (extractCampaignV3M_work_le v2TableA v2TableB l hl' subs scan) U))
  have htot := prob_join hcamp hpose
  simpa [combinedBoundShared3, reductionWorkShared3, totalOracleCalls] using htot

private theorem prob_join_inst3 {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {A B : Finset Ω} {a b : ℚ}
    (hp : prob A ≤ a) (hq : prob B ≤ b) : prob (A ∪ B) ≤ a + b := by
  apply le_trans _ (add_le_add hp hq)
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (Nat.cast_nonneg _)

/-- Composition with the scaled byte-oracle theorem, keeping `RO.factor`. -/
theorem byteOracle_security_with_extractor3 (u : Exchange.User) (k h U Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (bch : BCH25_Theorem_4_6 G)
    (semFail : Finset (Exchange.Words Q))
    (glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))) (hglog : glog.length ≤ Q)
    (wsubs : Fin k → WireSubmission)
    (hsem : prob semFail ≤
      poseidonBound (U + (extractCampaignV3M v2TableA v2TableB glog wsubs scan).cost.total) h) :
    prob ((event fun y => v2CostedScaledCampaignWireFailure u p env scan Q
        (Exchange.byteRun u Q [] y)) ∪ semFail) ≤ byteOracleBound3 Q k h U := by
  have hbo := (v2_costed_scaled_campaign_byteOracle u k p env scan bch Q).1
  have hcost : (extractCampaignV3M v2TableA v2TableB glog wsubs scan).cost.total ≤
      C_log * Q + C_acc3 * k := by
    have h1 := extractCampaignV3M_total_bound v2TableA v2TableB glog wsubs scan
    rw [C_log_eq, C_acc3_eq]
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 513 hglog) _)
  have hpose : prob semFail ≤ poseidonBound (U + C_log * Q + C_acc3 * k) h := by
    refine hsem.trans (poseidonBound_mono ?_)
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hcost U
  exact prob_join_inst3 hbo hpose

/-! ### Comparing the byte-oracle bound with the campaign bound -/

theorem J_mono {s s' : ℕ} (hs : s ≤ s') : J s ≤ J s' := by
  unfold J
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (s.choose 2 : ℚ) ≤ (s'.choose 2 : ℚ) := Nat.cast_le.mpr (Nat.choose_le_choose 2 hs)
  have h2 : (s : ℚ) ≤ s' := Nat.cast_le.mpr hs
  have h3 : (0 : ℚ) ≤ s := Nat.cast_nonneg _
  nlinarith

/-- The byte-oracle bound is at most the campaign bound plus `Q * readLimit / 2^95`. -/
theorem byteOracleBound3_le_combined (Q k h U : ℕ) :
    byteOracleBound3 Q k h U ≤
      combinedBoundShared3 Q 0 k h U + (Q : ℚ) * readLimit * (1 / (2 : ℚ) ^ 95) := by
  unfold byteOracleBound3 combinedBoundShared3
  have hf : factor ≤ 1 + 1 / (2 : ℚ) ^ 95 := by linarith [factor_small]
  have hr : (0 : ℚ) ≤ (Q : ℚ) * readLimit := by
    unfold readLimit unit133; positivity
  have h1 : (Q : ℚ) * (factor * readLimit) ≤ (Q : ℚ) * readLimit * (1 + 1 / (2 : ℚ) ^ 95) := by
    rw [show (Q : ℚ) * (factor * readLimit) = (Q : ℚ) * readLimit * factor by ring]
    exact mul_le_mul_of_nonneg_left hf hr
  have h2 : J Q ≤ J (totalOracleCalls Q 0 k) :=
    J_mono (by unfold totalOracleCalls; omega)
  have h3 : poseidonBound (U + C_log * Q + C_acc3 * k) h ≤
      poseidonBound (reductionWorkShared3 Q 0 k U) h := by
    apply poseidonBound_mono
    unfold reductionWorkShared3 extractorWorkShared3 totalOracleCalls
    have : C_log * Q ≤ C_log * (Q + 0 + 1369 * k) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : (0 : ℚ) ≤ (k : ℚ) * submitLimit := by
    unfold submitLimit unit133; positivity
  nlinarith

/-! ### Rows of the security table for `extractCampaignV3M` -/

theorem fresh_reductionWork_exact3 :
    reductionWorkShared3 0 0 1 (baselineAdversaryWork 0 0 1) = 99020649383 := by
  unfold reductionWorkShared3 extractorWorkShared3 baselineAdversaryWork totalOracleCalls
  rw [C_log_eq, C_acc3_eq]

/-- Fresh single submission (`Q = 0, A = 0, k = 1, h = 1`):
`t = 99,020,649,383 < 2^37`, `P(t, 1) < 1 / 2^234`, and
`combinedBoundShared3 < (701 / 1000) * unit133 < 1 / 2^133`. -/
theorem fresh_submission_133_bits3 :
    let t := reductionWorkShared3 0 0 1 (baselineAdversaryWork 0 0 1)
    t < 2 ^ 37 ∧
    poseidonBound t 1 < 1 / (2 : ℚ) ^ 234 ∧
    combinedBoundShared3 0 0 1 1 (baselineAdversaryWork 0 0 1) < (701 / 1000 : ℚ) * unit133 ∧
    combinedBoundShared3 0 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 133 := by
  dsimp only
  have ht_eq : reductionWorkShared3 0 0 1 (baselineAdversaryWork 0 0 1) = 99020649383 :=
    fresh_reductionWork_exact3
  have ht_lt : reductionWorkShared3 0 0 1 (baselineAdversaryWork 0 0 1) < 2 ^ 37 := by
    rw [ht_eq]; decide
  have hp : poseidonBound (reductionWorkShared3 0 0 1 (baselineAdversaryWork 0 0 1)) 1 <
      1 / (2 : ℚ) ^ 234 := by
    rw [ht_eq]
    have hdom : (99020649383 : ℚ) ≤ (2 : ℚ) ^ 300 :=
      (by norm_num : (99020649383 : ℚ) ≤ (2 : ℚ) ^ 37).trans
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have h1 := poseidonBound_le_simple 99020649383 1 hdom
    refine lt_of_le_of_lt h1 ?_
    have hnum : (5 * (99020649383 : ℚ) ^ 2 + (7 + 3 * 1) * 99020649383) <
        (98 / 100 : ℚ) * (2 : ℚ) ^ 76 := by norm_num
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ 76 * (2 : ℚ) ^ 234 := by rw [← pow_add]
    rw [one_mul, hpow]
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 234 by positivity]
  have hJ : J (totalOracleCalls 0 0 1) < 1 / (2 : ℚ) ^ 233 := by
    have h1 := J_le_simple 1369
    change J 1369 < _
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : (2 : ℚ) ^ 256 = (2 : ℚ) ^ 23 * (2 : ℚ) ^ 233 := by rw [← pow_add]
    rw [hpow]
    have hsmall : (3 / 2 * (1369 : ℚ) ^ 2 + 1369) < (2 : ℚ) ^ 23 := by norm_num
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 233 by positivity]
  have hp233 : poseidonBound (reductionWorkShared3 0 0 1 (baselineAdversaryWork 0 0 1)) 1 <
      1 / (2 : ℚ) ^ 233 := by
    refine hp.trans ?_
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by decide))
  have hcomb : combinedBoundShared3 0 0 1 1 (baselineAdversaryWork 0 0 1) <
      (701 / 1000 : ℚ) * unit133 := by
    unfold combinedBoundShared3 submitLimit
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    have hgap : (2 : ℚ) / (2 : ℚ) ^ 233 < (1 / 1000 : ℚ) * unit133 := by
      unfold unit133
      rw [div_lt_iff₀ (by positivity)]
      have hpow : (2 : ℚ) ^ 233 = (2 : ℚ) ^ 100 * (2 : ℚ) ^ 133 := by rw [← pow_add]
      rw [hpow]
      have : (2 : ℚ) < (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by norm_num
      have hmul : (1 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) * ((2 : ℚ) ^ 100 * (2 : ℚ) ^ 133) =
          (1 / 1000 : ℚ) * (2 : ℚ) ^ 100 := by field_simp
      linarith
    linarith
  refine ⟨ht_lt, hp, hcomb, hcomb.trans ?_⟩
  unfold unit133
  have : (0 : ℚ) < 1 / (2 : ℚ) ^ 133 := by positivity
  linarith

/-- Uniform adaptive bound for `Q = 2^e` (`e ∈ [64, 96]`), `k = 1`, `h = 1`. -/
theorem adaptive_power_bound3 (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    let Q := 2 ^ e
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared3 Q 0 1 U) 1 < 1 / (2 : ℚ) ^ (283 - 2 * e) ∧
    combinedBoundShared3 Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
  dsimp only
  set Q := 2 ^ e
  have h2e_ge : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_lo
  have h2e_le : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) he_hi
  have hS : (totalOracleCalls Q 0 1 : ℚ) ≤ (2 : ℚ) * (2 : ℚ) ^ e := by
    unfold totalOracleCalls
    push_cast [Q]
    have : (1369 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have ht : (reductionWorkShared3 Q 0 1 (baselineAdversaryWork Q 0 1) : ℚ) ≤ 4354 * (2 : ℚ) ^ e := by
    unfold reductionWorkShared3 extractorWorkShared3 baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc3_eq]
    push_cast [Q]
    have hconst : (4353 * 1369 + 99014690126 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have hp : poseidonBound (reductionWorkShared3 Q 0 1 (baselineAdversaryWork Q 0 1)) 1 <
      1 / (2 : ℚ) ^ (283 - 2 * e) :=
    poseidonBound_lt_scaled _ 4354 e (283 - 2 * e) 27 ⟨_, rfl⟩ ht (by norm_num)
      (by linarith [(by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 64)])
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 :=
          mul_le_mul h1 h2e_le (by positivity) (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by omega) _ rfl
  have hJ : J (totalOracleCalls Q 0 1) < 1 / (2 : ℚ) ^ (253 - 2 * e) :=
    J_lt_scaled _ 2 e (253 - 2 * e) 3 hS (by norm_num)
      (by linarith [(by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 64)]) (by norm_num) (by omega)
  have hQterm : (Q : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    unfold readLimit unit133
    push_cast [Q]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
    rw [hpow]; field_simp
  have hsmall_sub : submitLimit < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    unfold submitLimit unit133
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
    rw [hpow]
    have hdiv : (7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e))) =
        ((7 / 10 : ℚ) / (2 : ℚ) ^ e) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (7 / 10 : ℚ) < (1 / 4000 : ℚ) * (2 : ℚ) ^ 64 := by norm_num
    nlinarith
  have hsmall_J : 1 / (2 : ℚ) ^ (253 - 2 * e) < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    have hpow : (2 : ℚ) ^ (253 - 2 * e) = (2 : ℚ) ^ (120 - e) * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
    rw [hpow]
    have hge : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ (120 - e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / ((2 : ℚ) ^ (120 - e) * (2 : ℚ) ^ (133 - e)) =
        (1 / (2 : ℚ) ^ (120 - e)) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℚ) < (1 / 4000 : ℚ) * (2 : ℚ) ^ 24 := by norm_num
    nlinarith
  have hsmall_P : 1 / (2 : ℚ) ^ (283 - 2 * e) < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    have hpow : (2 : ℚ) ^ (283 - 2 * e) = (2 : ℚ) ^ (150 - e) * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
    rw [hpow]
    have hge : (2 : ℚ) ^ 54 ≤ (2 : ℚ) ^ (150 - e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / ((2 : ℚ) ^ (150 - e) * (2 : ℚ) ^ (133 - e)) =
        (1 / (2 : ℚ) ^ (150 - e)) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℚ) < (1 / 4000 : ℚ) * (2 : ℚ) ^ 54 := by norm_num
    nlinarith
  refine ⟨hp, ?_⟩
  unfold combinedBoundShared3
  simp only [Nat.cast_one, one_mul]
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ (133 - e) := by positivity
  linarith

theorem adaptive_Q64_bound3 :
    let Q := 2 ^ 64
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared3 Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 155 ∧
    combinedBoundShared3 Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 69) :=
  adaptive_power_bound3 64 (by decide) (by decide)

theorem adaptive_Q80_bound3 :
    let Q := 2 ^ 80
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared3 Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 123 ∧
    combinedBoundShared3 Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 53) :=
  adaptive_power_bound3 80 (by decide) (by decide)

theorem adaptive_Q96_bound3 :
    let Q := 2 ^ 96
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared3 Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared3 Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  adaptive_power_bound3 96 (by decide) (by decide)

/-- Adaptive budget `Q = 2^120, k = 1, h = 1`. -/
theorem adaptive_Q120_bound3 :
    let Q := 2 ^ 120
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared3 Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 43 ∧
    combinedBoundShared3 Q 0 1 1 U < 1 / (2 : ℚ) ^ 13 := by
  dsimp only
  have hcast120 : ((2 ^ 120 : ℕ) : ℚ) = (2 : ℚ) ^ 120 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2_ge37 : (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hS : (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ≤ (1001 / 1000 : ℚ) * (2 : ℚ) ^ 120 := by
    unfold totalOracleCalls
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hcast120, Nat.cast_zero, Nat.cast_one]
    have h1 : (1369 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 37 := by norm_num
    linarith
  have ht : (reductionWorkShared3 (2 ^ 120) 0 1 (baselineAdversaryWork (2 ^ 120) 0 1) : ℚ) ≤
      4354 * (2 : ℚ) ^ 120 := by
    unfold reductionWorkShared3 extractorWorkShared3 baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc3_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, hcast120, Nat.cast_ofNat]
    have h1 : (4353 * 1369 + 99014690126 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
    linarith
  have hp : poseidonBound (reductionWorkShared3 (2 ^ 120) 0 1 (baselineAdversaryWork (2 ^ 120) 0 1)) 1 <
      1 / (2 : ℚ) ^ 43 :=
    poseidonBound_lt_scaled _ 4354 120 43 27 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37)
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ 120 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 120 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 120 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hJ : J (totalOracleCalls (2 ^ 120) 0 1) < (2 / 10 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    have h1 := J_le_simple (totalOracleCalls (2 ^ 120) 0 1)
    refine lt_of_le_of_lt h1 ?_
    have hS_nn : (0 : ℚ) ≤ (totalOracleCalls (2 ^ 120) 0 1 : ℚ) := Nat.cast_nonneg _
    have hsq : (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ^ 2 ≤
        (1001 / 1000 : ℚ) ^ 2 * ((2 : ℚ) ^ 120) ^ 2 := by
      have := pow_le_pow_left₀ hS_nn hS 2; rwa [mul_pow] at this
    have hlin : (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ≤ (1 / 1000 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 := by
      have hsmall : (1001 / 1000 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 120 := by
        have : (1001 / 1000 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 37 := by norm_num
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsmall (show (0 : ℚ) ≤ (2 : ℚ) ^ 120 by positivity)
      linarith [sq ((2 : ℚ) ^ 120)]
    have hnum : 3 / 2 * (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ^ 2 +
        (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ≤ (155 / 100 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 := by
      have : 3 / 2 * (1001 / 1000 : ℚ) ^ 2 + 1 / 1000 ≤ (155 / 100 : ℚ) := by norm_num
      nlinarith [sq_nonneg ((2 : ℚ) ^ 120)]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (by positivity)) ?_
    have hpow : (2 : ℚ) ^ 256 = 8 * ((2 : ℚ) ^ 120) ^ 2 * (2 : ℚ) ^ 13 := by
      rw [← pow_mul, show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_add, ← pow_add]
    rw [hpow]
    have hdiv : (155 / 100 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 / (8 * ((2 : ℚ) ^ 120) ^ 2 * (2 : ℚ) ^ 13) =
        (155 / 800 : ℚ) * (1 / (2 : ℚ) ^ 13) := by field_simp; ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have hQterm : ((2 ^ 120 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    unfold readLimit unit133; rw [hcast120]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 120 * (2 : ℚ) ^ 13 := by rw [← pow_add]
    rw [hpow]; field_simp
  have hsub : submitLimit < (1 / 100 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    unfold submitLimit unit133
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 120 * (2 : ℚ) ^ 13 := by rw [← pow_add]
    rw [hpow]
    have hdiv : (7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ 120 * (2 : ℚ) ^ 13)) =
        ((7 / 10 : ℚ) / (2 : ℚ) ^ 120) * (1 / (2 : ℚ) ^ 13) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (7 / 10 : ℚ) < (1 / 100 : ℚ) * (2 : ℚ) ^ 37 := by norm_num
    linarith
  have hp_small : 1 / (2 : ℚ) ^ 43 < (1 / 100 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    have hpow : (2 : ℚ) ^ 43 = (2 : ℚ) ^ 30 * (2 : ℚ) ^ 13 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 30 * (2 : ℚ) ^ 13) = (1 / (2 : ℚ) ^ 30) * (1 / (2 : ℚ) ^ 13) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    norm_num
  refine ⟨hp, ?_⟩
  unfold combinedBoundShared3
  simp only [Nat.cast_one, one_mul]
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ 13 := by positivity
  linarith

/-- Uniform multi-submission shared-trie bound at `Q = 2^96` for any `k = 2^m` with `m ≤ 40`
(covers both `k = 2^20` and `k = 2^40`). -/
theorem adaptive_Q96_shared_bound3 (m : ℕ) (hm : m ≤ 40) :
    let Q := 2 ^ 96
    let k := 2 ^ m
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (reductionWorkShared3 Q 0 k U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared3 Q 0 k 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
  dsimp only
  have hcast96 : ((2 ^ 96 : ℕ) : ℚ) = (2 : ℚ) ^ 96 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcastm : ((2 ^ m : ℕ) : ℚ) = (2 : ℚ) ^ m := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2m_le40 : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ 40 := pow_le_pow_right₀ (by norm_num) hm
  have h2_ge37 : (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hS : (totalOracleCalls (2 ^ 96) 0 (2 ^ m) : ℚ) ≤ 2 * (2 : ℚ) ^ 96 := by
    unfold totalOracleCalls
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast96, hcastm]
    have h1 : (1369 : ℚ) * (2 : ℚ) ^ m ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 40 :=
      mul_le_mul (by norm_num) h2m_le40 (by positivity) (by positivity)
    have h2 : (2 : ℚ) ^ 11 * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 96 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have ht : (reductionWorkShared3 (2 ^ 96) 0 (2 ^ m)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ m)) : ℚ) ≤ 4354 * (2 : ℚ) ^ 96 := by
    unfold reductionWorkShared3 extractorWorkShared3 baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc3_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast96, hcastm]
    have h1 : (4353 * 1369 + 99014690126 : ℚ) * (2 : ℚ) ^ m ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 :=
      mul_le_mul (by norm_num) h2m_le40 (by positivity) (by positivity)
    have h2 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 96 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hp : poseidonBound (reductionWorkShared3 (2 ^ 96) 0 (2 ^ m)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ m))) 1 < 1 / (2 : ℚ) ^ 91 :=
    poseidonBound_lt_scaled _ 4354 96 91 27 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 4354 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37)
      (by
        have h1 : (4354 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
        have h2 : (4354 : ℚ) * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hJ : J (totalOracleCalls (2 ^ 96) 0 (2 ^ m)) < 1 / (2 : ℚ) ^ 61 :=
    J_lt_scaled _ 2 96 61 3 hS (by norm_num)
      ((by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37) (by norm_num) (by decide)
  have hQterm : ((2 ^ 96 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold readLimit unit133; rw [hcast96]
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 96 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]; field_simp
  have hkterm : ((2 ^ m : ℕ) : ℚ) * submitLimit < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    unfold submitLimit unit133; rw [hcastm]
    have h1 : (2 : ℚ) ^ m * ((7 / 10 : ℚ) * (1 / (2 : ℚ) ^ 133)) ≤
        (2 : ℚ) ^ 40 * ((7 / 10 : ℚ) * (1 / (2 : ℚ) ^ 133)) :=
      mul_le_mul_of_nonneg_right h2m_le40 (by positivity)
    refine lt_of_le_of_lt h1 ?_
    have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 40 * (2 : ℚ) ^ 56 * (2 : ℚ) ^ 37 := by
      rw [← pow_add, ← pow_add]
    rw [hpow]
    have hdiv : (2 : ℚ) ^ 40 * ((7 / 10 : ℚ) * (1 / ((2 : ℚ) ^ 40 * (2 : ℚ) ^ 56 * (2 : ℚ) ^ 37))) =
        ((7 / 10 : ℚ) / (2 : ℚ) ^ 56) * (1 / (2 : ℚ) ^ 37) := by field_simp
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  have hsmall_J : 1 / (2 : ℚ) ^ 61 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 61 = (2 : ℚ) ^ 24 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 24 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 24) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  have hsmall_P : 1 / (2 : ℚ) ^ 91 < (1 / 4000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 91 = (2 : ℚ) ^ 54 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 54 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 54) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  refine ⟨hp, ?_⟩
  unfold combinedBoundShared3
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ 37 := by positivity
  linarith

theorem adaptive_Q96_k20_shared_bound3 :
    let Q := 2 ^ 96
    let k := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (reductionWorkShared3 Q 0 k U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared3 Q 0 k 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  adaptive_Q96_shared_bound3 20 (by decide)

theorem adaptive_Q96_k40_shared_bound3 :
    let Q := 2 ^ 96
    let k := 2 ^ 40
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (reductionWorkShared3 Q 0 k U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared3 Q 0 k 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  adaptive_Q96_shared_bound3 40 (by decide)

/-- Multi-extraction threshold below `PROOF128.md`'s submission-envelope crossing (`2^116.894`):
even if all `k = 2^116` submissions trigger full deterministic shared-trie extraction,
`poseidonBound (extractorWorkShared3 0 0 (2^116)) 1 < 1 / 2`. -/
theorem multi_extraction_safe_below_crossing3 :
    poseidonBound (extractorWorkShared3 0 0 (2 ^ 116)) 1 < 1 / 2 := by
  have hcast116 : ((2 ^ 116 : ℕ) : ℚ) = (2 : ℚ) ^ 116 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have ht : (extractorWorkShared3 0 0 (2 ^ 116) : ℚ) ≤ 99015392423 * (2 : ℚ) ^ 116 := by
    unfold extractorWorkShared3 totalOracleCalls
    rw [C_log_eq, C_acc3_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast116]
    linarith
  have hp := poseidonBound_lt_scaled _ 99015392423 116 1 77 ⟨_, rfl⟩ ht (by norm_num)
    ((by norm_num : (10 * 99015392423 : ℚ) ≤ (2 : ℚ) ^ 41).trans
      (pow_le_pow_right₀ (by norm_num) (by decide)))
    (by
      have h1 : (99015392423 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
      have h2 : (99015392423 : ℚ) * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 300 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      exact h2.trans h3)
    (by norm_num) (by decide) _ rfl
  simpa using hp


/-! ### The same rows for the byte-oracle bound (with `RO.factor`) -/

private theorem readLimit_shift (e : ℕ) (he : e ≤ 133) :
    ((2 ^ e : ℕ) : ℚ) * readLimit * (1 / (2 : ℚ) ^ 95) ≤
      (1 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
  unfold readLimit unit133
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e) := by
    rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
  rw [hpow]
  have hsimp : (2 : ℚ) ^ e * ((659 / 1000 : ℚ) * (1 / ((2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e)))) *
      (1 / (2 : ℚ) ^ 95) = ((659 / 1000 : ℚ) / (2 : ℚ) ^ 95) * (1 / (2 : ℚ) ^ (133 - e)) := by
    field_simp
  rw [hsimp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℚ) ≤ (2 : ℚ) ^ 95 := one_le_pow₀ (by norm_num)
  nlinarith

theorem byte_fresh_bound3 :
    byteOracleBound3 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 133 := by
  have h := byteOracleBound3_le_combined 0 1 1 (baselineAdversaryWork 0 0 1)
  have h2 := (fresh_submission_133_bits3).2.2.2
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  linarith

theorem byte_adaptive_power_bound3 (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    byteOracleBound3 (2 ^ e) 1 1 (baselineAdversaryWork (2 ^ e) 0 1) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
  have h := byteOracleBound3_le_combined (2 ^ e) 1 1 (baselineAdversaryWork (2 ^ e) 0 1)
  have h2 := (adaptive_power_bound3 e he_lo he_hi).2
  have h3 := readLimit_shift e (by omega)
  linarith

theorem byte_adaptive_Q120_bound3 :
    byteOracleBound3 (2 ^ 120) 1 1 (baselineAdversaryWork (2 ^ 120) 0 1) <
      (1001 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
  have h := byteOracleBound3_le_combined (2 ^ 120) 1 1 (baselineAdversaryWork (2 ^ 120) 0 1)
  have h2 := (adaptive_Q120_bound3).2
  have h3 := readLimit_shift 120 (by decide)
  simp only [show 133 - 120 = 13 by rfl] at h3
  linarith

theorem byte_adaptive_Q96_shared_bound3 (m : ℕ) (hm : m ≤ 40) :
    byteOracleBound3 (2 ^ 96) (2 ^ m) 1 (baselineAdversaryWork (2 ^ 96) 0 (2 ^ m)) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
  have h := byteOracleBound3_le_combined (2 ^ 96) (2 ^ m) 1
    (baselineAdversaryWork (2 ^ 96) 0 (2 ^ m))
  have h2 := (adaptive_Q96_shared_bound3 m hm).2
  have h3 := readLimit_shift 96 (by decide)
  simp only [show 133 - 96 = 37 by rfl] at h3
  linarith

/-- Multi-extraction with the adversary-work term `U = 3840 * 1369 * k` included:
at `k = 2^116` the Poseidon2 term stays below `1/2`. -/
theorem multi_extraction_with_U3 :
    poseidonBound (reductionWorkShared3 0 0 (2 ^ 116) (baselineAdversaryWork 0 0 (2 ^ 116))) 1 <
      1 / 2 := by
  have hcast116 : ((2 ^ 116 : ℕ) : ℚ) = (2 : ℚ) ^ 116 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have ht : (reductionWorkShared3 0 0 (2 ^ 116) (baselineAdversaryWork 0 0 (2 ^ 116)) : ℚ) ≤
      99020649383 * (2 : ℚ) ^ 116 := by
    unfold reductionWorkShared3 extractorWorkShared3 baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc3_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast116]
    linarith
  have hp := poseidonBound_lt_scaled _ 99020649383 116 1 77 ⟨_, rfl⟩ ht (by norm_num)
    ((by norm_num : (10 * 99020649383 : ℚ) ≤ (2 : ℚ) ^ 41).trans
      (pow_le_pow_right₀ (by norm_num) (by decide)))
    (by
      have h1 : (99020649383 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
      have h2 : (99020649383 : ℚ) * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 300 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      exact h2.trans h3)
    (by norm_num) (by decide) _ rfl
  simpa using hp

/-! ### Self-contained byte-oracle extractor (`extractByteCampaignV3M`) security bounds -/

/-- Per-entry cost of `indexByteTraceM` (`5,912` ops/entry). -/
def C_log_byte : ℕ := byteTraceEntryCost.total

theorem C_log_byte_eq : C_log_byte = 5912 := byteTraceEntryCost_exact.2.2

/-- Per-acceptance cost of `extractFromByteIndexV3M` (`99,014,419,355` ops). -/
def C_acc_byte : ℕ := perAcceptanceCostByte.total

theorem C_acc_byte_eq : C_acc_byte = 99014419355 := perAcceptanceCostByte_exact.2.2

/-- Combined byte-oracle security bound for the self-contained byte-oracle extractor
`extractByteCampaignV3M`, retaining `RO.factor` and the full byte-trace indexing cost `5,912 * Q`. -/
def fullByteOracleBound3 (Q k h U : ℕ) : ℚ :=
  (Q : ℚ) * (factor * readLimit) + J Q + poseidonBound (U + C_log_byte * Q + C_acc_byte * k) h

/-- Composition of `v2_costed_full_byteOracle` with a Poseidon2 semantic failure event at the
actual proved cost of `extractByteCampaignV3M`. -/
theorem full_byteOracle_security_with_extractor3 (u : Exchange.User) (k h U Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (bch : BCH25_Theorem_4_6 G)
    (semFail : Finset (Exchange.Words Q))
    (z : Exchange.Trace) (hz : z.length ≤ Q)
    (x claims : Fin k → Exchange.Bytes) (stops : Fin k → Exchange.Strict.Sequential.Stops)
    (hsem : prob semFail ≤
      poseidonBound (U +
        (extractByteCampaignV3M v2TableA v2TableB z p env x claims stops scan).cost.total) h) :
    prob ((event fun y => v2FullByteCampaignFailure p env scan Q
        (Exchange.byteRun u Q [] y)) ∪ semFail) ≤ fullByteOracleBound3 Q k h U := by
  have hbo := (v2_costed_full_byteOracle u k p env scan bch Q).1
  have hcost : (extractByteCampaignV3M v2TableA v2TableB z p env x claims stops scan).cost.total ≤
      C_log_byte * Q + C_acc_byte * k := by
    have h1 := extractByteCampaignV3M_total_bound v2TableA v2TableB z p env x claims stops scan
    rw [C_log_byte_eq, C_acc_byte_eq]
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5912 hz) _)
  have hpose : prob semFail ≤ poseidonBound (U + C_log_byte * Q + C_acc_byte * k) h := by
    refine hsem.trans (poseidonBound_mono ?_)
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hcost U
  exact prob_join_inst3 hbo hpose

/-- Fresh single submission (`Q = 0, k = 1, h = 1`) for the self-contained byte-oracle extractor:
`t = 99,019,676,315 < 2^37`, `P(t, 1) < 1 / 2^234`, and `fullByteOracleBound3 < 1 / 2^234 < 1 / 2^133`. -/
theorem full_byte_fresh_bound3 :
    let U := baselineAdversaryWork 0 0 1
    let t := U + C_log_byte * 0 + C_acc_byte * 1
    t = 99019676315 ∧
    t < 2 ^ 37 ∧
    poseidonBound t 1 < 1 / (2 : ℚ) ^ 234 ∧
    fullByteOracleBound3 0 1 1 U < 1 / (2 : ℚ) ^ 234 ∧
    fullByteOracleBound3 0 1 1 U < 1 / (2 : ℚ) ^ 133 := by
  dsimp only
  have ht_eq : baselineAdversaryWork 0 0 1 + C_log_byte * 0 + C_acc_byte * 1 = 99019676315 := by
    unfold baselineAdversaryWork totalOracleCalls
    rw [C_log_byte_eq, C_acc_byte_eq]
  have ht_lt : baselineAdversaryWork 0 0 1 + C_log_byte * 0 + C_acc_byte * 1 < 2 ^ 37 := by
    rw [ht_eq]; decide
  have hp : poseidonBound (baselineAdversaryWork 0 0 1 + C_log_byte * 0 + C_acc_byte * 1) 1 <
      1 / (2 : ℚ) ^ 234 := by
    rw [ht_eq]
    have hdom : (99019676315 : ℚ) ≤ (2 : ℚ) ^ 300 :=
      (by norm_num : (99019676315 : ℚ) ≤ (2 : ℚ) ^ 37).trans
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have h1 := poseidonBound_le_simple 99019676315 1 hdom
    refine lt_of_le_of_lt h1 ?_
    have hnum : (5 * (99019676315 : ℚ) ^ 2 + (7 + 3 * 1) * 99019676315) <
        (98 / 100 : ℚ) * (2 : ℚ) ^ 76 := by norm_num
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ 76 * (2 : ℚ) ^ 234 := by rw [← pow_add]
    rw [one_mul, hpow]
    nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 234 by positivity]
  have hfbo : fullByteOracleBound3 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 234 := by
    unfold fullByteOracleBound3 J
    simp only [Nat.cast_zero, zero_mul, Nat.choose_zero_succ, zero_add, zero_div]
    exact hp
  refine ⟨ht_eq, ht_lt, hp, hfbo, hfbo.trans ?_⟩
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by decide))

/-- Uniform adaptive bound for `extractByteCampaignV3M` at `Q = 2^e` (`e ∈ [64, 96]`), `k = 1`, `h = 1`.
Even with `C_log_byte = 5,912`, `P(t, 1) < 1 / 2^(281 - 2e)` and the total bound stays
below `(661 / 1000) / 2^(133 - e)`. -/
theorem full_byte_adaptive_power_bound3 (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    let Q := 2 ^ e
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (U + C_log_byte * Q + C_acc_byte * 1) 1 < 1 / (2 : ℚ) ^ (281 - 2 * e) ∧
    fullByteOracleBound3 Q 1 1 U < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
  dsimp only
  set Q := 2 ^ e
  have h2e_ge : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_lo
  have h2e_le : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) he_hi
  have ht : ((baselineAdversaryWork Q 0 1 + C_log_byte * Q + C_acc_byte * 1 : ℕ) : ℚ) ≤
      9753 * (2 : ℚ) ^ e := by
    unfold baselineAdversaryWork totalOracleCalls
    rw [C_log_byte_eq, C_acc_byte_eq]
    push_cast [Q]
    have hconst : (3840 * 1369 + 99014419355 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have hp : poseidonBound (baselineAdversaryWork Q 0 1 + C_log_byte * Q + C_acc_byte * 1) 1 <
      1 / (2 : ℚ) ^ (281 - 2 * e) :=
    poseidonBound_lt_scaled _ 9753 e (281 - 2 * e) 29 ⟨_, rfl⟩ ht (by norm_num)
      (by linarith [(by norm_num : (10 * 9753 : ℚ) ≤ (2 : ℚ) ^ 64)])
      (by
        have h1 : (9753 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
        have h2 : (9753 : ℚ) * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 96 :=
          mul_le_mul h1 h2e_le (by positivity) (by positivity)
        have h3 : (2 : ℚ) ^ 14 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by omega) _ rfl
  have hJ : J Q < 1 / (2 : ℚ) ^ (253 - 2 * e) :=
    J_lt_scaled Q 2 e (253 - 2 * e) 3 (by push_cast [Q]; linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ e by positivity])
      (by norm_num) (by linarith [(by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 64)]) (by norm_num) (by omega)
  have hQterm : (Q : ℚ) * (factor * readLimit) ≤
      (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) + (1 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    have hf : factor ≤ 1 + 1 / (2 : ℚ) ^ 95 := by linarith [factor_small]
    have hr : (0 : ℚ) ≤ (Q : ℚ) * readLimit := by unfold readLimit unit133; positivity
    have h1 : (Q : ℚ) * (factor * readLimit) ≤ (Q : ℚ) * readLimit + (Q : ℚ) * readLimit * (1 / (2 : ℚ) ^ 95) := by
      have : (Q : ℚ) * (factor * readLimit) = (Q : ℚ) * readLimit * factor := by ring
      rw [this]; nlinarith
    have hqr : (Q : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
      unfold readLimit unit133; push_cast [Q]
      have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ e * (2 : ℚ) ^ (133 - e) := by
        rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
      rw [hpow]; field_simp
    have hsh := readLimit_shift e (by omega)
    linarith
  have hsmall_J : 1 / (2 : ℚ) ^ (253 - 2 * e) < (1 / 2000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    have hpow : (2 : ℚ) ^ (253 - 2 * e) = (2 : ℚ) ^ (120 - e) * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
    rw [hpow]
    have hge : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ (120 - e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / ((2 : ℚ) ^ (120 - e) * (2 : ℚ) ^ (133 - e)) =
        (1 / (2 : ℚ) ^ (120 - e)) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℚ) < (1 / 2000 : ℚ) * (2 : ℚ) ^ 24 := by norm_num
    nlinarith
  have hsmall_P : 1 / (2 : ℚ) ^ (281 - 2 * e) < (1 / 2000 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
    have hpow : (2 : ℚ) ^ (281 - 2 * e) = (2 : ℚ) ^ (148 - e) * (2 : ℚ) ^ (133 - e) := by
      rw [← pow_add]; exact congrArg ((2 : ℚ) ^ ·) (by omega)
    rw [hpow]
    have hge : (2 : ℚ) ^ 52 ≤ (2 : ℚ) ^ (148 - e) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / ((2 : ℚ) ^ (148 - e) * (2 : ℚ) ^ (133 - e)) =
        (1 / (2 : ℚ) ^ (148 - e)) * (1 / (2 : ℚ) ^ (133 - e)) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℚ) < (1 / 2000 : ℚ) * (2 : ℚ) ^ 52 := by norm_num
    nlinarith
  refine ⟨hp, ?_⟩
  unfold fullByteOracleBound3
  linarith

theorem full_byte_adaptive_Q64_bound3 :
    let Q := 2 ^ 64
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (U + C_log_byte * Q + C_acc_byte * 1) 1 < 1 / (2 : ℚ) ^ 153 ∧
    fullByteOracleBound3 Q 1 1 U < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 69) :=
  full_byte_adaptive_power_bound3 64 (by decide) (by decide)

theorem full_byte_adaptive_Q80_bound3 :
    let Q := 2 ^ 80
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (U + C_log_byte * Q + C_acc_byte * 1) 1 < 1 / (2 : ℚ) ^ 121 ∧
    fullByteOracleBound3 Q 1 1 U < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 53) :=
  full_byte_adaptive_power_bound3 80 (by decide) (by decide)

theorem full_byte_adaptive_Q96_bound3 :
    let Q := 2 ^ 96
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (U + C_log_byte * Q + C_acc_byte * 1) 1 < 1 / (2 : ℚ) ^ 89 ∧
    fullByteOracleBound3 Q 1 1 U < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  full_byte_adaptive_power_bound3 96 (by decide) (by decide)

/-- Adaptive budget `Q = 2^120, k = 1, h = 1` for `extractByteCampaignV3M`. -/
theorem full_byte_adaptive_Q120_bound3 :
    let Q := 2 ^ 120
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (U + C_log_byte * Q + C_acc_byte * 1) 1 < 1 / (2 : ℚ) ^ 41 ∧
    fullByteOracleBound3 Q 1 1 U < 1 / (2 : ℚ) ^ 13 := by
  dsimp only
  have hcast120 : ((2 ^ 120 : ℕ) : ℚ) = (2 : ℚ) ^ 120 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2_ge37 : (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by decide)
  have ht : ((baselineAdversaryWork (2 ^ 120) 0 1 + C_log_byte * 2 ^ 120 + C_acc_byte * 1 : ℕ) : ℚ) ≤
      9753 * (2 : ℚ) ^ 120 := by
    unfold baselineAdversaryWork totalOracleCalls
    rw [C_log_byte_eq, C_acc_byte_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, hcast120, Nat.cast_ofNat]
    have h1 : (3840 * 1369 + 99014419355 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
    linarith
  have hp : poseidonBound (baselineAdversaryWork (2 ^ 120) 0 1 + C_log_byte * 2 ^ 120 + C_acc_byte * 1) 1 <
      1 / (2 : ℚ) ^ 41 :=
    poseidonBound_lt_scaled _ 9753 120 41 29 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 9753 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37)
      (by
        have h1 : (9753 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
        have h2 : (9753 : ℚ) * (2 : ℚ) ^ 120 ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 120 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 14 * (2 : ℚ) ^ 120 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hJ : J (2 ^ 120) < (2 / 10 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    have h1 := J_le_simple (2 ^ 120)
    refine lt_of_le_of_lt h1 ?_
    rw [hcast120]
    have hlin : (2 : ℚ) ^ 120 ≤ (1 / 1000 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 := by
      have hsmall : (1 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 120 :=
        (by norm_num : (1 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 37).trans
          (mul_le_mul_of_nonneg_left h2_ge37 (by positivity))
      have hmul := mul_le_mul_of_nonneg_right hsmall (show (0 : ℚ) ≤ (2 : ℚ) ^ 120 by positivity)
      linarith [sq ((2 : ℚ) ^ 120)]
    have hnum : 3 / 2 * ((2 : ℚ) ^ 120) ^ 2 + (2 : ℚ) ^ 120 ≤ (155 / 100 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 := by
      nlinarith [sq_nonneg ((2 : ℚ) ^ 120)]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (by positivity)) ?_
    have hpow : (2 : ℚ) ^ 256 = 8 * ((2 : ℚ) ^ 120) ^ 2 * (2 : ℚ) ^ 13 := by
      rw [← pow_mul, show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_add, ← pow_add]
    rw [hpow]
    have hdiv : (155 / 100 : ℚ) * ((2 : ℚ) ^ 120) ^ 2 / (8 * ((2 : ℚ) ^ 120) ^ 2 * (2 : ℚ) ^ 13) =
        (155 / 800 : ℚ) * (1 / (2 : ℚ) ^ 13) := by field_simp; ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have hQterm : ((2 ^ 120 : ℕ) : ℚ) * (factor * readLimit) ≤
      (660 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    have hf : factor ≤ 1 + 1 / (2 : ℚ) ^ 95 := by linarith [factor_small]
    have hr : (0 : ℚ) ≤ ((2 ^ 120 : ℕ) : ℚ) * readLimit := by unfold readLimit unit133; positivity
    have h1 : ((2 ^ 120 : ℕ) : ℚ) * (factor * readLimit) ≤
        ((2 ^ 120 : ℕ) : ℚ) * readLimit + ((2 ^ 120 : ℕ) : ℚ) * readLimit * (1 / (2 : ℚ) ^ 95) := by
      have : ((2 ^ 120 : ℕ) : ℚ) * (factor * readLimit) = ((2 ^ 120 : ℕ) : ℚ) * readLimit * factor := by ring
      rw [this]; nlinarith
    have hqr : ((2 ^ 120 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
      unfold readLimit unit133; rw [hcast120]
      have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 120 * (2 : ℚ) ^ 13 := by rw [← pow_add]
      rw [hpow]; field_simp
    have hsh := readLimit_shift 120 (by decide)
    simp only [show 133 - 120 = 13 by rfl] at hsh
    linarith
  have hp_small : 1 / (2 : ℚ) ^ 41 < (1 / 100 : ℚ) * (1 / (2 : ℚ) ^ 13) := by
    have hpow : (2 : ℚ) ^ 41 = (2 : ℚ) ^ 28 * (2 : ℚ) ^ 13 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 28 * (2 : ℚ) ^ 13) = (1 / (2 : ℚ) ^ 28) * (1 / (2 : ℚ) ^ 13) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  refine ⟨hp, ?_⟩
  unfold fullByteOracleBound3
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ 13 := by positivity
  linarith

/-- Uniform multi-submission bound for `extractByteCampaignV3M` at `Q = 2^96`, `k = 2^m` (`m ≤ 40`). -/
theorem full_byte_adaptive_Q96_shared_bound3 (m : ℕ) (hm : m ≤ 40) :
    let Q := 2 ^ 96
    let k := 2 ^ m
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (U + C_log_byte * Q + C_acc_byte * k) 1 < 1 / (2 : ℚ) ^ 89 ∧
    fullByteOracleBound3 Q k 1 U < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
  dsimp only
  have hcast96 : ((2 ^ 96 : ℕ) : ℚ) = (2 : ℚ) ^ 96 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcastm : ((2 ^ m : ℕ) : ℚ) = (2 : ℚ) ^ m := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2m_le40 : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ 40 := pow_le_pow_right₀ (by norm_num) hm
  have h2_ge37 : (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) (by decide)
  have ht : ((baselineAdversaryWork (2 ^ 96) 0 (2 ^ m) + C_log_byte * 2 ^ 96 +
      C_acc_byte * 2 ^ m : ℕ) : ℚ) ≤ 9753 * (2 : ℚ) ^ 96 := by
    unfold baselineAdversaryWork totalOracleCalls
    rw [C_log_byte_eq, C_acc_byte_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast96, hcastm]
    have h1 : (3840 * 1369 + 99014419355 : ℚ) * (2 : ℚ) ^ m ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 :=
      mul_le_mul (by norm_num) h2m_le40 (by positivity) (by positivity)
    have h2 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 96 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hp : poseidonBound (baselineAdversaryWork (2 ^ 96) 0 (2 ^ m) + C_log_byte * 2 ^ 96 +
      C_acc_byte * 2 ^ m) 1 < 1 / (2 : ℚ) ^ 89 :=
    poseidonBound_lt_scaled _ 9753 96 89 29 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 9753 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37)
      (by
        have h1 : (9753 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
        have h2 : (9753 : ℚ) * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 96 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 14 * (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
  have hJ : J (2 ^ 96) < 1 / (2 : ℚ) ^ 61 :=
    J_lt_scaled (2 ^ 96) 2 96 61 3 (by rw [hcast96]; linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ 96 by positivity])
      (by norm_num) ((by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 37).trans h2_ge37) (by norm_num) (by decide)
  have hQterm : ((2 ^ 96 : ℕ) : ℚ) * (factor * readLimit) ≤
      (660 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hf : factor ≤ 1 + 1 / (2 : ℚ) ^ 95 := by linarith [factor_small]
    have hr : (0 : ℚ) ≤ ((2 ^ 96 : ℕ) : ℚ) * readLimit := by unfold readLimit unit133; positivity
    have h1 : ((2 ^ 96 : ℕ) : ℚ) * (factor * readLimit) ≤
        ((2 ^ 96 : ℕ) : ℚ) * readLimit + ((2 ^ 96 : ℕ) : ℚ) * readLimit * (1 / (2 : ℚ) ^ 95) := by
      have : ((2 ^ 96 : ℕ) : ℚ) * (factor * readLimit) = ((2 ^ 96 : ℕ) : ℚ) * readLimit * factor := by ring
      rw [this]; nlinarith
    have hqr : ((2 ^ 96 : ℕ) : ℚ) * readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
      unfold readLimit unit133; rw [hcast96]
      have hpow : (2 : ℚ) ^ 133 = (2 : ℚ) ^ 96 * (2 : ℚ) ^ 37 := by rw [← pow_add]
      rw [hpow]; field_simp
    have hsh := readLimit_shift 96 (by decide)
    simp only [show 133 - 96 = 37 by rfl] at hsh
    linarith
  have hsmall_J : 1 / (2 : ℚ) ^ 61 < (1 / 2000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 61 = (2 : ℚ) ^ 24 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 24 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 24) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  have hsmall_P : 1 / (2 : ℚ) ^ 89 < (1 / 2000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
    have hpow : (2 : ℚ) ^ 89 = (2 : ℚ) ^ 52 * (2 : ℚ) ^ 37 := by rw [← pow_add]
    rw [hpow]
    have hdiv : 1 / ((2 : ℚ) ^ 52 * (2 : ℚ) ^ 37) = (1 / (2 : ℚ) ^ 52) * (1 / (2 : ℚ) ^ 37) := by ring
    rw [hdiv]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]; norm_num
  refine ⟨hp, ?_⟩
  unfold fullByteOracleBound3
  linarith

theorem full_byte_adaptive_Q96_k20_bound3 :
    let Q := 2 ^ 96
    let k := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (U + C_log_byte * Q + C_acc_byte * k) 1 < 1 / (2 : ℚ) ^ 89 ∧
    fullByteOracleBound3 Q k 1 U < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  full_byte_adaptive_Q96_shared_bound3 20 (by decide)

theorem full_byte_adaptive_Q96_k40_bound3 :
    let Q := 2 ^ 96
    let k := 2 ^ 40
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (U + C_log_byte * Q + C_acc_byte * k) 1 < 1 / (2 : ℚ) ^ 89 ∧
    fullByteOracleBound3 Q k 1 U < (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  full_byte_adaptive_Q96_shared_bound3 40 (by decide)

/-- Multi-extraction with `U = 3840 * 1369 * k` and full byte-trace indexing at `k = 2^116`:
both for `Q = 0` and even if all `1369 * 2^116` submission oracle calls are indexed in `z`,
`poseidonBound < 1/2`. -/
theorem multi_extraction_full_byte_with_U3 :
    poseidonBound (baselineAdversaryWork 0 0 (2 ^ 116) + C_log_byte * 0 +
      C_acc_byte * 2 ^ 116) 1 < 1 / 2 ∧
    poseidonBound (baselineAdversaryWork 0 0 (2 ^ 116) + C_log_byte * (1369 * 2 ^ 116) +
      C_acc_byte * 2 ^ 116) 1 < 1 / 2 := by
  have hcast116 : ((2 ^ 116 : ℕ) : ℚ) = (2 : ℚ) ^ 116 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hbig : poseidonBound (baselineAdversaryWork 0 0 (2 ^ 116) + C_log_byte * (1369 * 2 ^ 116) +
      C_acc_byte * 2 ^ 116) 1 < 1 / 2 := by
    have ht : ((baselineAdversaryWork 0 0 (2 ^ 116) + C_log_byte * (1369 * 2 ^ 116) +
        C_acc_byte * 2 ^ 116 : ℕ) : ℚ) ≤ 107113204507 * (2 : ℚ) ^ 116 := by
      unfold baselineAdversaryWork totalOracleCalls
      rw [C_log_byte_eq, C_acc_byte_eq]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast116]
      linarith
    have hp := poseidonBound_lt_scaled _ 107113204507 116 1 77 ⟨_, rfl⟩ ht (by norm_num)
      ((by norm_num : (10 * 107113204507 : ℚ) ≤ (2 : ℚ) ^ 41).trans
        (pow_le_pow_right₀ (by norm_num) (by decide)))
      (by
        have h1 : (107113204507 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
        have h2 : (107113204507 : ℚ) * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) _ rfl
    simpa using hp
  refine ⟨lt_of_le_of_lt (poseidonBound_mono ?_) hbig, hbig⟩
  omega

#print axioms extractCampaignV3M_work_le
#print axioms campaign_security_with_extractor3
#print axioms byteOracle_security_with_extractor3
#print axioms full_byteOracle_security_with_extractor3
#print axioms J_mono
#print axioms byteOracleBound3_le_combined
#print axioms fresh_submission_133_bits3
#print axioms adaptive_Q64_bound3
#print axioms adaptive_Q80_bound3
#print axioms adaptive_Q96_bound3
#print axioms adaptive_Q120_bound3
#print axioms adaptive_Q96_k20_shared_bound3
#print axioms adaptive_Q96_k40_shared_bound3
#print axioms multi_extraction_safe_below_crossing3
#print axioms byte_fresh_bound3
#print axioms byte_adaptive_power_bound3
#print axioms byte_adaptive_Q120_bound3
#print axioms byte_adaptive_Q96_shared_bound3
#print axioms multi_extraction_with_U3
#print axioms full_byte_fresh_bound3
#print axioms full_byte_adaptive_Q64_bound3
#print axioms full_byte_adaptive_Q80_bound3
#print axioms full_byte_adaptive_Q96_bound3
#print axioms full_byte_adaptive_Q120_bound3
#print axioms full_byte_adaptive_Q96_k20_bound3
#print axioms full_byte_adaptive_Q96_k40_bound3
#print axioms multi_extraction_full_byte_with_U3

end V2.Cost3.Security
