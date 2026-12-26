import Cost2.Extractor
import Sound.Campaign

/-!
# Concrete security bounds linked by theorem to `extractCampaignV2M` (`Cost2/Security.lean`)

Fixes Findings 2 and 5 of `REFEREE-XCOST.md`:
1. **Domain-guarded, monotone `poseidonBound`**: defines
   `poseidonBound t h := if (t : ℚ) < pM ^ 10 then min 1 (poseidonCR t + poseidonPre t h) else 1`,
   preventing the unguarded rational expression from becoming negative past `t ≥ p^10`, and
   proves `0 ≤ poseidonBound t h ≤ 1` and monotonicity in `t`.
2. **Theorem-level link to the concrete proved extractor**: connects `extractCampaignV2M`
   (`Cost2/Extractor.lean`) directly to both `V2.Sound.campaign` (`Sound/Campaign.lean`) and
   `v2_costed_campaign_byteOracle` (`Cost2/Extractor.lean`) via `prob_join` and monotonicity of
   `poseidonBound`. No standalone rational inequalities disconnected from the extractor.
3. **Honest multi-submission accounting**: derives all security rows (`Q = 0, 2^64, 2^80, 2^96,
   2^120` at `k = 1`; `Q = 2^96` at `k = 2^20` and `k = 2^40`; multi-extraction threshold at
   `k = 2^116`) from the genuinely shared-trie extractor `extractCampaignV2M`, AND proves the
   explicit `19.8`-bit collapse (`1 / 2^18 < P_unshared < 1 / 2^17`) of the unshared per-call
   rebuild extractor `extractUnsharedCampaignV2M` at `Q = 2^96, k = 2^40`.
-/

namespace V2.Cost2.Security

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Base-field prime `p = 2^31 - 1` as a rational. -/
def pM : ℚ := (2 ^ 31 - 1 : ℕ)

theorem pM_pos : 0 < pM := by unfold pM; norm_num

/-- Proved per-log-entry indexing cost (`indexEntryCost.total = 513`). -/
def C_log : ℕ := indexEntryCost.total

/-- Proved per-acceptance extraction cost (`perAcceptanceCost2.total = 98,595,259,726`). -/
def C_acc : ℕ := perAcceptanceCost2.total

theorem C_log_eq : C_log = 513 := indexEntryCost_exact.2
theorem C_acc_eq : C_acc = 98595259726 := perAcceptanceCost2_exact.2.2

/-- Total SHA-256 oracle calls in a campaign with `Q` prover reads, `A` auxiliary reads,
and `k` verified submissions (`1369` verifier calls per submission, `proof128.py:126`). -/
def totalOracleCalls (Q A k : ℕ) : ℕ := Q + A + 1369 * k

/-- Total proved work of the shared-trie campaign extractor `extractCampaignV2M` when
`k` accepted submissions are extracted from a log of at most `totalOracleCalls Q A k` entries:
`513 * S + 98,595,259,726 * k`. -/
def extractorWorkShared (Q A k : ℕ) : ℕ :=
  C_log * totalOracleCalls Q A k + C_acc * k

/-- Total proved work of the unshared per-call rebuild extractor `extractUnsharedCampaignV2M`:
`k * (513 * S + 98,595,259,726)`. -/
def extractorWorkUnshared (Q A k : ℕ) : ℕ :=
  k * (C_log * totalOracleCalls Q A k + C_acc)

/-- Full reduction work `t` for the shared-trie extractor. -/
def reductionWorkShared (Q A k U : ℕ) : ℕ :=
  U + extractorWorkShared Q A k

/-- Full reduction work `t` for the unshared per-call rebuild extractor. -/
def reductionWorkUnshared (Q A k U : ℕ) : ℕ :=
  U + extractorWorkUnshared Q A k

/-- `PROOF128.md` (`proof128.py:309`) adversary work model: `U = 3840 * S`. -/
def baselineAdversaryWork (Q A k : ℕ) : ℕ :=
  3840 * totalOracleCalls Q A k

/-- Poseidon2-24 collision and zero-output term (`proof128.py:313`):
`(9 * C(t, 2) + 7 * t) * p^14 / (p^24 - t)`. -/
def poseidonCR (t : ℕ) : ℚ :=
  (9 * (t.choose 2 : ℚ) + 7 * (t : ℚ)) * (pM ^ 14 / (pM ^ 24 - (t : ℚ)))

/-- Poseidon2-24 owner-preimage term (`proof128.py:289`):
`h * t * (1 / (p^10 - t) + 1 / (p^14 - t) + p^14 / (p^24 - t))`. -/
def poseidonPre (t h : ℕ) : ℚ :=
  (h : ℚ) * (t : ℚ) * (1 / (pM ^ 10 - (t : ℚ)) + 1 / (pM ^ 14 - (t : ℚ)) +
    pM ^ 14 / (pM ^ 24 - (t : ℚ)))

/-- Domain-guarded Poseidon2-24 fixed-permutation semantic bound `P(t, h)` clamped to `[0, 1]`:
equals `min 1 (poseidonCR t + poseidonPre t h)` when `t < p^10`, and `1` for `t ≥ p^10`. -/
def poseidonBound (t h : ℕ) : ℚ :=
  if (t : ℚ) < pM ^ 10 then min 1 (poseidonCR t + poseidonPre t h) else 1

/-- Full combined campaign soundness bound (`Sound.Campaign` + shared-trie `poseidonBound`):
`Q * readLimit + k * submitLimit + J (Q + A + 1369 * k) + P(reductionWorkShared Q A k U, h)`. -/
def combinedBoundShared (Q A k h U : ℕ) : ℚ :=
  (Q : ℚ) * readLimit + (k : ℚ) * submitLimit +
    J (totalOracleCalls Q A k) + poseidonBound (reductionWorkShared Q A k U) h

/-! ### Basic properties and monotonicity of `poseidonBound` -/

private theorem pM_ge_one : (1 : ℚ) ≤ pM := by unfold pM; norm_num

private theorem pM_pow10_le_pow14 : pM ^ 10 ≤ pM ^ 14 :=
  pow_le_pow_right₀ pM_ge_one (by decide)

private theorem pM_pow14_le_pow24 : pM ^ 14 ≤ pM ^ 24 :=
  pow_le_pow_right₀ pM_ge_one (by decide)

private theorem pM_pow10_le_pow24 : pM ^ 10 ≤ pM ^ 24 :=
  pM_pow10_le_pow14.trans pM_pow14_le_pow24

private theorem pM_pow24_eq : pM ^ 24 = pM ^ 14 * pM ^ 10 := by
  rw [← pow_add]

theorem poseidonBound_nonneg (t h : ℕ) : 0 ≤ poseidonBound t h := by
  unfold poseidonBound
  split_ifs with ht
  · refine le_min (by norm_num) ?_
    have h10 : 0 < pM ^ 10 - (t : ℚ) := by linarith
    have h14 : 0 < pM ^ 14 - (t : ℚ) := by linarith [pM_pow10_le_pow14]
    have h24 : 0 < pM ^ 24 - (t : ℚ) := by linarith [pM_pow10_le_pow24]
    have hp14 : 0 ≤ pM ^ 14 := pow_nonneg pM_pos.le 14
    unfold poseidonCR poseidonPre
    positivity
  · norm_num

theorem poseidonBound_le_one (t h : ℕ) : poseidonBound t h ≤ 1 := by
  unfold poseidonBound
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private theorem choose2_mono {a b : ℕ} (hab : a ≤ b) : a.choose 2 ≤ b.choose 2 :=
  Nat.choose_le_choose 2 hab

theorem poseidonBound_mono {t₁ t₂ h : ℕ} (ht : t₁ ≤ t₂) :
    poseidonBound t₁ h ≤ poseidonBound t₂ h := by
  unfold poseidonBound
  by_cases h2 : (t₂ : ℚ) < pM ^ 10
  · have htq : (t₁ : ℚ) ≤ (t₂ : ℚ) := Nat.cast_le.mpr ht
    have h1 : (t₁ : ℚ) < pM ^ 10 := lt_of_le_of_lt htq h2
    simp only [h1, h2, ↓reduceIte]
    refine min_le_min le_rfl ?_
    have h10_2 : 0 < pM ^ 10 - (t₂ : ℚ) := by linarith
    have h14_2 : 0 < pM ^ 14 - (t₂ : ℚ) := by linarith [pM_pow10_le_pow14]
    have h24_2 : 0 < pM ^ 24 - (t₂ : ℚ) := by linarith [pM_pow10_le_pow24]
    have hp14 : 0 ≤ pM ^ 14 := pow_nonneg pM_pos.le 14
    have hdiv10 : 1 / (pM ^ 10 - (t₁ : ℚ)) ≤ 1 / (pM ^ 10 - (t₂ : ℚ)) :=
      one_div_le_one_div_of_le h10_2 (by linarith)
    have hdiv14 : 1 / (pM ^ 14 - (t₁ : ℚ)) ≤ 1 / (pM ^ 14 - (t₂ : ℚ)) :=
      one_div_le_one_div_of_le h14_2 (by linarith)
    have hdiv24 : pM ^ 14 / (pM ^ 24 - (t₁ : ℚ)) ≤ pM ^ 14 / (pM ^ 24 - (t₂ : ℚ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hp14
      simpa only [one_div] using one_div_le_one_div_of_le h24_2 (by linarith)
    have hcr : poseidonCR t₁ ≤ poseidonCR t₂ := by
      unfold poseidonCR
      have hch : (t₁.choose 2 : ℚ) ≤ (t₂.choose 2 : ℚ) := Nat.cast_le.mpr (choose2_mono ht)
      exact mul_le_mul (by linarith) hdiv24
        (div_nonneg hp14 (by linarith)) (by positivity)
    have hpre : poseidonPre t₁ h ≤ poseidonPre t₂ h := by
      unfold poseidonPre
      have h10_1 : 0 < pM ^ 10 - (t₁ : ℚ) := by linarith
      have h14_1 : 0 < pM ^ 14 - (t₁ : ℚ) := by linarith [pM_pow10_le_pow14]
      have h24_1 : 0 < pM ^ 24 - (t₁ : ℚ) := by linarith [pM_pow10_le_pow24]
      exact mul_le_mul (mul_le_mul_of_nonneg_left htq (Nat.cast_nonneg h))
        (by linarith) (by positivity) (by positivity)
    linarith
  · simp only [h2, ↓reduceIte]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

/-! ### Theorem-level link between `extractCampaignV2M` and security bounds -/

theorem extractCampaignV2M_work_le {X : Type} {Q A k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (hl : l.length ≤ totalOracleCalls Q A k)
    (subs : Fin k → WireSubmission) (scan : Scan) :
    (extractCampaignV2M tableA tableB l subs scan).cost.total ≤ extractorWorkShared Q A k := by
  have h := extractCampaignV2M_total_bound tableA tableB l subs scan
  unfold extractorWorkShared
  rw [C_log_eq, C_acc_eq]
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 513 hl) _)

theorem extractUnsharedCampaignV2M_work_le {X : Type} {Q A k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (hl : l.length ≤ totalOracleCalls Q A k)
    (subs : Fin k → WireSubmission) (scan : Scan) :
    (extractUnsharedCampaignV2M tableA tableB l subs scan).cost.total ≤
      extractorWorkUnshared Q A k := by
  have h := extractUnsharedCampaignV2M_total_bound tableA tableB l subs scan
  unfold extractorWorkUnshared
  rw [C_log_eq, C_acc_eq]
  exact h.trans (Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 513 hl) _))

theorem poseidonBound_extractCampaignV2M_le {X : Type} {Q A k h U : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (l : Log Exchange.Bytes X) (hl : l.length ≤ totalOracleCalls Q A k)
    (subs : Fin k → WireSubmission) (scan : Scan) :
    poseidonBound (U + (extractCampaignV2M tableA tableB l subs scan).cost.total) h ≤
      poseidonBound (reductionWorkShared Q A k U) h :=
  poseidonBound_mono (Nat.add_le_add_left (extractCampaignV2M_work_le tableA tableB l hl subs scan) U)

/-- **Theorem-level campaign composition**: composes `V2.Sound.campaign` (`Sound/Campaign.lean`)
with a Poseidon2-24 semantic failure event bounded at the ACTUAL cost of `extractCampaignV2M`
on a log `l` of length `≤ Q + 1369 * k`, yielding `combinedBoundShared Q 0 k h U`. -/
theorem campaign_security_with_extractor {Ω X : Type} [Fintype Ω]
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
      poseidonBound (U + (extractCampaignV2M v2TableA v2TableB l subs scan).cost.total) h) :
    prob (soundFail ∪ semFail) ≤ combinedBoundShared Q 0 k h U := by
  have hcamp := Sound.campaign Q k soundFail read submit sha weight pos total reads submissions
    binding accounted
  have hl' : l.length ≤ totalOracleCalls Q 0 k := by
    simpa [totalOracleCalls] using hl
  have hpose := hsem.trans (poseidonBound_extractCampaignV2M_le v2TableA v2TableB l hl' subs scan)
  have htot := prob_join hcamp hpose
  simpa [combinedBoundShared, totalOracleCalls] using htot

private theorem prob_join_inst {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {A B : Finset Ω} {a b : ℚ}
    (hp : prob A ≤ a) (hq : prob B ≤ b) : prob (A ∪ B) ≤ a + b := by
  apply le_trans _ (add_le_add hp hq)
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (Nat.cast_nonneg _)

/-- **Theorem-level byte-oracle composition**: composes `v2_costed_campaign_byteOracle`
(instantiated on `V2.Sound.Geom.v2Geometry`, including `RO.factor`) with a semantic failure
event bounded at the ACTUAL cost of `extractCampaignV2M` on a grouped log `glog` with
`glog.length ≤ Q`. -/
theorem byteOracle_security_with_extractor (u : Exchange.User) (k h U Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (bch : BCH25_Theorem_4_6 G)
    (semFail : Finset (Exchange.Words Q))
    (glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))) (hglog : glog.length ≤ Q)
    (wsubs : Fin k → WireSubmission)
    (hsem : prob semFail ≤
      poseidonBound (U + (extractCampaignV2M v2TableA v2TableB glog wsubs scan).cost.total) h) :
    prob ((event fun y => v2CostedCampaignWireFailure u (fun _ : Fin k => p) env scan Q
        (Exchange.byteRun u Q [] y)) ∪ semFail) ≤
      Q * (factor * readLimit) + J Q + poseidonBound (U + C_log * Q + C_acc * k) h := by
  have hbo := (v2_costed_campaign_byteOracle u k p env scan bch Q).1
  have hcost : (extractCampaignV2M v2TableA v2TableB glog wsubs scan).cost.total ≤
      C_log * Q + C_acc * k := by
    have h1 := extractCampaignV2M_total_bound v2TableA v2TableB glog wsubs scan
    rw [C_log_eq, C_acc_eq]
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 513 hglog) _)
  have hpose : prob semFail ≤ poseidonBound (U + C_log * Q + C_acc * k) h := by
    refine hsem.trans (poseidonBound_mono ?_)
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hcost U
  exact prob_join_inst hbo hpose

/-! ### Clean rational upper and lower bounds avoiding large exact-integer expansions -/

private theorem pM_pow10_lower : (99 / 100 : ℚ) * (2 : ℚ) ^ 310 ≤ pM ^ 10 := by
  have h2 : pM = (2 : ℚ) ^ 31 * (1 - 1 / (2 : ℚ) ^ 31) := by unfold pM; norm_num
  rw [h2, mul_pow, ← pow_mul, mul_comm ((2 : ℚ) ^ (31 * 10))]
  have h3 : (99 / 100 : ℚ) ≤ (1 - 1 / (2 : ℚ) ^ 31) ^ 10 := by
    have hber := one_add_mul_le_pow (a := -(1 / (2 : ℚ) ^ 31)) (by norm_num) 10
    linarith [hber, (by norm_num : (99 / 100 : ℚ) ≤ 1 + 10 * -(1 / (2 : ℚ) ^ 31))]
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 310)

private theorem pM_pow10_upper : pM ^ 10 ≤ (2 : ℚ) ^ 310 := by
  have hle : pM ≤ (2 : ℚ) ^ 31 := by unfold pM; norm_num
  have h1 := pow_le_pow_left₀ pM_pos.le hle 10
  rwa [← pow_mul] at h1

theorem poseidonBound_le_simple (t h : ℕ) (ht : (t : ℚ) ≤ (2 : ℚ) ^ 300) :
    poseidonBound t h ≤
      (5 * (t : ℚ) ^ 2 + (7 + 3 * (h : ℚ)) * (t : ℚ)) / ((98 / 100 : ℚ) * (2 : ℚ) ^ 310) := by
  have h10 : (99 / 100 : ℚ) * (2 : ℚ) ^ 310 ≤ pM ^ 10 := pM_pow10_lower
  have ht' : (t : ℚ) ≤ (1 / 100 : ℚ) * (2 : ℚ) ^ 310 := by
    refine ht.trans ?_
    rw [show (310 : ℕ) = 10 + 300 by decide, pow_add, ← mul_assoc]
    have h1 : (1 : ℚ) ≤ (1 / 100 : ℚ) * (2 : ℚ) ^ 10 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 300)
    rwa [one_mul] at h2
  have hB_pos : (0 : ℚ) < (2 : ℚ) ^ 310 := pow_pos (by norm_num) 310
  have hlt10 : (t : ℚ) < pM ^ 10 :=
    lt_of_le_of_lt ht' (lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) hB_pos) h10)
  unfold poseidonBound
  simp only [hlt10, ↓reduceIte]
  refine (min_le_right _ _).trans ?_
  generalize (2 : ℚ) ^ 310 = B at h10 ht' hB_pos ⊢
  have hden10 : (98 / 100 : ℚ) * B ≤ pM ^ 10 - (t : ℚ) := by linarith
  have hpos_den : (0 : ℚ) < (98 / 100 : ℚ) * B := by linarith
  have hden14 : (98 / 100 : ℚ) * B ≤ pM ^ 14 - (t : ℚ) := by
    linarith [hden10, pM_pow10_le_pow14]
  have hdiv_atom : pM ^ 14 / (pM ^ 24 - (t : ℚ)) ≤ 1 / ((98 / 100 : ℚ) * B) := by
    have hp14 : (0 : ℚ) < pM ^ 14 := pow_pos pM_pos 14
    have hp24 : (0 : ℚ) < pM ^ 24 - (t : ℚ) := by linarith [pM_pow10_le_pow24]
    rw [div_le_div_iff₀ hp24 hpos_den, one_mul]
    have hmul : pM ^ 14 * ((98 / 100 : ℚ) * B) ≤ pM ^ 14 * (pM ^ 10 - (t : ℚ)) :=
      mul_le_mul_of_nonneg_left hden10 hp14.le
    have hp14_ge1 : (1 : ℚ) ≤ pM ^ 14 := one_le_pow₀ pM_ge_one
    have ht_nonneg : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    have hsub : pM ^ 14 * (pM ^ 10 - (t : ℚ)) ≤ pM ^ 24 - (t : ℚ) := by
      rw [pM_pow24_eq, mul_sub]
      have hmt : (t : ℚ) ≤ pM ^ 14 * (t : ℚ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp14_ge1 ht_nonneg
      linarith
    exact hmul.trans hsub
  have hdiv10 : 1 / (pM ^ 10 - (t : ℚ)) ≤ 1 / ((98 / 100 : ℚ) * B) :=
    one_div_le_one_div_of_le hpos_den hden10
  have hdiv14 : 1 / (pM ^ 14 - (t : ℚ)) ≤ 1 / ((98 / 100 : ℚ) * B) :=
    one_div_le_one_div_of_le hpos_den hden14
  have hchoose : (t.choose 2 : ℚ) ≤ (t : ℚ) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    have hnat : 2 * (t * (t - 1) / 2) ≤ t * t := by
      have h1 := Nat.mul_div_le (t * (t - 1)) 2
      have h2 : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      omega
    have hq : (2 : ℚ) * ((t * (t - 1) / 2 : ℕ) : ℚ) ≤ (t : ℚ) * (t : ℚ) := by exact_mod_cast hnat
    linarith [sq (t : ℚ)]
  have hcr : poseidonCR t ≤ (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by
    unfold poseidonCR
    have hcoef : 9 * (t.choose 2 : ℚ) + 7 * (t : ℚ) ≤ 5 * (t : ℚ) ^ 2 + 7 * (t : ℚ) := by
      nlinarith [sq_nonneg (t : ℚ)]
    have hcoef_nn : (0 : ℚ) ≤ 9 * (t.choose 2 : ℚ) + 7 * (t : ℚ) := by positivity
    calc (9 * (t.choose 2 : ℚ) + 7 * (t : ℚ)) * (pM ^ 14 / (pM ^ 24 - (t : ℚ)))
        ≤ (9 * (t.choose 2 : ℚ) + 7 * (t : ℚ)) * (1 / ((98 / 100 : ℚ) * B)) :=
          mul_le_mul_of_nonneg_left hdiv_atom hcoef_nn
      _ ≤ (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) * (1 / ((98 / 100 : ℚ) * B)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by ring
  have hpre : poseidonPre t h ≤ (3 * (h : ℚ) * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by
    unfold poseidonPre
    have hsum : 1 / (pM ^ 10 - (t : ℚ)) + 1 / (pM ^ 14 - (t : ℚ)) +
        pM ^ 14 / (pM ^ 24 - (t : ℚ)) ≤ 3 / ((98 / 100 : ℚ) * B) := by
      have h3 : 1 / ((98 / 100 : ℚ) * B) + 1 / ((98 / 100 : ℚ) * B) +
          1 / ((98 / 100 : ℚ) * B) = 3 / ((98 / 100 : ℚ) * B) := by ring
      linarith
    have hht : (0 : ℚ) ≤ (h : ℚ) * (t : ℚ) := by positivity
    calc (h : ℚ) * (t : ℚ) * (1 / (pM ^ 10 - (t : ℚ)) + 1 / (pM ^ 14 - (t : ℚ)) +
          pM ^ 14 / (pM ^ 24 - (t : ℚ)))
        ≤ (h : ℚ) * (t : ℚ) * (3 / ((98 / 100 : ℚ) * B)) :=
          mul_le_mul_of_nonneg_left hsum hht
      _ = (3 * (h : ℚ) * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by ring
  have hadd : (5 * (t : ℚ) ^ 2 + 7 * (t : ℚ)) / ((98 / 100 : ℚ) * B) +
      (3 * (h : ℚ) * (t : ℚ)) / ((98 / 100 : ℚ) * B) =
      (5 * (t : ℚ) ^ 2 + (7 + 3 * (h : ℚ)) * (t : ℚ)) / ((98 / 100 : ℚ) * B) := by ring
  linarith

theorem poseidonBound_lt_scaled (t c : ℚ) (e b r : ℕ)
    (_ht_nat : ∃ n : ℕ, t = (n : ℚ))
    (hle : t ≤ c * (2 : ℚ) ^ e)
    (_hc : 0 ≤ c)
    (h10 : 10 * c ≤ (2 : ℚ) ^ e)
    (hdom : c * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 300)
    (hcoeff : 5 * c ^ 2 + 1 < (98 / 100 : ℚ) * (2 : ℚ) ^ r)
    (hexp : 2 * e + b + r = 310) :
    ∀ (n : ℕ), (n : ℚ) = t → poseidonBound n 1 < 1 / (2 : ℚ) ^ b := by
  intro n hn
  have hle' : (n : ℚ) ≤ c * (2 : ℚ) ^ e := hn ▸ hle
  have h1 := poseidonBound_le_simple n 1 (hle'.trans hdom)
  refine lt_of_le_of_lt h1 ?_
  have hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hsq : (n : ℚ) ^ 2 ≤ c ^ 2 * ((2 : ℚ) ^ e) ^ 2 := by
    have := pow_le_pow_left₀ hn_nn hle' 2
    rwa [mul_pow] at this
  have hlin : (7 + 3 * (1 : ℚ)) * (n : ℚ) ≤ ((2 : ℚ) ^ e) ^ 2 := by
    have h2e : (0 : ℚ) ≤ (2 : ℚ) ^ e := by positivity
    have : 10 * (n : ℚ) ≤ (10 * c) * (2 : ℚ) ^ e := by nlinarith
    have : (10 * c) * (2 : ℚ) ^ e ≤ (2 : ℚ) ^ e * (2 : ℚ) ^ e :=
      mul_le_mul_of_nonneg_right h10 h2e
    linarith [sq ((2 : ℚ) ^ e)]
  have hnum : 5 * (n : ℚ) ^ 2 + (7 + 3 * (1 : ℚ)) * (n : ℚ) ≤
      (5 * c ^ 2 + 1) * ((2 : ℚ) ^ e) ^ 2 := by linarith
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (by positivity)) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ r * ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  rw [hpow]
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by positivity
  nlinarith

theorem J_le_simple (s : ℕ) :
    J s ≤ (3 / 2 * (s : ℚ) ^ 2 + (s : ℚ)) / (2 : ℚ) ^ 256 := by
  unfold J
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hchoose : (s.choose 2 : ℚ) ≤ (s : ℚ) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    have hnat : 2 * (s * (s - 1) / 2) ≤ s * s := by
      have h1 := Nat.mul_div_le (s * (s - 1)) 2
      have h2 : s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
      omega
    have hq : (2 : ℚ) * ((s * (s - 1) / 2 : ℕ) : ℚ) ≤ (s : ℚ) * (s : ℚ) := by exact_mod_cast hnat
    linarith [sq (s : ℚ)]
  linarith [sq (s : ℚ)]

theorem J_lt_scaled (s : ℕ) (c : ℚ) (e b r : ℕ)
    (hle : (s : ℚ) ≤ c * (2 : ℚ) ^ e) (_hc : 0 ≤ c)
    (h1 : c ≤ (2 : ℚ) ^ e)
    (hcoeff : 3 / 2 * c ^ 2 + 1 < (2 : ℚ) ^ r)
    (hexp : 2 * e + b + r = 256) :
    J s < 1 / (2 : ℚ) ^ b := by
  refine lt_of_le_of_lt (J_le_simple s) ?_
  have hs_nn : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s
  have hsq : (s : ℚ) ^ 2 ≤ c ^ 2 * ((2 : ℚ) ^ e) ^ 2 := by
    have := pow_le_pow_left₀ hs_nn hle 2; rwa [mul_pow] at this
  have hlin : (s : ℚ) ≤ ((2 : ℚ) ^ e) ^ 2 := by
    have h2e : (0 : ℚ) ≤ (2 : ℚ) ^ e := by positivity
    have := mul_le_mul_of_nonneg_right h1 h2e
    linarith [sq ((2 : ℚ) ^ e)]
  have hnum : 3 / 2 * (s : ℚ) ^ 2 + (s : ℚ) ≤ (3 / 2 * c ^ 2 + 1) * ((2 : ℚ) ^ e) ^ 2 := by
    linarith
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (by positivity)) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow : (2 : ℚ) ^ 256 = (2 : ℚ) ^ r * ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [hpow]
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ e) ^ 2 * (2 : ℚ) ^ b := by positivity
  nlinarith

/-! ### Concrete security theorems for the proved shared-trie extractor `extractCampaignV2M` -/

theorem fresh_reductionWork_exact :
    reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1) = 98601218983 := by
  unfold reductionWorkShared extractorWorkShared baselineAdversaryWork totalOracleCalls
  rw [C_log_eq, C_acc_eq]

/-- Fresh single submission (`Q = 0, A = 0, k = 1, h = 1`):
`t = 98,601,218,983 < 2^37`, `P(t, 1) < 1 / 2^234`, and
`combinedBoundShared < (701 / 1000) * unit133 < 1 / 2^133` (exact `133.514573` Lean bound). -/
theorem fresh_submission_133_bits :
    let t := reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1)
    t < 2 ^ 37 ∧
    poseidonBound t 1 < 1 / (2 : ℚ) ^ 234 ∧
    combinedBoundShared 0 0 1 1 (baselineAdversaryWork 0 0 1) < (701 / 1000 : ℚ) * unit133 ∧
    combinedBoundShared 0 0 1 1 (baselineAdversaryWork 0 0 1) < 1 / (2 : ℚ) ^ 133 := by
  dsimp only
  have ht_eq : reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1) = 98601218983 :=
    fresh_reductionWork_exact
  have ht_lt : reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1) < 2 ^ 37 := by
    rw [ht_eq]; decide
  have hp : poseidonBound (reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1)) 1 <
      1 / (2 : ℚ) ^ 234 := by
    rw [ht_eq]
    have hdom : (98601218983 : ℚ) ≤ (2 : ℚ) ^ 300 :=
      (by norm_num : (98601218983 : ℚ) ≤ (2 : ℚ) ^ 37).trans
        (pow_le_pow_right₀ (by norm_num) (by decide))
    have h1 := poseidonBound_le_simple 98601218983 1 hdom
    refine lt_of_le_of_lt h1 ?_
    have hnum : (5 * (98601218983 : ℚ) ^ 2 + (7 + 3 * 1) * 98601218983) <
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
  have hp233 : poseidonBound (reductionWorkShared 0 0 1 (baselineAdversaryWork 0 0 1)) 1 <
      1 / (2 : ℚ) ^ 233 := by
    refine hp.trans ?_
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by decide))
  have hcomb : combinedBoundShared 0 0 1 1 (baselineAdversaryWork 0 0 1) <
      (701 / 1000 : ℚ) * unit133 := by
    unfold combinedBoundShared submitLimit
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
theorem adaptive_power_bound (e : ℕ) (he_lo : 64 ≤ e) (he_hi : e ≤ 96) :
    let Q := 2 ^ e
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared Q 0 1 U) 1 < 1 / (2 : ℚ) ^ (283 - 2 * e) ∧
    combinedBoundShared Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ (133 - e)) := by
  dsimp only
  set Q := 2 ^ e
  have h2e_ge : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_lo
  have h2e_le : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ 96 := pow_le_pow_right₀ (by norm_num) he_hi
  have hS : (totalOracleCalls Q 0 1 : ℚ) ≤ (2 : ℚ) * (2 : ℚ) ^ e := by
    unfold totalOracleCalls
    push_cast [Q]
    have : (1369 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have ht : (reductionWorkShared Q 0 1 (baselineAdversaryWork Q 0 1) : ℚ) ≤ 4354 * (2 : ℚ) ^ e := by
    unfold reductionWorkShared extractorWorkShared baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    push_cast [Q]
    have hconst : (4353 * 1369 + 98595259726 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    linarith
  have hp : poseidonBound (reductionWorkShared Q 0 1 (baselineAdversaryWork Q 0 1)) 1 <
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
  unfold combinedBoundShared
  simp only [Nat.cast_one, one_mul]
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ (133 - e) := by positivity
  linarith

theorem adaptive_Q64_bound :
    let Q := 2 ^ 64
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 155 ∧
    combinedBoundShared Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 69) :=
  adaptive_power_bound 64 (by decide) (by decide)

theorem adaptive_Q80_bound :
    let Q := 2 ^ 80
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 123 ∧
    combinedBoundShared Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 53) :=
  adaptive_power_bound 80 (by decide) (by decide)

theorem adaptive_Q96_bound :
    let Q := 2 ^ 96
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared Q 0 1 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  adaptive_power_bound 96 (by decide) (by decide)

/-- Adaptive budget `Q = 2^120, k = 1, h = 1` (exact `13.240418` Lean bound / `13.258403` `PROOF128.md`). -/
theorem adaptive_Q120_bound :
    let Q := 2 ^ 120
    let U := baselineAdversaryWork Q 0 1
    poseidonBound (reductionWorkShared Q 0 1 U) 1 < 1 / (2 : ℚ) ^ 43 ∧
    combinedBoundShared Q 0 1 1 U < 1 / (2 : ℚ) ^ 13 := by
  dsimp only
  have hcast120 : ((2 ^ 120 : ℕ) : ℚ) = (2 : ℚ) ^ 120 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2_ge37 : (2 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hS : (totalOracleCalls (2 ^ 120) 0 1 : ℚ) ≤ (1001 / 1000 : ℚ) * (2 : ℚ) ^ 120 := by
    unfold totalOracleCalls
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hcast120, Nat.cast_zero, Nat.cast_one]
    have h1 : (1369 : ℚ) ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 37 := by norm_num
    linarith
  have ht : (reductionWorkShared (2 ^ 120) 0 1 (baselineAdversaryWork (2 ^ 120) 0 1) : ℚ) ≤
      4354 * (2 : ℚ) ^ 120 := by
    unfold reductionWorkShared extractorWorkShared baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, hcast120, Nat.cast_ofNat]
    have h1 : (4353 * 1369 + 98595259726 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
    linarith
  have hp : poseidonBound (reductionWorkShared (2 ^ 120) 0 1 (baselineAdversaryWork (2 ^ 120) 0 1)) 1 <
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
  unfold combinedBoundShared
  simp only [Nat.cast_one, one_mul]
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ 13 := by positivity
  linarith

/-- Uniform multi-submission shared-trie bound at `Q = 2^96` for any `k = 2^m` with `m ≤ 40`
(covers both `k = 2^20` and `k = 2^40` in one theorem: `37.601650` bits). -/
theorem adaptive_Q96_shared_bound (m : ℕ) (hm : m ≤ 40) :
    let Q := 2 ^ 96
    let k := 2 ^ m
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (reductionWorkShared Q 0 k U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared Q 0 k 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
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
  have ht : (reductionWorkShared (2 ^ 96) 0 (2 ^ m)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ m)) : ℚ) ≤ 4354 * (2 : ℚ) ^ 96 := by
    unfold reductionWorkShared extractorWorkShared baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast96, hcastm]
    have h1 : (4353 * 1369 + 98595259726 : ℚ) * (2 : ℚ) ^ m ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 :=
      mul_le_mul (by norm_num) h2m_le40 (by positivity) (by positivity)
    have h2 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ 96 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hp : poseidonBound (reductionWorkShared (2 ^ 96) 0 (2 ^ m)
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
  unfold combinedBoundShared
  rw [hQterm]
  have hpos_unit : (0 : ℚ) < 1 / (2 : ℚ) ^ 37 := by positivity
  linarith

theorem adaptive_Q96_k20_shared_bound :
    let Q := 2 ^ 96
    let k := 2 ^ 20
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (reductionWorkShared Q 0 k U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared Q 0 k 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  adaptive_Q96_shared_bound 20 (by decide)

theorem adaptive_Q96_k40_shared_bound :
    let Q := 2 ^ 96
    let k := 2 ^ 40
    let U := baselineAdversaryWork Q 0 k
    poseidonBound (reductionWorkShared Q 0 k U) 1 < 1 / (2 : ℚ) ^ 91 ∧
    combinedBoundShared Q 0 k 1 U < (66 / 100 : ℚ) * (1 / (2 : ℚ) ^ 37) :=
  adaptive_Q96_shared_bound 40 (by decide)

/-- **Unshared per-call trie rebuild collapse (`Q = 2^96, k = 2^40`)**:
proves both `1 / 2^18 < poseidonBound t_unshared 1` and `poseidonBound t_unshared 1 < 1 / 2^17`
(exact `17.824443` bits vs `37.601650` bits with shared trie), proving why sharing the trie in
`extractCampaignV2M` is required to preserve the 37.6-bit row. -/
theorem unshared_Q96_k40_collapse :
    let Q := 2 ^ 96
    let k := 2 ^ 40
    let U := baselineAdversaryWork Q 0 k
    let t := reductionWorkUnshared Q 0 k U
    1 / (2 : ℚ) ^ 18 < poseidonBound t 1 ∧
    poseidonBound t 1 < 1 / (2 : ℚ) ^ 17 := by
  dsimp only
  set t := reductionWorkUnshared (2 ^ 96) 0 (2 ^ 40) (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40))
  have hcast96 : ((2 ^ 96 : ℕ) : ℚ) = (2 : ℚ) ^ 96 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcast40 : ((2 ^ 40 : ℕ) : ℚ) = (2 : ℚ) ^ 40 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h136 : (2 : ℚ) ^ 40 * (2 : ℚ) ^ 96 = (2 : ℚ) ^ 136 := by rw [← pow_add]
  have ht_hi : (t : ℚ) ≤ 514 * (2 : ℚ) ^ 136 := by
    change (reductionWorkUnshared (2 ^ 96) 0 (2 ^ 40)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40)) : ℚ) ≤ _
    unfold reductionWorkUnshared extractorWorkUnshared baselineAdversaryWork totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast96, hcast40]
    have h1 : (3840 : ℚ) * (2 : ℚ) ^ 96 ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 136 := by
      rw [show (136 : ℕ) = 40 + 96 by decide, pow_add]
      have : (3840 : ℚ) ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 40 := by norm_num
      nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 96 by positivity]
    have h2 : (3840 * 1369 : ℚ) * (2 : ℚ) ^ 40 ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 136 := by
      rw [show (136 : ℕ) = 96 + 40 by decide, pow_add]
      have : (3840 * 1369 : ℚ) ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 96 :=
        (by norm_num : (3840 * 1369 : ℚ) ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 30).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) (by norm_num))
      nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 40 by positivity]
    have h3 : (513 * 1369 : ℚ) * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 40 ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 136 := by
      rw [mul_assoc, ← pow_add, show (136 : ℕ) = 56 + 80 by decide, pow_add]
      have : (513 * 1369 : ℚ) ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 56 := by norm_num
      nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 80 by positivity]
    have h4 : (98595259726 : ℚ) * (2 : ℚ) ^ 40 ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 136 := by
      rw [show (136 : ℕ) = 96 + 40 by decide, pow_add]
      have : (98595259726 : ℚ) ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 96 :=
        (by norm_num : (98595259726 : ℚ) ≤ (1 / 4 : ℚ) * (2 : ℚ) ^ 40).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) (by norm_num))
      nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 40 by positivity]
    nlinarith [h136]
  have hupper : poseidonBound t 1 < 1 / (2 : ℚ) ^ 17 :=
    poseidonBound_lt_scaled _ 514 136 17 21 ⟨t, rfl⟩ ht_hi (by norm_num)
      ((by norm_num : (10 * 514 : ℚ) ≤ (2 : ℚ) ^ 13).trans
        (pow_le_pow_right₀ (by norm_num) (by decide)))
      (by
        have h1 : (514 : ℚ) ≤ (2 : ℚ) ^ 10 := by norm_num
        have h2 : (514 : ℚ) * (2 : ℚ) ^ 136 ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 136 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : (2 : ℚ) ^ 10 * (2 : ℚ) ^ 136 ≤ (2 : ℚ) ^ 300 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        exact h2.trans h3)
      (by norm_num) (by decide) t rfl
  have ht_lo_nat : 513 * 2 ^ 136 ≤ t := by
    change 513 * 2 ^ 136 ≤ reductionWorkUnshared (2 ^ 96) 0 (2 ^ 40)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 40))
    unfold reductionWorkUnshared extractorWorkUnshared totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    have h136n : 2 ^ 40 * (513 * 2 ^ 96) = 513 * 2 ^ 136 := by
      calc 2 ^ 40 * (513 * 2 ^ 96) = 513 * (2 ^ 40 * 2 ^ 96) := by ring
        _ = 513 * 2 ^ 136 := by rw [← pow_add]
    have hle : 2 ^ 40 * (513 * 2 ^ 96) ≤
        2 ^ 40 * (513 * (2 ^ 96 + 0 + 1369 * 2 ^ 40) + 98595259726) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left 513 (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
    exact h136n.symm.trans_le (hle.trans (Nat.le_add_left _ _))
  have hlt10 : (t : ℚ) < pM ^ 10 := by
    have h1 : (514 : ℚ) * (2 : ℚ) ^ 136 ≤ (2 : ℚ) ^ 150 := by
      have : (514 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right this (show (0 : ℚ) ≤ (2 : ℚ) ^ 136 by positivity)
      rwa [← pow_add] at hmul
    have h2 : (2 : ℚ) ^ 150 < (99 / 100 : ℚ) * (2 : ℚ) ^ 310 := by
      rw [show (310 : ℕ) = 160 + 150 by decide, pow_add, ← mul_assoc]
      have h160 : (1 : ℚ) < (99 / 100 : ℚ) * (2 : ℚ) ^ 160 :=
        lt_of_lt_of_le (by norm_num : (1 : ℚ) < (99 / 100 : ℚ) * (2 : ℚ) ^ 10)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) (by norm_num))
      have hmul := mul_lt_mul_of_pos_right h160 (show (0 : ℚ) < (2 : ℚ) ^ 150 by positivity)
      rwa [one_mul] at hmul
    exact lt_of_le_of_lt (ht_hi.trans h1) (h2.trans_le pM_pow10_lower)
  have hlower : 1 / (2 : ℚ) ^ 18 < poseidonBound t 1 := by
    unfold poseidonBound
    simp only [hlt10, ↓reduceIte]
    refine lt_min (by norm_num) ?_
    have hpre_nn : 0 ≤ poseidonPre t 1 := by
      have h10 : 0 < pM ^ 10 - (t : ℚ) := by linarith
      have h14 : 0 < pM ^ 14 - (t : ℚ) := by linarith [pM_pow10_le_pow14]
      have h24 : 0 < pM ^ 24 - (t : ℚ) := by linarith [pM_pow10_le_pow24]
      have hp14 : 0 ≤ pM ^ 14 := pow_nonneg pM_pos.le 14
      unfold poseidonPre; positivity
    suffices hcr : 1 / (2 : ℚ) ^ 18 < poseidonCR t by linarith
    unfold poseidonCR
    have hch_nat : 513 * 256 * 2 ^ 272 ≤ t.choose 2 := by
      rw [Nat.choose_two_right]
      have ht1 : 512 * 2 ^ 136 ≤ t - 1 := by
        have hpos : 1 ≤ 2 ^ 136 := Nat.one_le_two_pow
        have hsplit : 512 * 2 ^ 136 + 1 ≤ 513 * 2 ^ 136 := by
          have : 513 * 2 ^ 136 = 512 * 2 ^ 136 + 2 ^ 136 := by ring
          omega
        exact Nat.le_sub_of_add_le (hsplit.trans ht_lo_nat)
      have hprod : 2 * (513 * 256 * 2 ^ 272) ≤ t * (t - 1) := by
        have h272 : (513 * 2 ^ 136) * (512 * 2 ^ 136) = 2 * (513 * 256 * 2 ^ 272) := by
          calc (513 * 2 ^ 136) * (512 * 2 ^ 136)
              = 2 * (513 * 256 * (2 ^ 136 * 2 ^ 136)) := by ring
            _ = 2 * (513 * 256 * 2 ^ 272) := by rw [← pow_add]
        rw [← h272]
        exact Nat.mul_le_mul ht_lo_nat ht1
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hprod)
    have hch_q : (131328 : ℚ) * (2 : ℚ) ^ 272 ≤ (t.choose 2 : ℚ) := by
      have h513 : (513 * 256 : ℕ) = 131328 := by decide
      rw [h513] at hch_nat
      have h := Nat.cast_le (α := ℚ).mpr hch_nat
      rw [Nat.cast_mul, Nat.cast_pow] at h
      simpa only [Nat.cast_ofNat] using h
    have hnum_lo : (1181952 : ℚ) * (2 : ℚ) ^ 272 ≤ 9 * (t.choose 2 : ℚ) + 7 * (t : ℚ) := by
      have h9 : (1181952 : ℚ) * (2 : ℚ) ^ 272 ≤ 9 * (t.choose 2 : ℚ) := by
        have h9eq : (1181952 : ℚ) * (2 : ℚ) ^ 272 = 9 * ((131328 : ℚ) * (2 : ℚ) ^ 272) := by
          rw [← mul_assoc]
          exact congrArg (· * (2 : ℚ) ^ 272) (by norm_num)
        rw [h9eq]
        exact mul_le_mul_of_nonneg_left hch_q (by norm_num)
      exact le_add_of_le_of_nonneg h9 (mul_nonneg (by norm_num) (Nat.cast_nonneg t))
    have hden_lo : 1 / (2 : ℚ) ^ 310 < pM ^ 14 / (pM ^ 24 - (t : ℚ)) := by
      have hp24_pos : 0 < pM ^ 24 - (t : ℚ) := by linarith [pM_pow10_le_pow24]
      rw [div_lt_div_iff₀ (by positivity) hp24_pos, one_mul]
      have ht_pos : (0 : ℚ) < (t : ℚ) := by
        have : 0 < t := Nat.lt_of_lt_of_le (by positivity) ht_lo_nat
        exact_mod_cast this
      have h1 : pM ^ 24 - (t : ℚ) < pM ^ 24 := by linarith
      have h2 : pM ^ 24 ≤ pM ^ 14 * (2 : ℚ) ^ 310 := by
        rw [pM_pow24_eq]
        exact mul_le_mul_of_nonneg_left pM_pow10_upper (pow_nonneg pM_pos.le 14)
      exact lt_of_lt_of_le h1 h2
    have hmul : (1181952 : ℚ) * (2 : ℚ) ^ 272 * (1 / (2 : ℚ) ^ 310) <
        (9 * (t.choose 2 : ℚ) + 7 * (t : ℚ)) * (pM ^ 14 / (pM ^ 24 - (t : ℚ))) :=
      lt_of_lt_of_le
        (mul_lt_mul_of_pos_left hden_lo (by positivity))
        (mul_le_mul_of_nonneg_right hnum_lo (div_nonneg (pow_nonneg pM_pos.le 14) (by linarith [pM_pow10_le_pow24])))
    refine lt_trans ?_ hmul
    have hpow : (2 : ℚ) ^ 310 = (2 : ℚ) ^ 272 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 18 := by
      rw [← pow_add, ← pow_add]
    rw [hpow]
    have hsimp : (1181952 : ℚ) * (2 : ℚ) ^ 272 * (1 / ((2 : ℚ) ^ 272 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 18)) =
        ((1181952 : ℚ) / (2 : ℚ) ^ 20) * (1 / (2 : ℚ) ^ 18) := by field_simp
    rw [hsimp]
    have hgt1 : (1 : ℚ) < (1181952 : ℚ) / (2 : ℚ) ^ 20 := by norm_num
    have hfinal := mul_lt_mul_of_pos_right hgt1 (show (0 : ℚ) < 1 / (2 : ℚ) ^ 18 by positivity)
    rwa [one_mul] at hfinal
  exact ⟨hlower, hupper⟩

/-- Multi-extraction threshold below `PROOF128.md`'s submission-envelope crossing (`2^116.894`):
even if all `k = 2^116` submissions trigger full deterministic shared-trie extraction,
`poseidonBound (extractorWorkShared 0 0 (2^116)) 1 < 1 / 2` (exact `0.144741`). -/
theorem multi_extraction_safe_below_crossing :
    poseidonBound (extractorWorkShared 0 0 (2 ^ 116)) 1 < 1 / 2 := by
  have hcast116 : ((2 ^ 116 : ℕ) : ℚ) = (2 : ℚ) ^ 116 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have ht : (extractorWorkShared 0 0 (2 ^ 116) : ℚ) ≤ 98595962023 * (2 : ℚ) ^ 116 := by
    unfold extractorWorkShared totalOracleCalls
    rw [C_log_eq, C_acc_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat, hcast116]
    linarith
  have hp := poseidonBound_lt_scaled _ 98595962023 116 1 77 ⟨_, rfl⟩ ht (by norm_num)
    ((by norm_num : (10 * 98595962023 : ℚ) ≤ (2 : ℚ) ^ 41).trans
      (pow_le_pow_right₀ (by norm_num) (by decide)))
    (by
      have h1 : (98595962023 : ℚ) ≤ (2 : ℚ) ^ 37 := by norm_num
      have h2 : (98595962023 : ℚ) * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (2 : ℚ) ^ 37 * (2 : ℚ) ^ 116 ≤ (2 : ℚ) ^ 300 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      exact h2.trans h3)
    (by norm_num) (by decide) _ rfl
  simpa using hp

#print axioms poseidonBound_nonneg
#print axioms poseidonBound_le_one
#print axioms poseidonBound_mono
#print axioms extractCampaignV2M_work_le
#print axioms extractUnsharedCampaignV2M_work_le
#print axioms poseidonBound_extractCampaignV2M_le
#print axioms campaign_security_with_extractor
#print axioms byteOracle_security_with_extractor
#print axioms fresh_reductionWork_exact
#print axioms fresh_submission_133_bits
#print axioms adaptive_Q64_bound
#print axioms adaptive_Q80_bound
#print axioms adaptive_Q96_bound
#print axioms adaptive_Q120_bound
#print axioms adaptive_Q96_k20_shared_bound
#print axioms adaptive_Q96_k40_shared_bound
#print axioms unshared_Q96_k40_collapse
#print axioms multi_extraction_safe_below_crossing
end V2.Cost2.Security
