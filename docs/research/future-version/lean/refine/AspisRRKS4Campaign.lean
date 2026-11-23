import AspisRRKS4Origin
import AspisRRKS4Numeric

/-! RR-KS round 4: the campaign theorem in the ATTACKER's count.

`Q` bounds the adversary's own reads over the whole campaign (`advReads`, the sum over the `k`
submissions of the reads of the adversary's segments); nothing bounds what the adversary submits
or reads beyond this count.  Round 3's exceptional-event union (`camp_pointwise`) is used
unchanged with the total log length `N = Q + k * 1111` (`camp_length_origin`); the collision
event is bounded once on the one log, `kappa (N + 1111) = kappa (Q + (k+1) * 1111)`; the
classifier-hit event once on the one log, by the weighted first-read bound with the per-origin
weight `camp_weight_origin`: `capMax` per adversary read, and for each pass `verifierCharge40`
plus `capMax` for each of the at most 1111 reads of the pass.  The per-verification terms
`2^-126` (extractor-bank abort) and `2^-454` (query scan) are paid once per submission.

The per-submission term is `perSubAtt = verifierCharge40 + 1111 * capMax + 2^-126 + 2^-454`, about
`31.6 / 2^100`, not `verifierCharge40 + 2^-126 + 2^-454`: the tail reads of a pass are charged
`capMax` each. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS4
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS3
attribute [local instance] Classical.propDecidable

/-- The whole-log length bound from the adversary's own reads. -/
theorem budget_of_adv (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ Q + k * 1111 := by
  intro H
  have h1 := camp_length_origin D A H k [] []
  have h2 := hadv H
  omega

/-- The classifier-hit event of the campaign log, once, at the per-origin weight. -/
theorem camp_hit_mass_origin (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * (verifierCharge40 + 1111 * capMax) := by
  have key : lazyMean (bind (camp D AspisR33.dV_aspisR33 A k [] []) (fun _ => .done ((), true)))
      emptyTable (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * (verifierCharge40 + 1111 * capMax) := by
    apply weighted_decoded_first_read_bound _ _ charge40
    · exact decFinal_le_charge40 AspisOneTx.decodePairS
    · apply weightedReadsBound_of_traces
      intro H
      simp only [eval_bind, eval, List.append_nil]
      have hw := camp_weight_origin D A H k [] [] emptyTable
      have hq : (advReads D AspisR33.dV_aspisR33 A H k [] [] : ℚ) ≤ Q := by
        exact_mod_cast hadv H
      exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right hq capMax_nonneg) le_rfl)
  refine le_trans (le_of_eq ?_) key
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [eval_bind, eval, List.append_nil]

/-- THE CAMPAIGN THEOREM IN THE ATTACKER'S COUNT.  For every decoder, every adaptive adversary,
every `k` and every `Q` bounding the adversary's own reads over the campaign: the win
probability is at most
`kappa (Q + (k+1)*1111) + (Q * capMax + k * (verifierCharge40 + 1111 * capMax)) + k * 2^-126`. -/
theorem campaign_attacker_count (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤
      BinCombinedMerkleCollision.kappa (Q + (k + 1) * 1111) +
        ((Q : ℚ) * capMax + (k : ℚ) * (verifierCharge40 + 1111 * capMax)) +
        (k : ℚ) * (1 / (2:ℚ)^126) := by
  have hb := budget_of_adv D A k Q hadv
  unfold campaignWin
  have h1 : lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => campMass v.2) ≤
      lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => (indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
            (Q + k * 1111 + 1111) v) +
          indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
            (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) +
          (k : ℚ) * (1 / (2:ℚ)^126)) :=
    AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (fun H =>
      (camp_pointwise D A k (Q + k * 1111) hb H).trans
        (add_le_add_left (indicator_or_le _ _) _))
  refine h1.trans ?_
  rw [lazyMean_add, lazyMean_add, lazyMean_const]
  have hc := camp_collision_mass D A k (Q + k * 1111) hb
  have hh := camp_hit_mass_origin D A k Q hadv
  have e : Q + (k + 1) * 1111 = Q + k * 1111 + 1111 := by ring
  rw [e]
  linarith

/-- With the query-scan failure of each of the `k` extractions on the left, and the whole
expression `campRhs4`. -/
theorem campaign_attacker_count_scan (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k +
        (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤ campRhs4 Q k := by
  have h := campaign_attacker_count D A k Q hadv
  have hs : (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤
      (k : ℚ) * (1 / (2:ℚ)^454) :=
    mul_le_mul_of_nonneg_left QueryScanModelFailure.exhaustion_bound (Nat.cast_nonneg _)
  unfold campRhs4 perSubAtt
  nlinarith

theorem campMass_le_one (runs : List RunView) : campMass runs ≤ 1 := by
  unfold campMass
  apply le_trans (mean_mono ?_) (by rw [mean_const])
  intro coins
  unfold indicator
  split <;> norm_num

theorem campaignWin_le_one (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ 1 := by
  unfold campaignWin
  have h : lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => campMass v.2) ≤
      lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable (fun _ => (1 : ℚ)) :=
    AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (fun H => campMass_le_one _)
  rw [lazyMean_const] at h
  exact h

/-- No submission, no win. -/
theorem campaignWin_zero (D : LiteralByteProtocol.Decoder) (A : Adv) :
    campaignWin D AspisR33.dV_aspisR33 A 0 = 0 := by
  unfold campaignWin campMass
  simp [camp, lazyMean, indicator, mean_const]

/-- D4 in the attacker's count, `t = Q + k` (the adversary's own hash invocations plus one per
submission), in the regime `32 k + 1 <= Q`: the win probability is at most `t / 2^100`.  For
`k = 0` see `campaignWin_zero`.  Outside this regime the derived bound is above `t / 2^100`
(`bound_exceeds_work`, for `Q < 30 k`) and no `t / 2^100` statement follows from it. -/
theorem campaign_D4_attacker (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hreg : 32 * k + 1 ≤ Q)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  by_cases hbig : 2^100 ≤ Q + k
  · exact (campaignWin_le_one D A k).trans (work_ge_one Q k hbig)
  · have hQ : Q ≤ 2^100 := by omega
    have hk : k ≤ 2^100 := by omega
    have h := campaign_attacker_count_scan D A k Q hadv
    have hs : (0 : ℚ) ≤ (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) :=
      mul_nonneg (Nat.cast_nonneg _) queryScan_nonneg
    exact (by linarith : campaignWin D AspisR33.dV_aspisR33 A k ≤ campRhs4 Q k).trans
      (campRhs4_le_work Q k hQ hk hreg)

#print axioms budget_of_adv
#print axioms camp_hit_mass_origin
#print axioms campaign_attacker_count
#print axioms campaign_attacker_count_scan
#print axioms campMass_le_one
#print axioms campaignWin_le_one
#print axioms campaignWin_zero
#print axioms campaign_D4_attacker
end AspisRR.RoundKS4
end
