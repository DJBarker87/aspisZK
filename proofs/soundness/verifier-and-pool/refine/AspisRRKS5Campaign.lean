import AspisRRKS5Weight
import AspisRRKS5Numeric
import AspisRRKS4Campaign

/-! RR-KS round 5: the campaign theorem in the attacker's count with the leaf reads of each pass
rejected by the decoder.

`Q` bounds the adversary's own reads over the whole campaign (`advReads`); nothing bounds what the
adversary submits or reads beyond this count.  Round 4's argument is used unchanged except for the
per-origin weight: `camp_weight_origin2` charges each pass `verifierCharge40 + 909 * capMax`
(the 66 leaf reads of a pass are rejected at every table, `decFinal_leaf`; at most 909 node reads
remain, each at `capMax`) in place of `verifierCharge40 + 1111 * capMax`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS5
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4
attribute [local instance] Classical.propDecidable

/-- The classifier-hit event of the campaign log, once, at the round 5 per-origin weight. -/
theorem camp_hit_mass_origin2 (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * (verifierCharge40 + 909 * capMax) := by
  have key : lazyMean (bind (camp D AspisR33.dV_aspisR33 A k [] []) (fun _ => .done ((), true)))
      emptyTable (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * (verifierCharge40 + 909 * capMax) := by
    apply weighted_decoded_first_read_bound _ _ charge40
    · exact decFinal_le_charge40 AspisOneTx.decodePairS
    · apply weightedReadsBound_of_traces
      intro H
      simp only [eval_bind, eval, List.append_nil]
      have hw := camp_weight_origin2 D A H k [] [] emptyTable
      have hq : (advReads D AspisR33.dV_aspisR33 A H k [] [] : ℚ) ≤ Q := by
        exact_mod_cast hadv H
      exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right hq capMax_nonneg) le_rfl)
  refine le_trans (le_of_eq ?_) key
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [eval_bind, eval, List.append_nil]

/-- THE CAMPAIGN THEOREM IN THE ATTACKER'S COUNT, round 5.  For every decoder, every adaptive
adversary, every `k` and every `Q` bounding the adversary's own reads over the campaign: the win
probability is at most
`kappa (Q + (k+1)*1111) + (Q * capMax + k * (verifierCharge40 + 909 * capMax)) + k * 2^-126`. -/
theorem campaign_attacker_count2 (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤
      BinCombinedMerkleCollision.kappa (Q + (k + 1) * 1111) +
        ((Q : ℚ) * capMax + (k : ℚ) * (verifierCharge40 + 909 * capMax)) +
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
  have hh := camp_hit_mass_origin2 D A k Q hadv
  have e : Q + (k + 1) * 1111 = Q + k * 1111 + 1111 := by ring
  rw [e]
  linarith

/-- With the query-scan failure of each of the `k` extractions on the left, and the whole
expression `campRhs5`. -/
theorem campaign_attacker_count2_scan (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k +
        (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤ campRhs5 Q k := by
  have h := campaign_attacker_count2 D A k Q hadv
  have hs : (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤
      (k : ℚ) * (1 / (2:ℚ)^454) :=
    mul_le_mul_of_nonneg_left QueryScanModelFailure.exhaustion_bound (Nat.cast_nonneg _)
  unfold campRhs5 perSub5
  nlinarith

/-- D4 in the attacker's count, `t = Q + k` (the adversary's own hash invocations plus one per
submission), in the regime `26 k + 1 <= Q`: the win probability is at most `t / 2^100`.  For
`k = 0` see `campaignWin_zero`.  Outside this regime the derived bound is above `t / 2^100` for
`Q < 24 k` (`bound5_exceeds_work`) and undecided between `24 k` and `26 k`. -/
theorem campaign_D4_attacker2 (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hreg : 26 * k + 1 ≤ Q)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  by_cases hbig : 2^100 ≤ Q + k
  · exact (campaignWin_le_one D A k).trans (work_ge_one Q k hbig)
  · have hQ : Q ≤ 2^100 := by omega
    have hk : k ≤ 2^100 := by omega
    have h := campaign_attacker_count2_scan D A k Q hadv
    have hs : (0 : ℚ) ≤ (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) :=
      mul_nonneg (Nat.cast_nonneg _) queryScan_nonneg
    exact (by linarith : campaignWin D AspisR33.dV_aspisR33 A k ≤ campRhs5 Q k).trans
      (campRhs5_le_work Q k hQ hk hreg)

#print axioms camp_hit_mass_origin2
#print axioms campaign_attacker_count2
#print axioms campaign_attacker_count2_scan
#print axioms campaign_D4_attacker2
end AspisRR.RoundKS5
end
