import AspisCampaignBound
import AspisCampaignTerminalWeighted
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Round7
open AspisCampaign AspisCampaign.Terminal
open FS FS2 R0C.V3 AspisV8PairedCommitment AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable
/-- ONE global collision and decoded-hit bound. All verifier calls, including
rejected terminal calls, are retained in this conservative decoded budget. -/
theorem failureProbability_terminal (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤
      BinCombinedMerkleCollision.kappa (Q+1111*k) +
        (Q:ℚ)*AspisPerStep.RowStarts.capMax +
        (k:ℚ)*(AspisCampaign.Round7.verifierFullCharge + 1/(2:ℚ)^126) := by
  have decoded : lazyMean (run D s []) emptyTable (fun v => indicator
      (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q:ℚ)*AspisPerStep.RowStarts.capMax + (k:ℚ)*AspisCampaign.Round7.verifierFullCharge := by
    have bound := AspisCampaign.Round7.global_decoded_mass D s Q k budget
    have same := OracleProgramLawExt.lazyMean_eq_of_eval
      (run D s []) (bind (run D s []) (fun _ => .done ((),true)))
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))
      (fun H => by simp only [eval_bind, eval, List.append_nil])
    exact same.le.trans bound
  calc
    _ ≤ lazyMean (run D s []) emptyTable (fun v => indicator (globalBad Q k v) +
          (k:ℚ)*(1/(2:ℚ)^126)) :=
      AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (campaign_mass_pointwise D s Q k budget)
    _ = lazyMean (run D s []) emptyTable (fun v => indicator (globalBad Q k v)) +
          (k:ℚ)*(1/(2:ℚ)^126) := by rw [lazyMean_add, lazyMean_const]
    _ ≤ lazyMean (run D s []) emptyTable (fun v =>
          indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k) v) +
          indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
            (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1)) +
          (k:ℚ)*(1/(2:ℚ)^126) := by
      exact add_le_add (AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun _ => indicator_or_le _ _)) le_rfl
    _ ≤ _ := by
      rw [lazyMean_add]
      have coll := collision_mass D s Q k budget
      linarith


/-- The row-completion transport makes the round-6 candidate a probability bound. -/
theorem failureProbability_bound (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤ candidateRhs Q k := by
  have hb := failureProbability_terminal D s Q k budget
  unfold candidateRhs Numeric.rhs verifierFullCharge at *
  have hs : 0 ≤ (k:ℚ)*(1/(2:ℚ)^454) := by positivity
  linarith

/-- No small-work premise: above 2^100 work units use the explicit probability bound. -/
theorem failureProbability_100bit (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤ min 1 (candidateRhs Q k) ∧
    min 1 (candidateRhs Q k) ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 ∧
    failureProbability D s k ≤ 1 :=
  ⟨le_min (failureProbability_le_one D s k) (failureProbability_bound D s Q k budget),
    candidate_capped_le_work Q k, failureProbability_le_one D s k⟩

theorem campaign_work (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 :=
  (failureProbability_100bit D s Q k budget).1.trans (failureProbability_100bit D s Q k budget).2.1

set_option pp.all false in
#check @failureProbability_100bit
#check @campaign_work
#print axioms failureProbability_terminal
#print axioms failureProbability_bound
#print axioms failureProbability_100bit
#print axioms campaign_work
end AspisCampaign.Round7
end
