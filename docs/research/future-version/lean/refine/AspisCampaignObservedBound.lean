import AspisCampaignObservedTransport

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Observed
open AspisCampaign AspisCampaign.Terminal AspisCampaign.Round7
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts DecodedFirstReadUnionBound
open AspisCharge40 AspisRowStarts40
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.dV_aspisR33 AspisRowStarts40.verifierCharge40 AspisPerStep.RowStarts.capMax
theorem campaign_mass_pointwise (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (H : Bytes → State) :
    campaignFailureMass D k (eval H (run D s [])).2.2 ≤
      indicator (globalBad Q k (eval H (run D s []))) + (k:ℚ)*(1/(2:ℚ)^126) := by
  by_cases bad : globalBad Q k (eval H (run D s []))
  · rw [indicator, if_pos bad]
    exact (campaignFailureMass_le_one D k _).trans (le_add_of_nonneg_right (by positivity))
  · rw [indicator, if_neg bad, zero_add]
    apply le_trans (mean_mono ?_) (residual_union_mass D k (eval H (run D s [])).2.2)
    intro coins
    apply indicator_mono
    rintro ⟨j, item, index, accept, fail⟩
    have mem : item ∈ (eval H (run D s [])).2.2 := List.mem_of_getElem? index
    have contain := accepted_failure_containment D s Q k budget H item mem accept (coins j) fail
    exact ⟨j, item, index, contain.resolve_left (fun coll => bad (Or.inl coll)) |>.resolve_left
      (fun hit => bad (Or.inr hit))⟩

theorem full_weight (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      (eval H (run D s pre)).1 ≤
      ((counts D H s).1 : ℚ) * capMax +
        ((counts D H s).2 : ℚ) * AspisCampaign.Round7.verifierFullCharge := by
  induction s generalizing pre T with
  | done => simp [run, eval, counts, decoderFirstWeight]
  | ask a next ih =>
      simp only [run, eval, counts, decoderFirstWeight]
      have h := ih (H a) (pre ++ [(.attacker,(a,H a))]) (put T a (H a))
      have hc := (campaignCharge_le a T).trans (charge40_le_capMax a T)
      split_ifs <;> push_cast <;> nlinarith [capMax_nonneg]
  | submit input next ih =>
      simp only [run, counts, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil, decoderFirstWeight_append]
      have hv := AspisCampaign.Round7.verifier_full_weight D input H T
      have h := ih (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input))
        (pre ++ label .verifier
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1)
        (applyTrace T (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1)
      push_cast
      nlinarith

theorem global_decoded_mass (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    lazyMean (bind (run D s []) (fun _ => .done ((),true))) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
          (Q : ℚ)*capMax + (k : ℚ)*AspisCampaign.Round7.verifierFullCharge := by
  apply weighted_decoded_first_read_bound _ _ campaignCharge
  · exact decFinal_le_campaignCharge
  · apply weightedReadsBound_of_traces
    intro H
    simp only [eval_bind, eval, List.append_nil]
    have hw := full_weight D s H [] emptyTable
    have hq : ((counts D H s).1 : ℚ) ≤ Q := by exact_mod_cast (budget H).1
    have hk : ((counts D H s).2 : ℚ) ≤ k := by exact_mod_cast (budget H).2
    exact hw.trans (add_le_add
      (mul_le_mul_of_nonneg_right hq capMax_nonneg)
      (mul_le_mul_of_nonneg_right hk AspisCampaign.Round7.fullCharge_nonneg))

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
    have bound := AspisCampaign.Observed.global_decoded_mass D s Q k budget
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

theorem failureProbability_bound (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤ candidateRhs Q k := by
  have hb := failureProbability_terminal D s Q k budget
  unfold candidateRhs Numeric.rhs AspisCampaign.Round7.verifierFullCharge at *
  have hs : 0 ≤ (k:ℚ)*(1/(2:ℚ)^454) := by positivity
  linarith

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

theorem campaign (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q_tot k : Nat) (budget : Budget D s Q_tot k) :
    failureProbability D s k ≤ min 1
      (BinCombinedMerkleCollision.kappa (Q_tot+1111*k) +
        (Q_tot:ℚ)*AspisPerStep.RowStarts.capMax +
        (k:ℚ)*(AspisRowStarts40.verifierCharge40 + 975*(21*circleCeiling) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454)) ∧
    min 1 (BinCombinedMerkleCollision.kappa (Q_tot+1111*k) +
        (Q_tot:ℚ)*AspisPerStep.RowStarts.capMax +
        (k:ℚ)*(AspisRowStarts40.verifierCharge40 + 975*(21*circleCeiling) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454)) ≤ ((Q_tot:ℚ)+(k:ℚ))/(2:ℚ)^100 ∧
    failureProbability D s k ≤ 1 := by
  rw [← rhs_explicit]
  exact failureProbability_100bit D s Q_tot k budget

#print axioms campaign_mass_pointwise
#print axioms full_weight
#print axioms global_decoded_mass
#print axioms failureProbability_terminal
#print axioms failureProbability_bound
#print axioms failureProbability_100bit
#print axioms campaign_work
#print axioms campaign
end AspisCampaign.Observed
end
