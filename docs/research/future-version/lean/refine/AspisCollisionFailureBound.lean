import AspisR33FailureBoundModel

/-! Route A: union with the collision event already paid in Form (P).
Failure is the existing private-coin extraction event. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 600000
noncomputable section
namespace AspisRefine.Collision
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open RawCutWordsFromRunExecutableBin LiteralFreshBankAbortComposition
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.exp AspisR33.transcriptR33

/-- Union is taken inside the private-coin average; collision is paid once,
even when the same run also has an extraction failure. -/
def failureOrCollisionMass (Q : Nat) (run : RawCutProverCompiler.RunView) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
    ((run.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract run coins = none) ∨
      RecordedBinaryExperimentBin.binaryCollision Q run))

/-- The clean-model extractor argument also bounds failure union collision.
No additional acceptance or decoding hypothesis is introduced. -/
theorem union_at (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    failureOrCollisionMass (Q+1111) (eval H (AspisR33.exp D P)) ≤
      indicator (AspisR33.FailureBound.bad40 D P Q (eval H (AspisR33.exp D P))) +
        1/(2:ℚ)^126 := by
  let run := eval H (AspisR33.exp D P)
  change failureOrCollisionMass (Q+1111) run ≤
    indicator (AspisR33.FailureBound.bad40 D P Q run) + 1/(2:ℚ)^126
  by_cases hb : AspisR33.FailureBound.bad40 D P Q run
  · have hle : failureOrCollisionMass (Q+1111) run ≤ 1 := by
      unfold failureOrCollisionMass
      apply le_trans (mean_mono ?_) (by rw [mean_const])
      intro coins
      unfold indicator
      split <;> norm_num
    simpa only [indicator, if_pos hb] using
      hle.trans (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(2:ℚ)^126))
  · have hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) run :=
      fun h => hb (Or.inl h)
    have he : failureOrCollisionMass (Q+1111) run = failureMass run := by
      simp only [failureOrCollisionMass, failureMass, hc, or_false]
    rw [he, indicator, if_neg hb, zero_add]
    by_cases ha : run.2.2 = true
    · obtain ⟨checks,hno⟩ := AspisR33.FailureBound.clean40 D P Q
        (AspisR33.CleanJoin.accepted_checks40 D P Q hq)
        (AspisR33.CleanJoin.word_alignment40 D P Q hq)
        (AspisR33.CleanJoin.hit_in_prefix40 D P Q hq
          (AspisR33.FailureBoundModel.final_decoding40 D P Q hq)) H ha hb
      apply le_trans (b := bankAbortMass
        (AspisWide.GSConcreteReceivedWordInputs.fromWords (initialWordsFromRun run)
          (fun _ => finalWordFromRun run)))
      · unfold failureMass
        apply mean_mono
        intro coins
        apply indicator_mono
        rintro ⟨_,hf⟩
        by_contra hn
        obtain ⟨w,hw,_⟩ := RawRecordedPublicSpendExtractorBin.extract_of_checks_noHit_bank
          D H run checks hno coins hn
        rw [hf] at hw
        cases hw
      · exact bankAbortMass_le _
    · have hz : failureMass run = 0 := by
        simp [failureMass, ha, indicator, mean_const]
      rw [hz]
      positivity

/-- Same Form (P) right side, with failure replaced by its union with Coll. -/
theorem failure_union_collision_bound40P_model (D : LiteralByteProtocol.Decoder)
    (P : Prover) (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable (failureOrCollisionMass (Q+1111)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ)*capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by
  have hbad : lazyMean (AspisR33.exp D P) emptyTable
      (fun run => indicator (AspisR33.FailureBound.bad40 D P Q run)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) + ((Q:ℚ)*capMax + verifierCharge40) := by
    calc
      _ ≤ lazyMean (AspisR33.exp D P) emptyTable (fun run =>
          indicator (RecordedBinaryExperimentBin.binaryCollision (Q+1111) run) +
          indicator (AspisR33.HitMass.prefixHit
            (classifier40 AspisOneTx.decodePairS) D P run)) :=
        AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (fun _ => indicator_or_le _ _)
      _ = _ := lazyMean_add _ _ _ _
      _ ≤ _ := add_le_add
        (BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv
          (Q+1111) (AspisR33.exp D P) (AspisR33.projected_first_reads D P Q hq))
        (by simpa only [AspisR33.exp] using
          (AspisR33.ChargedHitMass40.restricted_union_bound_weighted40
            AspisOneTx.decodePairS D AspisR33.dV_aspisR33 P Q hq))
  have hm : lazyMean (AspisR33.exp D P) emptyTable (failureOrCollisionMass (Q+1111)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ)*capMax + verifierCharge40) + 1/(2:ℚ)^126 := by
    calc
      _ ≤ lazyMean (AspisR33.exp D P) emptyTable (fun run =>
          indicator (AspisR33.FailureBound.bad40 D P Q run) + 1/(2:ℚ)^126) :=
        AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (union_at D P Q hq)
      _ = lazyMean (AspisR33.exp D P) emptyTable (fun run =>
          indicator (AspisR33.FailureBound.bad40 D P Q run)) + 1/(2:ℚ)^126 := by
        rw [lazyMean_add, lazyMean_const]
      _ ≤ _ := add_le_add hbad le_rfl
  exact add_le_add hm QueryScanModelFailure.exhaustion_bound

theorem failure_union_collision_le_per_query_model (D : LiteralByteProtocol.Decoder)
    (P : Prover) (Q : Nat) (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable (failureOrCollisionMass (Q+1111)) +
        QueryScanModelFailure.failureProbability (2^18) ≤ ((Q:ℚ)+1)/2^100 :=
  (failure_union_collision_bound40P_model D P Q hq).trans (AspisNumeric.rhs_per_query Q hQ)

#print axioms union_at
#print axioms failure_union_collision_bound40P_model
#print axioms failure_union_collision_le_per_query_model
end AspisRefine.Collision
end
