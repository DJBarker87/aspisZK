import AspisRR217Count
import AspisRR216Ks

/-! Round 217, item 2 (route (a)), the endpoint: the FreshKS bound of the `N`-call run with the
honest chain reads charged by the per-row caps.

`ksEpsF Q Z M K = ksEpsE Q Z M + K`: round 216's endpoint with the additive per-call term `K`
(here `K = n * perCall`) and `Z` counting only the adversary's reads.

* `charged_weight40_F`: pathwise, the weighted decoded-start count of the charged run is at most
  `A + verifierCharge40 + B * [Ev of the charged trace]` when the weighted decoded-start count of
  the prover's own trace is at most `A + [Ev of that trace] * B` on every oracle.
* `restricted_union_bound_weighted40_F`, `failure_union_collision_bound40P_model_F`,
  `single_pass_KS_F`: the chain of round 216's `_E` forms, from the weight hypothesis.
* `mean_freshKS_N_F`: the mean FreshKS score of the `N`-call run is at most
  `ksEpsE (traceLenN n + Q_H) Q_H (n * 262143) + n * perCall`.

No proposition constrains what the adversary submits or queries; the premises are the existing
read-count budgets. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round217
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisCharge40 AspisRowStarts40
open DecodedFirstReadUnionBound
open AspisRR.Round190 AspisRR.Round196 AspisRR.Round203
open AspisRR.Round216
open AspisR33
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.exp AspisR33.transcriptR33

/-- Round 216's endpoint with the additive per-call term. -/
def ksEpsF (Q Z M : Nat) (K : ℚ) : ℚ := ksEpsE Q Z M + K

theorem perCall_nonneg : 0 ≤ perCall := by
  unfold perCall
  apply List.sum_nonneg
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact chainCap_nonneg n

theorem ksEpsF_nonneg (Q Z M : Nat) (K : ℚ) (hK : 0 ≤ K) : 0 ≤ ksEpsF Q Z M K := by
  unfold ksEpsF
  have := ksEpsE_nonneg Q Z M
  linarith

/-- Pathwise weight of the charged run, with a weight hypothesis on the prover's own trace. -/
theorem charged_weight40_F (D : LiteralByteProtocol.Decoder) (P : Prover) (A B : ℚ)
    (hB : 0 ≤ B)
    (hz : ∀ H : Bytes → State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable (eval H P).1 ≤
        A + (if Ev (eval H P).1 then B else 0))
    (H : Bytes → State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (AspisR33.ChargePrefix.charged D P)).1 ≤
      (A + verifierCharge40) +
        B * indicator (Ev (eval H (AspisR33.ChargePrefix.charged D P)).1) := by
  obtain ⟨Vt, hb, hVw⟩ : ∃ Vt : List (Bytes × State),
      (eval H (AspisR33.ChargePrefix.base D P)).1 = (eval H (canon P)).1 ++ Vt ∧
      ∀ T, decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T Vt ≤ verifierCharge40 :=
    ⟨_, AspisR33.ChargePrefix.base_trace D P H,
      fun T => AspisR33.RowStarts40.verifier_weight40 D _ _ H _ _ T⟩
  have htr : (eval H (AspisR33.ChargePrefix.charged D P)).1 = (eval H (canon P)).1 ++ Vt := by
    rw [AspisR33.ChargePrefix.charged_eval]
    exact hb
  have e : (eval H (canon P)).1 = (eval H P).1 := by rw [canon_eval]
  have hEvm : Ev (eval H P).1 → Ev ((eval H (canon P)).1 ++ Vt) := by
    intro h
    refine Ev_mono (fun q hq => ?_) h
    rw [e]
    exact List.mem_append_left _ hq
  rw [htr, decoderFirstWeight_append]
  have hv := hVw (applyTrace emptyTable (eval H (canon P)).1)
  have hw : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (canon P)).1 ≤ A + B * indicator (Ev ((eval H (canon P)).1 ++ Vt)) := by
    have hwe : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
        (eval H (canon P)).1 =
        decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable (eval H P).1 := by
      rw [e]
    rw [hwe]
    have h1 := hz H
    by_cases hEv : Ev (eval H P).1
    · rw [if_pos hEv] at h1
      have h2 : indicator (Ev ((eval H (canon P)).1 ++ Vt)) = 1 := by
        unfold indicator; simp [hEvm hEv]
      rw [h2]
      linarith
    · rw [if_neg hEv] at h1
      have h2 : (0 : ℚ) ≤ indicator (Ev ((eval H (canon P)).1 ++ Vt)) := by
        unfold indicator; split <;> norm_num
      have h4 : (0 : ℚ) ≤ B * indicator (Ev ((eval H (canon P)).1 ++ Vt)) :=
        mul_nonneg hB h2
      linarith
  linarith

theorem restricted_union_bound_weighted40_F (decodePair : AspisAcceptance.Codec)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (Q Z M : Nat) (K : ℚ)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable (eval H P).1 ≤
        ((Z : ℚ) * capMax + K) + (if Ev (eval H P).1 then (M : ℚ) * capMax else 0)) :
    lazyMean (AspisR33.HitMass.projected D AspisR33.dV_aspisR33 P) emptyTable
      (fun run => indicator (AspisR33.HitMass.prefixHit (classifier40 decodePair) D P run)) ≤
      (((Z : ℚ) * capMax + K) + verifierCharge40) + (M : ℚ) * capMax * shiftEps (Q + 1111) := by
  rw [AspisR33.HitMass.hit_mass]
  have h1 := weighted_decoded_first_read_mean AspisRows40.FinalStarts.decFinal
    (classifier40 decodePair) charge40 (AspisR33.ChargePrefix.charged D P) emptyTable
    (decFinal_le_charge40 decodePair)
  refine h1.trans ?_
  have hMc : (0 : ℚ) ≤ (M : ℚ) * capMax := mul_nonneg (Nat.cast_nonneg M) capMax_nonneg
  have h2 : lazyMean (AspisR33.ChargePrefix.charged D P) emptyTable
      (fun v => decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable v.1) ≤
      lazyMean (AspisR33.ChargePrefix.charged D P) emptyTable
        (fun v => (((Z : ℚ) * capMax + K) + verifierCharge40) +
          ((M : ℚ) * capMax) * indicator (Ev v.1)) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    exact charged_weight40_F D P _ _ hMc hz H
  refine h2.trans ?_
  rw [lazyMean_add, lazyMean_const, lazyMean_const_mul]
  have h3 := Ev_mass_charged D P Q hq
  have h5 := mul_le_mul_of_nonneg_left h3 hMc
  linarith

theorem failure_union_collision_bound40P_model_F (D : LiteralByteProtocol.Decoder)
    (P : Prover) (Q Z M : Nat) (K : ℚ) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable (eval H P).1 ≤
        ((Z : ℚ) * capMax + K) + (if Ev (eval H P).1 then (M : ℚ) * capMax else 0)) :
    lazyMean (AspisR33.exp D P) emptyTable
        (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) +
        QueryScanModelFailure.failureProbability (2^18) ≤ ksEpsE Q Z M + K := by
  have hbad : lazyMean (AspisR33.exp D P) emptyTable
      (fun run => indicator (AspisR33.FailureBound.bad40 D P Q run)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((((Z:ℚ)*capMax + K) + verifierCharge40) + (M : ℚ) * capMax * shiftEps (Q + 1111)) := by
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
          (restricted_union_bound_weighted40_F
            AspisOneTx.decodePairS D P Q Z M K hq hz))
  have hm : lazyMean (AspisR33.exp D P) emptyTable
      (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((((Z : ℚ)*capMax + K) + verifierCharge40) + (M : ℚ) * capMax * shiftEps (Q + 1111)) +
          1/(2:ℚ)^126 := by
    calc
      _ ≤ lazyMean (AspisR33.exp D P) emptyTable (fun run =>
          indicator (AspisR33.FailureBound.bad40 D P Q run) + 1/(2:ℚ)^126) :=
        AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
          (AspisRefine.Collision.union_at D P Q hq)
      _ = lazyMean (AspisR33.exp D P) emptyTable (fun run =>
          indicator (AspisR33.FailureBound.bad40 D P Q run)) + 1/(2:ℚ)^126 := by
        rw [lazyMean_add, lazyMean_const]
      _ ≤ _ := add_le_add hbad le_rfl
  have := add_le_add hm QueryScanModelFailure.exhaustion_bound
  unfold ksEpsE AspisRR.Round215.ksEpsZ
  linarith

theorem single_pass_KS_F (D : LiteralByteProtocol.Decoder) (P : Prover) (Q Z M : Nat) (K : ℚ)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable (eval H P).1 ≤
        ((Z : ℚ) * capMax + K) + (if Ev (eval H P).1 then (M : ℚ) * capMax else 0)) :
    lazyMean (AspisR33.HitMass.original D dV_aspisR33 P) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) +
      QueryScanModelFailure.failureProbability (2^18) ≤ ksEpsE Q Z M + K := by
  have h := failure_union_collision_bound40P_model_F D P Q Z M K hq hz
  have hmono : lazyMean (AspisR33.HitMass.original D dV_aspisR33 P) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) ≤
      lazyMean (AspisR33.exp D P) FS.emptyTable
        (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) :=
    OracleProgramLawExt.lazyMean_le_of_eval
      (AspisR33.HitMass.original D dV_aspisR33 P) (AspisR33.exp D P)
      (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run))
      (AspisRefine.Collision.failureOrCollisionMass (Q+1111))
      (fun H => single_failure_le D P Q hq H)
  have h2 := add_le_add hmono (le_refl (QueryScanModelFailure.failureProbability (2^18)))
  exact h2.trans h

/-- FreshKS on the erased `N`-call run, at one tape and every oracle's read budget. -/
theorem freshKS_N_pointwise_F {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (erase (genN tape C D)) FS.emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))) ≤
      ksEpsE (Round191.traceLenN n + Q_H) Q_H (n * 262143) + (n : ℚ) * perCall := by
  have hq : ∀ H : Bytes → State,
      (eval H (RoundKS1.prodN tape C)).1.length ≤ Round191.traceLenN n + Q_H :=
    fun H => RoundKS1.prodN_length tape C H Q_H (adv H)
  have hz : ∀ H : Bytes → State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
        (eval H (RoundKS1.prodN tape C)).1 ≤
        ((Q_H : ℚ) * capMax + (n : ℚ) * perCall) +
          (if Ev (eval H (RoundKS1.prodN tape C)).1 then ((n * 262143 : Nat) : ℚ) * capMax
            else 0) := by
    intro H
    have := prodN_weight_E tape C H Q_H (adv H)
    split_ifs at this ⊢
    · push_cast
      linarith
    · linarith
  have ks := single_pass_KS_F D (RoundKS1.prodN tape C) _ _ _ _ hq hz
  have mono := freshKS_le_single (genN tape C D) (RoundKS1.prodN tape C) D
    (Round47.own (genN tape C D)) (fun H => RoundKS1.gen_run_view_N tape C D H)
  have := AspisRR.Round190.queryScan_nonneg
  linarith

/-- The mean over injective tapes of the FreshKS score of the `N`-call run. -/
theorem mean_freshKS_N_F {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (advBudget : AdvBudgetN C Q_H) :
    mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤
      ksEpsE (Round191.traceLenN n + Q_H) Q_H (n * 262143) + (n : ℚ) * perCall := by
  have hnn : 0 ≤ ksEpsE (Round191.traceLenN n + Q_H) Q_H (n * 262143) + (n : ℚ) * perCall := by
    have h1 := ksEpsE_nonneg (Round191.traceLenN n + Q_H) Q_H (n * 262143)
    have h2 := perCall_nonneg
    have h3 : (0 : ℚ) ≤ (n : ℚ) * perCall := mul_nonneg (Nat.cast_nonneg n) h2
    linarith
  have hpt : ∀ t : Fin n → State,
      (if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤
      ksEpsE (Round191.traceLenN n + Q_H) Q_H (n * 262143) + (n : ℚ) * perCall := by
    intro t
    by_cases h : Function.Injective t
    · rw [if_pos h]
      exact freshKS_N_pointwise_F (extTape t) C D Q_H (fun H => advBudget t h H)
    · rw [if_neg h]
      exact hnn
  exact (mean_mono hpt).trans (le_of_eq (mean_const _))

#print axioms perCall_nonneg
#print axioms charged_weight40_F
#print axioms restricted_union_bound_weighted40_F
#print axioms failure_union_collision_bound40P_model_F
#print axioms single_pass_KS_F
#print axioms freshKS_N_pointwise_F
#print axioms mean_freshKS_N_F
end AspisRR.Round217
end
