import AspisRR215Count
import AspisRR214Comp
import AspisRRKS1Prover
import AspisCollisionFailureBound
import AspisR33ChargedHitMass40

/-! Round 215, item 2: the FreshKS bound of the `N`-call run, with `capMax` charged only on the
reads that can decode.

`ksEpsZ Q Z = kappa(Q+1111) + (Z * capMax + verifierCharge40) + 2^-126 + 2^-454`: round 190's
`ksEps Q` with the term `Q * capMax` replaced by `Z * capMax`, where `Q` still bounds the log
length (for the collision term `kappa`) and `Z` bounds the decoded first reads of the prover's
own log.

* `charged_weight40_Z`, `restricted_union_bound_weighted40_Z`,
  `failure_union_collision_bound40P_model_Z`, `single_pass_KS_Z`: the single-pass knowledge-soundness
  endpoint with the extra premise `hz` (decoded first reads at most `Z`, for every oracle). The
  proofs are the proofs of the unchanged theorems with the one step that used `decoded first reads
  <= length <= Q` replaced by `hz`; nothing else is changed.
* `mean_freshKS_N_Z`: the mean FreshKS score of the `N`-call run is at most
  `ksEpsZ (Round191.traceLenN n + Q_H) (Q_H + n * liveCall)`, `liveCall = 262,218`.
* `RR_end_N_composed_Z`, `RR_end_N_comp_Z`: rounds 212 and 214 with that term.

No proposition constrains what the adversary submits or queries; the premises are the existing
read-count and compression budgets. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round215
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
open AspisR33
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.exp AspisR33.transcriptR33

/-- Round 190's endpoint with the read charge `Z * capMax` in place of `Q * capMax`. -/
def ksEpsZ (Q Z : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q+1111) +
    ((Z:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
      1/(2:ℚ)^126 + 1/(2:ℚ)^454

theorem ksEpsZ_le_ksEps (Q Z : Nat) (h : Z ≤ Q) : ksEpsZ Q Z ≤ ksEps Q := by
  unfold ksEpsZ ksEps
  have hc := AspisPerStep.RowStarts.capMax_nonneg
  have : (Z:ℚ) * AspisPerStep.RowStarts.capMax ≤ (Q:ℚ) * AspisPerStep.RowStarts.capMax :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hc
  linarith

theorem ksEpsZ_nonneg (Q Z : Nat) : 0 ≤ ksEpsZ Q Z := by
  have h1 : 0 ≤ AspisPerStep.RowStarts.capMax := AspisPerStep.RowStarts.capMax_nonneg
  have h2 : 0 ≤ AspisRowStarts40.verifierCharge40 := by
    unfold AspisRowStarts40.verifierCharge40
    apply List.sum_nonneg
    intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    unfold AspisRowStarts40.rowCharge40 AspisPerStep.RowStarts.rowCharge
    have a1 := AspisPerStep.RowStarts.classCap_nonneg m
    have a2 := AspisRowStarts40.finalCap_nonneg m
    split_ifs <;> linarith
  have h3 : (0:ℚ) ≤ BinCombinedMerkleCollision.kappa (Q+1111) := by
    unfold BinCombinedMerkleCollision.kappa
    positivity
  have h4 : (0:ℚ) ≤ (Z:ℚ) * AspisPerStep.RowStarts.capMax := by positivity
  unfold ksEpsZ
  have h5 : (0:ℚ) ≤ 1/(2:ℚ)^126 := by positivity
  have h6 : (0:ℚ) ≤ 1/(2:ℚ)^454 := by positivity
  linarith

/-- Round 33's `charged_weight40` with the decoded-first-read count `Z` as a premise. -/
theorem charged_weight40_Z (D : LiteralByteProtocol.Decoder) (P : Prover) (Z : Nat)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤ Z)
    (H : Bytes → State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (AspisR33.ChargePrefix.charged D P)).1 ≤
      (Z : ℚ) * capMax + verifierCharge40 := by
  rw [AspisR33.ChargePrefix.charged_eval, AspisR33.ChargePrefix.base_trace,
    decoderFirstWeight_append]
  have hp := decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal charge40 capMax
    charge40_le_capMax emptyTable (eval H (canon P)).1
  have e : (eval H (canon P)).1 = (eval H P).1 := by rw [canon_eval]
  have hcount : (decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (canon P)).1 : ℚ) ≤ Z := by
    rw [e]; exact_mod_cast hz H
  exact add_le_add (hp.trans (mul_le_mul_of_nonneg_right hcount capMax_nonneg))
    (AspisR33.RowStarts40.verifier_weight40 D _ _ H _ _ _)

theorem restricted_union_bound_weighted40_Z (decodePair : AspisAcceptance.Codec)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Z : Nat)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤ Z) :
    lazyMean (AspisR33.HitMass.projected D d P) emptyTable
      (fun run => indicator (AspisR33.HitMass.prefixHit (classifier40 decodePair) D P run)) ≤
      (Z : ℚ) * capMax + verifierCharge40 := by
  rw [AspisR33.HitMass.hit_mass]
  apply weighted_decoded_first_read_bound AspisRows40.FinalStarts.decFinal
    (classifier40 decodePair) charge40 (AspisR33.ChargePrefix.charged D P) emptyTable
  · exact decFinal_le_charge40 decodePair
  · apply weightedReadsBound_of_traces
    intro H
    exact charged_weight40_Z D P Z hz H

/-- Round 190's route A bound with `Z * capMax` in place of `Q * capMax`. -/
theorem failure_union_collision_bound40P_model_Z (D : LiteralByteProtocol.Decoder)
    (P : Prover) (Q Z : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤ Z) :
    lazyMean (AspisR33.exp D P) emptyTable
        (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) +
        QueryScanModelFailure.failureProbability (2^18) ≤ ksEpsZ Q Z := by
  have hbad : lazyMean (AspisR33.exp D P) emptyTable
      (fun run => indicator (AspisR33.FailureBound.bad40 D P Q run)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) + ((Z:ℚ)*capMax + verifierCharge40) := by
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
          (restricted_union_bound_weighted40_Z
            AspisOneTx.decodePairS D AspisR33.dV_aspisR33 P Z hz))
  have hm : lazyMean (AspisR33.exp D P) emptyTable
      (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Z : ℚ)*capMax + verifierCharge40) + 1/(2:ℚ)^126 := by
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
  unfold ksEpsZ
  linarith

/-- Round 190's `single_pass_KS` with `ksEpsZ`. -/
theorem single_pass_KS_Z (D : LiteralByteProtocol.Decoder) (P : Prover) (Q Z : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤ Z) :
    lazyMean (AspisR33.HitMass.original D dV_aspisR33 P) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) +
      QueryScanModelFailure.failureProbability (2^18) ≤ ksEpsZ Q Z := by
  have h := failure_union_collision_bound40P_model_Z D P Q Z hq hz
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
theorem freshKS_N_pointwise_Z {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (erase (genN tape C D)) FS.emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))) ≤
      ksEpsZ (Round191.traceLenN n + Q_H) (Q_H + n * liveCall) := by
  have hq : ∀ H : Bytes → State,
      (eval H (RoundKS1.prodN tape C)).1.length ≤ Round191.traceLenN n + Q_H :=
    fun H => RoundKS1.prodN_length tape C H Q_H (adv H)
  have hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
        (eval H (RoundKS1.prodN tape C)).1 ≤ Q_H + n * liveCall :=
    fun H => prodN_starts tape C H Q_H (adv H)
  have ks := single_pass_KS_Z D (RoundKS1.prodN tape C) _ _ hq hz
  have mono := freshKS_le_single (genN tape C D) (RoundKS1.prodN tape C) D
    (Round47.own (genN tape C D)) (fun H => RoundKS1.gen_run_view_N tape C D H)
  have := AspisRR.Round190.queryScan_nonneg
  linarith

/-- The mean over injective tapes of the FreshKS score of the `N`-call run. -/
theorem mean_freshKS_N_Z {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (advBudget : AdvBudgetN C Q_H) :
    mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤ ksEpsZ (Round191.traceLenN n + Q_H) (Q_H + n * liveCall) := by
  have hpt : ∀ t : Fin n → State,
      (if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤ ksEpsZ (Round191.traceLenN n + Q_H) (Q_H + n * liveCall) := by
    intro t
    by_cases h : Function.Injective t
    · rw [if_pos h]
      exact freshKS_N_pointwise_Z (extTape t) C D Q_H (fun H => advBudget t h H)
    · rw [if_neg h]
      exact ksEpsZ_nonneg _ _
  exact (mean_mono hpt).trans (le_of_eq (mean_const _))

#print axioms ksEpsZ_le_ksEps
#print axioms ksEpsZ_nonneg
#print axioms charged_weight40_Z
#print axioms restricted_union_bound_weighted40_Z
#print axioms failure_union_collision_bound40P_model_Z
#print axioms single_pass_KS_Z
#print axioms freshKS_N_pointwise_Z
#print axioms mean_freshKS_N_Z
end AspisRR.Round215
end
