import AspisRR216Count
import AspisRR216Mean
import AspisRR215Ks

/-! Round 216, item 2 (the endpoint): the FreshKS bound of the `N`-call run with the honest
tree-node reads charged only on the shift-coincidence event.

`ksEpsE Q Z M = ksEpsZ Q Z + M * capMax * shiftEps (Q + 1111)`, with
`shiftEps Q' = Q' * (257 * Q' / 256^32)` the mass bound of the shift-coincidence event on a run of
at most `Q'` first reads (`Ev_mass`).  Round 215's `ksEpsZ Q Z` is the case `M = 0`.

* `charged_weight40_E`: pathwise, the weighted decoded-start count of the charged run is at most
  `Z * capMax + verifierCharge40 + M * capMax * [Ev of the charged trace]`, provided the decoded
  first reads of the prover's own trace are at most `Z + [Ev of that trace] * M` on every oracle.
* `restricted_union_bound_weighted40_E`: with the expectation form of the weighted bound
  (`weighted_decoded_first_read_mean`), the hit mass is at most that with `[Ev]` replaced by the
  mass of `Ev` on the charged run.
* `single_pass_KS_E`: round 190's `single_pass_KS` with `ksEpsE Q Z M`.
* `mean_freshKS_N_E`: the mean FreshKS score of the `N`-call run is at most
  `ksEpsE (traceLenN n + Q_H) (Q_H + 34 n) (262143 n)`.

No proposition constrains what the adversary submits or queries; the premises are the existing
read-count budgets. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round216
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

/-- The mass bound of the shift-coincidence event on a run of at most `Q` first reads. -/
def shiftEps (Q : Nat) : ℚ := (Q : ℚ) * (257 * (Q : ℚ) / (256 ^ 32 : ℚ))

/-- Round 215's endpoint with the shift-coincidence term for `M` honest tree-node reads. -/
def ksEpsE (Q Z M : Nat) : ℚ :=
  AspisRR.Round215.ksEpsZ Q Z + (M : ℚ) * AspisPerStep.RowStarts.capMax * shiftEps (Q + 1111)

theorem shiftEps_nonneg (Q : Nat) : 0 ≤ shiftEps Q := by
  unfold shiftEps
  positivity

theorem ksEpsE_zero (Q Z : Nat) : ksEpsE Q Z 0 = AspisRR.Round215.ksEpsZ Q Z := by
  simp [ksEpsE]

theorem ksEpsE_nonneg (Q Z M : Nat) : 0 ≤ ksEpsE Q Z M := by
  unfold ksEpsE
  have h1 := AspisRR.Round215.ksEpsZ_nonneg Q Z
  have h2 := shiftEps_nonneg (Q + 1111)
  have h3 : 0 ≤ AspisPerStep.RowStarts.capMax := AspisPerStep.RowStarts.capMax_nonneg
  have h4 : (0 : ℚ) ≤ (M : ℚ) * AspisPerStep.RowStarts.capMax := by positivity
  nlinarith

theorem shiftEps_state (Q : Nat) :
    (Q : ℚ) * (257 * (Q : ℚ) / (Fintype.card State : ℚ)) = shiftEps Q := by
  unfold shiftEps
  rw [AspisV8R19.UniformStateFirstHit.state_card]
  norm_num

theorem mean_const_mul' {X : Type} [Fintype X] (c : ℚ) (f : X → ℚ) :
    mean (fun x => c * f x) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem lazyMean_const_mul {I A O : Type} [DecidableEq I] [Fintype A] (c : ℚ)
    (p : Program I A O) (t : Table I A) (f : View I A O → ℚ) :
    lazyMean p t (fun v => c * f v) = c * lazyMean p t f := by
  induction p generalizing t f with
  | done o => rfl
  | ask i next ih =>
    cases ht : t i with
    | some a =>
      simp only [lazyMean, ht]
      exact ih a t _
    | none =>
      simp only [lazyMean, ht]
      rw [← mean_const_mul']
      exact mean_congr fun a => ih a (put t i a) _

/-- Pathwise weight of the charged run, with the tree-node reads charged on `Ev` only. -/
theorem charged_weight40_E (D : LiteralByteProtocol.Decoder) (P : Prover) (Z M : Nat)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤
        Z + (if Ev (eval H P).1 then M else 0))
    (H : Bytes → State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (AspisR33.ChargePrefix.charged D P)).1 ≤
      ((Z : ℚ) * capMax + verifierCharge40) +
        (M : ℚ) * capMax * indicator (Ev (eval H (AspisR33.ChargePrefix.charged D P)).1) := by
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
  have hp := decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal charge40 capMax
    charge40_le_capMax emptyTable (eval H (canon P)).1
  have hcount : (decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (canon P)).1 : ℚ) ≤ Z + M * indicator (Ev ((eval H (canon P)).1 ++ Vt)) := by
    have hc : decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H (canon P)).1 =
        decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 := by rw [e]
    rw [hc]
    have h1 := hz H
    by_cases hEv : Ev (eval H P).1
    · rw [if_pos hEv] at h1
      have h2 : indicator (Ev ((eval H (canon P)).1 ++ Vt)) = 1 := by
        unfold indicator; simp [hEvm hEv]
      rw [h2]
      have h3 : (decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 : ℚ) ≤
          (Z + M : Nat) := by exact_mod_cast h1
      push_cast at h3
      linarith
    · rw [if_neg hEv] at h1
      have h2 : (0 : ℚ) ≤ indicator (Ev ((eval H (canon P)).1 ++ Vt)) := by
        unfold indicator; split <;> norm_num
      have h3 : (decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 : ℚ) ≤ Z := by
        exact_mod_cast (by omega : decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
          (eval H P).1 ≤ Z)
      have h4 : (0 : ℚ) ≤ (M : ℚ) * indicator (Ev ((eval H (canon P)).1 ++ Vt)) :=
        mul_nonneg (Nat.cast_nonneg M) h2
      linarith
  have hfin := mul_le_mul_of_nonneg_right hcount capMax_nonneg
  have hv := hVw (applyTrace emptyTable (eval H (canon P)).1)
  have hring : ((Z : ℚ) + M * indicator (Ev ((eval H (canon P)).1 ++ Vt))) * capMax =
      Z * capMax + M * capMax * indicator (Ev ((eval H (canon P)).1 ++ Vt)) := by ring
  linarith

/-- The mass of the shift-coincidence event on the charged run. -/
theorem Ev_mass_charged (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.ChargePrefix.charged D P) emptyTable (fun v => indicator (Ev v.1)) ≤
      shiftEps (Q + 1111) := by
  have h1 : lazyMean (AspisR33.ChargePrefix.charged D P) emptyTable (fun v => indicator (Ev v.1)) ≤
      lazyMean (AspisR33.exp D P) emptyTable (fun v => indicator (Ev v.1)) := by
    apply AspisR1.OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    apply indicator_mono
    intro h
    obtain ⟨tail, ht⟩ := AspisR33.HitMass.chronological_prefix D AspisR33.dV_aspisR33 P H
    refine Ev_mono (fun q hq' => ?_) h
    have hexp : AspisR33.exp D P = AspisR33.HitMass.projected D AspisR33.dV_aspisR33 P := by
      unfold AspisR33.exp; rfl
    rw [hexp, ht]
    exact List.mem_append_left _ hq'
  have h2 := Ev_mass (Q + 1111) (AspisR33.exp D P) (AspisR33.projected_first_reads D P Q hq)
  rw [shiftEps_state] at h2
  exact h1.trans h2

theorem restricted_union_bound_weighted40_E (decodePair : AspisAcceptance.Codec)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (Q Z M : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤
        Z + (if Ev (eval H P).1 then M else 0)) :
    lazyMean (AspisR33.HitMass.projected D AspisR33.dV_aspisR33 P) emptyTable
      (fun run => indicator (AspisR33.HitMass.prefixHit (classifier40 decodePair) D P run)) ≤
      ((Z : ℚ) * capMax + verifierCharge40) + (M : ℚ) * capMax * shiftEps (Q + 1111) := by
  rw [AspisR33.HitMass.hit_mass]
  have h1 := weighted_decoded_first_read_mean AspisRows40.FinalStarts.decFinal
    (classifier40 decodePair) charge40 (AspisR33.ChargePrefix.charged D P) emptyTable
    (decFinal_le_charge40 decodePair)
  refine h1.trans ?_
  have h2 : lazyMean (AspisR33.ChargePrefix.charged D P) emptyTable
      (fun v => decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable v.1) ≤
      lazyMean (AspisR33.ChargePrefix.charged D P) emptyTable
        (fun v => ((Z : ℚ) * capMax + verifierCharge40) +
          ((M : ℚ) * capMax) * indicator (Ev v.1)) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    exact charged_weight40_E D P Z M hz H
  refine h2.trans ?_
  rw [lazyMean_add, lazyMean_const, lazyMean_const_mul]
  have h3 := Ev_mass_charged D P Q hq
  have h4 : (0 : ℚ) ≤ (M : ℚ) * capMax := mul_nonneg (Nat.cast_nonneg M) capMax_nonneg
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  linarith

/-- Round 215's route A bound with the shift-coincidence term. -/
theorem failure_union_collision_bound40P_model_E (D : LiteralByteProtocol.Decoder)
    (P : Prover) (Q Z M : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤
        Z + (if Ev (eval H P).1 then M else 0)) :
    lazyMean (AspisR33.exp D P) emptyTable
        (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) +
        QueryScanModelFailure.failureProbability (2^18) ≤ ksEpsE Q Z M := by
  have hbad : lazyMean (AspisR33.exp D P) emptyTable
      (fun run => indicator (AspisR33.FailureBound.bad40 D P Q run)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        (((Z:ℚ)*capMax + verifierCharge40) + (M : ℚ) * capMax * shiftEps (Q + 1111)) := by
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
          (restricted_union_bound_weighted40_E
            AspisOneTx.decodePairS D P Q Z M hq hz))
  have hm : lazyMean (AspisR33.exp D P) emptyTable
      (AspisRefine.Collision.failureOrCollisionMass (Q+1111)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        (((Z : ℚ)*capMax + verifierCharge40) + (M : ℚ) * capMax * shiftEps (Q + 1111)) +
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

/-- Round 190's `single_pass_KS` with `ksEpsE`. -/
theorem single_pass_KS_E (D : LiteralByteProtocol.Decoder) (P : Prover) (Q Z M : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (eval H P).1 ≤
        Z + (if Ev (eval H P).1 then M else 0)) :
    lazyMean (AspisR33.HitMass.original D dV_aspisR33 P) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) +
      QueryScanModelFailure.failureProbability (2^18) ≤ ksEpsE Q Z M := by
  have h := failure_union_collision_bound40P_model_E D P Q Z M hq hz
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
theorem freshKS_N_pointwise_E {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (erase (genN tape C D)) FS.emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))) ≤
      ksEpsE (Round191.traceLenN n + Q_H) (Q_H + n * 34) (n * 262143) := by
  have hq : ∀ H : Bytes → State,
      (eval H (RoundKS1.prodN tape C)).1.length ≤ Round191.traceLenN n + Q_H :=
    fun H => RoundKS1.prodN_length tape C H Q_H (adv H)
  have hz : ∀ H : Bytes → State,
      decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
        (eval H (RoundKS1.prodN tape C)).1 ≤
        (Q_H + n * 34) + (if Ev (eval H (RoundKS1.prodN tape C)).1 then n * 262143 else 0) := by
    intro H
    have := prodN_starts_E tape C H Q_H (adv H)
    omega
  have ks := single_pass_KS_E D (RoundKS1.prodN tape C) _ _ _ hq hz
  have mono := freshKS_le_single (genN tape C D) (RoundKS1.prodN tape C) D
    (Round47.own (genN tape C D)) (fun H => RoundKS1.gen_run_view_N tape C D H)
  have := AspisRR.Round190.queryScan_nonneg
  linarith

/-- The mean over injective tapes of the FreshKS score of the `N`-call run. -/
theorem mean_freshKS_N_E {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (advBudget : AdvBudgetN C Q_H) :
    mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤ ksEpsE (Round191.traceLenN n + Q_H) (Q_H + n * 34) (n * 262143) := by
  have hpt : ∀ t : Fin n → State,
      (if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤ ksEpsE (Round191.traceLenN n + Q_H) (Q_H + n * 34) (n * 262143) := by
    intro t
    by_cases h : Function.Injective t
    · rw [if_pos h]
      exact freshKS_N_pointwise_E (extTape t) C D Q_H (fun H => advBudget t h H)
    · rw [if_neg h]
      exact ksEpsE_nonneg _ _ _
  exact (mean_mono hpt).trans (le_of_eq (mean_const _))

#print axioms ksEpsE_nonneg
#print axioms shiftEps_state
#print axioms lazyMean_const_mul
#print axioms charged_weight40_E
#print axioms Ev_mass_charged
#print axioms restricted_union_bound_weighted40_E
#print axioms failure_union_collision_bound40P_model_E
#print axioms single_pass_KS_E
#print axioms freshKS_N_pointwise_E
#print axioms mean_freshKS_N_E
end AspisRR.Round216
end
