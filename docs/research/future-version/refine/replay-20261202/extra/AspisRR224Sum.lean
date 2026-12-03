import AspisRR224Fresh
import AspisRR217Ks

/-! Round 224, item 4 (fourth part): the mass of `badG` and the FreshKS bound of the `N`-call run.

* `ksEpsG Q Z mu = ksEpsZ Q Z + (Q+1111)/256^27 + mu` (round 215's `ksEpsZ` already holds
  `kappa (Q+1111) + (Z * capMax + verifierCharge40) + 2^-126 + 2^-454`).  `Z` counts the adversary's reads only;
  no term is proportional to the honest calls' reads, the honest chain reads are not charged, and no
  term multiplies `capMax` by a number of honest or verifier reads other than round 215's verifier charge.
* `mass_badG`, `freshKS_N_mean_G`: the mass of `badG` and the FreshKS mean on the lazy oracle, from
  `freshKS_pointwise_G`.
* `mean_freshKS_N_G`: the mean over injective tapes.

`mu` is a bound on the mass of the failure of the route predicate `N` on the single-pass log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisR33 AspisRefine.Collision
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round196 AspisRR.Round223 AspisRR.Round216 AspisRR.Round190 AspisRR.Round203
open AspisRR.Round218 (prodNM prefixHitAdv)
attribute [local instance] Classical.propDecidable

def ksEpsG (Q Z : Nat) (mu : ℚ) : ℚ :=
  AspisRR.Round215.ksEpsZ Q Z + ((Q + 1111 : Nat) : ℚ) / (256 : ℚ) ^ 27 + mu

theorem ind_or4 (A B C E : Prop) :
    indicator (A ∨ B ∨ C ∨ E) ≤ indicator A + (indicator B + (indicator C + indicator E)) := by
  have h1 := indicator_or_le A (B ∨ C ∨ E)
  have h2 := indicator_or_le B (C ∨ E)
  have h3 := indicator_or_le C E
  linarith

theorem indicator_badG_le (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (Q : Nat) (N : List (Bytes × State) → Prop)
    (run : RawCutProverCompiler.RunView) :
    indicator (badG D Pm Q N run) ≤
      indicator (RecordedBinaryExperimentBin.binaryCollision (Q+1111) run) +
        (indicator (prefixHitAdv AspisOneTx.decodePairS D Pm
          (AspisR33.HitMass.recovered D (MarkedMass.erase Pm) run).1) +
        (indicator (AspisRR.Round220.DomainPrefixAnswer run.1) + indicator (¬ N run.1))) :=
  ind_or4 _ _ _ _

theorem mass_pha {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun run => indicator (prefixHitAdv AspisOneTx.decodePairS D (prodNM tape C)
        (AspisR33.HitMass.recovered D (RoundKS1.prodN tape C) run).1)) ≤
      (Q_H : ℚ) * capMax + verifierCharge40 := by
  have e := AspisR33.HitMass.mass_of_recovered D AspisR33.dV_aspisR33 (RoundKS1.prodN tape C)
    (fun v => indicator (prefixHitAdv AspisOneTx.decodePairS D (prodNM tape C) v.1))
  have h := AspisRR.Round218.prefixHitAdv_mass_prodN tape C AspisOneTx.decodePairS D Q_H adv
  exact e.le.trans h

theorem mass_dpa {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun run => indicator (AspisRR.Round220.DomainPrefixAnswer run.1)) ≤
      ((Round191.traceLenN n + Q_H + 1111 : Nat) : ℚ) / (256 : ℚ) ^ 27 := by
  have hq : ∀ H : Bytes → State,
      (eval H (RoundKS1.prodN tape C)).1.length ≤ Round191.traceLenN n + Q_H :=
    fun H => RoundKS1.prodN_length tape C H Q_H (adv H)
  have hP := AspisR33.projected_first_reads D (RoundKS1.prodN tape C) _ hq
  refine le_trans ?_ (AspisRR.Round221.domainPrefixAnswer_mass (Round191.traceLenN n + Q_H + 1111) _ hP)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  exact indicator_mono (fun h => ⟨⟨H, FS.eval_consistent H _⟩, h⟩)

theorem mass_coll {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun run => indicator (RecordedBinaryExperimentBin.binaryCollision
        (Round191.traceLenN n + Q_H + 1111) run)) ≤
      BinCombinedMerkleCollision.kappa (Round191.traceLenN n + Q_H + 1111) := by
  have hq : ∀ H : Bytes → State,
      (eval H (RoundKS1.prodN tape C)).1.length ≤ Round191.traceLenN n + Q_H :=
    fun H => RoundKS1.prodN_length tape C H Q_H (adv H)
  have hP := AspisR33.projected_first_reads D (RoundKS1.prodN tape C) _ hq
  exact BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv _ _ hP

theorem mass_badG {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H)
    (N : List (Bytes × State) → Prop) (mu : ℚ)
    (hmu : lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun v => indicator (¬ N v.1)) ≤ mu) :
    lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun run => indicator (badG D (prodNM tape C) (Round191.traceLenN n + Q_H) N run)) ≤
      BinCombinedMerkleCollision.kappa (Round191.traceLenN n + Q_H + 1111) +
        ((Q_H : ℚ) * capMax + verifierCharge40) +
        ((Round191.traceLenN n + Q_H + 1111 : Nat) : ℚ) / (256 : ℚ) ^ 27 + mu := by
  have hc := mass_coll tape C D Q_H adv
  have hpha := mass_pha tape C D Q_H adv
  have hdpa := mass_dpa tape C D Q_H adv
  have step : lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun run => indicator (badG D (prodNM tape C) (Round191.traceLenN n + Q_H) N run)) ≤
      lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable (fun run =>
        indicator (RecordedBinaryExperimentBin.binaryCollision
          (Round191.traceLenN n + Q_H + 1111) run) +
        (indicator (prefixHitAdv AspisOneTx.decodePairS D (prodNM tape C)
          (AspisR33.HitMass.recovered D (RoundKS1.prodN tape C) run).1) +
        (indicator (AspisRR.Round220.DomainPrefixAnswer run.1) + indicator (¬ N run.1)))) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    have := indicator_badG_le D (prodNM tape C) (Round191.traceLenN n + Q_H) N
      (eval H (AspisR33.exp D (RoundKS1.prodN tape C)))
    rw [AspisRR.Round218.erase_prodNM] at this
    exact this
  refine step.trans ?_
  rw [lazyMean_add, lazyMean_add, lazyMean_add]
  linarith

theorem freshKS_N_mean_G {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H)
    (N : List (Bytes × State) → Prop)
    (hN : ∀ L V : List (Bytes × State), N (L ++ V) → NodeInert L) (mu : ℚ)
    (hmu : lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun v => indicator (¬ N v.1)) ≤ mu) :
    lazyMean (erase (genN tape C D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))) ≤
      ksEpsG (Round191.traceLenN n + Q_H) Q_H mu := by
  have h1 : lazyMean (erase (genN tape C D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))) ≤
      lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable (fun run =>
        indicator (badG D (prodNM tape C) (Round191.traceLenN n + Q_H) N run) + 1/(2:ℚ)^126) := by
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    exact freshKS_pointwise_G tape C D Q_H adv N hN H
  rw [lazyMean_add, lazyMean_const] at h1
  have h2 := mass_badG tape C D Q_H adv N mu hmu
  have h3 : (0 : ℚ) ≤ 1/(2:ℚ)^454 := by positivity
  unfold ksEpsG AspisRR.Round215.ksEpsZ
  have e : Round191.traceLenN n + Q_H + 1111 = Round191.traceLenN n + Q_H + 1111 := rfl
  linarith

#print axioms mass_pha
#print axioms mass_dpa
#print axioms mass_coll
#print axioms mass_badG
#print axioms freshKS_N_mean_G
end AspisRR.Round224
end
