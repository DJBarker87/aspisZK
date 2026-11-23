import AspisRR218Adv
import AspisR33CleanJoin

/-! Round 218, items 1 and 2: the restricted `HitInPrefix40`, and the obligation that removes the
honest-origin part.

`HitInPrefix40Adv` is `AspisR33.FailureBound.HitInPrefix40` with two changes: a freshness
condition `Fresh` on the run (in the application: the forged proof's committed roots were not
produced by an honest call, that is `¬ Reused produced r`), and the conclusion `prefixHitAdv`
instead of `prefixHit`.

`HonestStartsInert` is the statement that, on the same premises, the honest-origin partner
`prefixHitHon` does not hold.  This is the obligation of item 2 (the key lemma).  It is NOT proved
in this round; `hitInPrefix40Adv_of_inert` is the exact reduction of the restricted statement to
it, using round 33's `HitInPrefix40` (`no_third_route`) and the pathwise partition of round 218's
`prefixHit_partition`.  The reduction changes no quantifier and no premise of `HitInPrefix40`;
the premise `Fresh` is added to the hypotheses of both statements. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round218
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.AdaptiveFirstReadLaw AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.Round190 AspisRR.Round196 AspisRR.Round203
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisRR.Round216 AspisRR.Round217
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.transcriptR33

/-- The restricted `HitInPrefix40`: on an accepted, collision-free run whose forged proof is fresh,
a hit of the transcript classifier is a hit at a paid start (adversary or verifier origin). -/
def HitInPrefix40Adv (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
    (Q : Nat) (Fresh : RawCutProverCompiler.RunView → Prop) : Prop :=
  ∀ H : Bytes → State,
    (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))).2.2 = true →
    ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))) →
    Fresh (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))) →
    GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))).2.1.1 []
      (AspisR33.FailureBound.rounds40 D (MarkedMass.erase Pm) H
        (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm)))) →
    prefixHitAdv AspisOneTx.decodePairS D Pm
      (eval H (AspisR33.ChargePrefix.charged D (MarkedMass.erase Pm))).1

/-- Item 2, the key lemma, as a statement: on the same premises no start whose origin is an honest
call carries the hit. -/
def HonestStartsInert (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
    (Q : Nat) (Fresh : RawCutProverCompiler.RunView → Prop) : Prop :=
  ∀ H : Bytes → State,
    (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))).2.2 = true →
    ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))) →
    Fresh (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))) →
    GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))).2.1.1 []
      (AspisR33.FailureBound.rounds40 D (MarkedMass.erase Pm) H
        (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm)))) →
    ¬ prefixHitHon AspisOneTx.decodePairS D Pm
      (eval H (AspisR33.ChargePrefix.charged D (MarkedMass.erase Pm))).1

/-- Round 33's statement at the charged trace: a hit of the transcript classifier is a hit of the
chain of the charged run. -/
theorem hit_charged (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D P)).2.1.1 []
      (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.FailureBound.expE D P)))) :
    hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) emptyTable
      (eval H (AspisR33.ChargePrefix.charged D P)).1 := by
  have h := (AspisR33.CleanJoin.no_third_route D P Q hq).1 H ha hc hit
  have h' : hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS)
      emptyTable (AspisR33.HitMass.recovered D P (eval H (AspisR33.exp D P))).1 := h
  unfold AspisR33.exp at h'
  rw [AspisR33.HitMass.recovered_eval] at h'
  exact h'

/-- The restricted statement reduces exactly to the key lemma. -/
theorem hitInPrefix40Adv_of_inert (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (Q : Nat)
    (Fresh : RawCutProverCompiler.RunView → Prop)
    (hq : ∀ H : Bytes → State, (eval H (MarkedMass.erase Pm)).1.length ≤ Q)
    (inert : HonestStartsInert D Pm Q Fresh) : HitInPrefix40Adv D Pm Q Fresh := by
  intro H ha hc hf hit
  have h := hit_charged D (MarkedMass.erase Pm) Q hq H ha hc hit
  rcases (prefixHit_partition AspisOneTx.decodePairS D Pm H).mp h with h1 | h2
  · exact h1
  · exact absurd h2 (inert H ha hc hf hit)

#print axioms hit_charged
#print axioms hitInPrefix40Adv_of_inert
end AspisRR.Round218
end
