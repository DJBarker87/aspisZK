import AspisRRKS82Joint
import AspisR33FailureBound

/-! Node-parameterized recorded extraction failure and joint-law transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS83
open FS FS2 R0C.V3
open AspisPool.AlgorithmicCircleDecoderV7 AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.BinMerkle32Path
open RawCutProverCompiler (Prover Public)
open OracleDecisionFeasibilityCore (Decision)
open AspisRec40.Frames (V)
attribute [local instance] Classical.propDecidable

def extractWords (pub : Public) (words : CanonicalCutEnrichedTranscript.Words)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Option SpendRelation.Wspend :=
  (SemanticPublicWire.parsePublic pub.pubBytes).bind fun decoded =>
    GSByteJointSpendExtractor.extract decoded
      (LiteralTypedWords.word ExactBaseProjection.embed
        (algebraMap QM31Exact AspisWideTower.WideExact) words.c1 words.c2)
      (fun _ => words.final) coins

def failureObservable (pub : Public) (words : CanonicalCutEnrichedTranscript.Words)
    (accepted : Bool) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
    indicator (accepted = true ∧ extractWords pub words coins = none))

theorem failure_law (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) :
    lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
      (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
      (fun run => failureObservable run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) =
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
      (fun run => failureObservable run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) :=
  AspisRR.RoundKS82.public_words_accept_law node D d P failureObservable

#print axioms failure_law
end AspisRR.RoundKS83
end
