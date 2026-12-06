import AspisLib_Namespaces
import OraclePortStoredReductionC7
import OraclePortFrozen2Roots
import OraclePortRowsCanonicalC6
import OraclePortWords
import RWireRawFullPublicRun
import RWireCheckedFormat
import R1FollowAppend
import OraclePortConsumer
import AspisLib_Guard
import OraclePortFrozen2Checkpoint
import OraclePortFrozenOrderBounds
import OraclePortFrozen2Resource
import OracleProgramLawExt

/-! The charged experiment stops before terminal reads. Its proof metadata
is computed from the same causal cuts as the adopted full experiment. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.Frozen2StartChargePrefix
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open OraclePortFrozen2Consumer

abbrev prover (P : Prover) := OraclePortStoredProjectionC4.project (canon P)
abbrev base (D : LiteralByteProtocol.Decoder) (P : Prover) :=
  RawCutProverCompiler.experiment (prover P) (RawCutProverCompiler.verifier D (fun _ _ => true))

def charged (D : LiteralByteProtocol.Decoder) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (RawCutProverCompiler.compiled D (fun _ _ => true)
    (BinCompiledRunWordStability.wordsFromRun D) (prover P)) fun i => .done (i,true)

theorem charged_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (charged D P) =
      ((eval H (base D P)).1,
        (((eval H (base D P)).2.1.1, RawCutTranscriptRun.proof
          (BinCompiledRunWordStability.wordsFromRun D (eval H (base D P)))
          (eval H (base D P)).2.1.2),true)) := by
  simp only [charged,eval_bind,RawCutProverCompiler.eval_compiled,eval,List.append_nil,base]

theorem prover_eval (P : Prover) (H : Bytes → State) :
    eval H (prover P) = ((eval H P).1,
      ((eval H P).2.statement,R16CanonReduction.proof (eval H P).2.proof)) := by
  rw [prover,OraclePortStoredProjectionC4.project_eval,canon_eval]
  rfl

theorem fibre_prover (s : Bytes) (P : Prover) :
    OraclePortStoredReductionC7.pairProver s P = prover P := by
  unfold OraclePortStoredReductionC7.pairProver prover
    OraclePortStoredProjectionC4.project canon OraclePortStoredReductionC7.fixStored
  induction P with
  | done i => rfl
  | ask a k ih =>
    simp only [AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext v
    exact ih v




theorem starts (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    DecodedFirstReadUnionBound.decoderFirstReads RecordedBinaryExperimentBin.dec emptyTable
      (eval H (charged D P)).1 ≤ Q+34 := by
  rw [charged_eval]
  unfold base
  rw [RawCutProverCompiler.experiment_eval,
    DecodedFirstReadUnionBound.decoderFirstReads_append]
  have hp := DecoderQueryAccounting.starts_le_queries RecordedBinaryExperimentBin.dec
    emptyTable (eval H (prover P)).1
  have hlen : (eval H (prover P)).1.length ≤ Q := by rw [prover_eval]; exact hq H
  exact Nat.add_le_add (hp.trans hlen) (BinHonestQueryBudget.verifier_starts D
    (fun _ _ => true) H _ _ _)



/-- The observable reads only the charged charged, reconstructed from the
full record. Its fallback oracle values are never used. -/
def recovered (D : LiteralByteProtocol.Decoder) (P : Prover)
    (run : RawCutProverCompiler.RunView) : RawCutProverCompiler.RunView :=
  eval (OracleProgramReplay.oracleOf run.1) (charged D P)


#print axioms charged_eval
#print axioms prover_eval
#print axioms fibre_prover
#print axioms starts
end AspisR1.Frozen2StartChargePrefix
end
