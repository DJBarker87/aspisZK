import AspisR33RowStarts40
import AspisR33FinalRun
import AspisLib_QueryAccounting

/-! R33 causal charged experiment. Model only: deployed packed `verify_hooked`,
two-fold schedule; `verify_with_certificate` and one-fold variant excluded.
The stored bytes remain in the executable input; no H-dependent prover. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.ChargePrefix
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8PairedCommitment
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4

abbrev prover (P : Prover) := canon P
abbrev pureDecision : Decision := fun _ _ _ => .done true

def base (D : LiteralByteProtocol.Decoder) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (HitMass.original D pureDecision (prover P)) fun v =>
    .done ((v.1.statement, v.1.proof), v.2)

def charged (D : LiteralByteProtocol.Decoder) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (OracleProgramRecording.record (base D P)) fun v =>
    .done ((v.2.1.1, RawCutTranscriptRun.proof
      (BinCompiledRunWordStability.wordsFromRun D v) v.2.1.2), true)

theorem base_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (base D P) =
      (FinalRun.proverPrefix D (canon P) H,
        (((eval H (canon P)).2.statement, (eval H (canon P)).2.proof), true)) := by
  simp only [base, eval_bind, HitMass.original_eval, HitMass.verifier, Decision.verifier,
    pureDecision, eval, List.append_nil]
  simp only [FinalRun.proverPrefix, FinalBridgeStatement.rawTrace40, Starts.verifier,
    eval_bind, eval, List.append_nil]

theorem charged_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (charged D P) =
      ((eval H (base D P)).1,
        (((eval H (base D P)).2.1.1, RawCutTranscriptRun.proof
          (BinCompiledRunWordStability.wordsFromRun D (eval H (base D P)))
          (eval H (base D P)).2.1.2),true)) := by
  simp only [charged, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]

theorem base_trace (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (base D P)).1 = (eval H (canon P)).1 ++
      (eval H (Starts.verifier D (eval H (canon P)).2.stored (fun _ _ => true)
        (eval H (canon P)).2.statement (eval H (canon P)).2.proof)).1 := by
  rw [base_eval]
  rfl

theorem starts (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (charged D P)).1 ≤ Q+41 := by
  rw [charged_eval, base_trace, DecodedFirstReadUnionBound.decoderFirstReads_append]
  have hp := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal
    emptyTable (eval H (canon P)).1
  have hlen : (eval H (canon P)).1.length ≤ Q := by rw [canon_eval]; exact hq H
  apply Nat.add_le_add (hp.trans hlen)
  rw [starts_effective]
  exact AspisRows40.FinalStarts.verifier_starts D (fun _ _ => true) H _ _ _

#print axioms base_eval
#print axioms charged_eval
#print axioms base_trace
#print axioms starts
end AspisR33.ChargePrefix
end
