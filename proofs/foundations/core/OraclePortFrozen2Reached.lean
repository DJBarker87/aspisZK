import OraclePortFrozenOrderChecks
import OraclePortFrozen2Checkpoint
import OraclePortFrozenOrderBounds
import OraclePortFrozen2Resource
import OraclePortStoredAccountingC4
import OraclePortStoredProjectionC4

/-! Bind the containing trace to the actual adaptive stored-proof experiment.
No fixed stored proof is chosen outside the prover or across oracle worlds. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.OraclePortFrozen2Reached
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortFrozenOrder (slotPrograms)

abbrev input (P : Prover) (H : Bytes → State) := (eval H P).2
abbrev transcript (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  (LiteralByteProtocol.protocol D).transcript H (input P H).statement (input P H).proof 33
abbrev reached (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  LiteralTranscript.erasePrefix (transcript D P H)
abbrev terminal (P : Prover) (H : Bytes → State) := LiteralTranscript.erase ((input P H).proof 33)








end AspisR1.OraclePortFrozen2Reached
end
