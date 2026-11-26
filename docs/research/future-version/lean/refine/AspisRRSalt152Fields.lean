import AspisRRSalt152Mass

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt152
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt149

/-- Small diagnostic characteristic equation; the terminal execution remains
opaque. This avoids expanding two copies of the height-18 END description. -/
theorem end_diagnostic_fields {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (endObservation D s m k post dec)).2.1 =
      ((eval H (forcedBuild D m.val (tapeOf s m.val) k.val)).2,
       (eval H (enrichedCall D m.val (tapeOf s m.val))).2.exit,
       eval H (post (reply D m.val (tapeOf s m.val)
         (eval H (call D m.val (tapeOf s m.val)))))) := by
  rw [end_observation_at]
  simp only [observationProgram,eval_bind,Round87.capture_eval,eval]

#print axioms end_diagnostic_fields
end AspisRR.RoundSalt152
end
