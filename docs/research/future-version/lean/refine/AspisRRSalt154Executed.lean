import AspisRRSalt154Bridge
import AspisRRSalt153Executed

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt154
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt149
open AspisRR.RoundSalt152

/-- Concrete projection obtained by applying the generic constructor law. -/
theorem end_build_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (endObservation D s m k post dec)).2.1.1 =
      (eval H (forcedBuild D m.val (tapeOf s m.val) k.val)).2 :=
  Eq.trans (congrArg (fun p => (eval H p).2.1.1) (end_equation D s m k post dec))
    (constructor_build (honest := call D m.val (tapeOf s m.val))
      (post := fun p => post (reply D m.val (tapeOf s m.val) p))
      (terminal := fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
        (.done (localOutcome D m.val f)))
      (forced := forcedBuild D m.val (tapeOf s m.val) k.val) (H := H))

/-- An executed completed build attaches to the collapsed END observation. -/
theorem executed_end_build {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built)
    (entered : (k.val,t) ∈ (eval H (enrichedCall D m.val (tapeOf s m.val))).2.attempts)
    (completed : t.built = some b) :
    b = (eval H (endObservation D s m k post dec)).2.1.1 :=
  Eq.trans (RoundSalt153.executed_completed_diagnostic D m.val (tapeOf s m.val)
    k.val H t b entered completed) (Eq.symm (end_build_at D s m k H post dec))

#print axioms end_build_at
#print axioms executed_end_build
end AspisRR.RoundSalt154
end
