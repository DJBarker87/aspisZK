import AspisRRSalt154Bridge
import AspisRRSalt152Joint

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

/-- The existing private constructor is named explicitly; it is not rebuilt. -/
theorem joint_constructor (honest : Program Bytes State Exit)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool))
    (forced : Fin 8 → Program Bytes State Built) (k : Fin 8) (H : Bytes → State) :
    RoundSalt152.selected (eval H
      (_private.AspisRRSalt152Joint.0.AspisRR.RoundSalt152.joined
        (endBody honest post terminal (forced 0)) forced)).2 k =
      (eval H (endBody honest post terminal (forced k))).2 := by
  simp only [RoundSalt152.selected,
    _private.AspisRRSalt152Joint.0.AspisRR.RoundSalt152.joined_at,
    endBody, eval_bind, Round87.capture_eval, eval]

theorem joint_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    jointEnd D s m post dec =
      _private.AspisRRSalt152Joint.0.AspisRR.RoundSalt152.joined
        (endObservation D s m 0 post dec)
        (fun k : Fin 8 => forcedBuild D m.val (tapeOf s m.val) k.val) := by
  delta jointEnd
  rfl

/-- The other previously guarded join also follows from constructor equations. -/
theorem joint_selected_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt152.selected (eval H (jointEnd D s m post dec)).2 k =
      (eval H (endObservation D s m k post dec)).2 :=
  Eq.trans (congrArg (fun p => RoundSalt152.selected (eval H p).2 k)
    (Eq.trans (joint_equation D s m post dec)
      (congrArg (fun p => _private.AspisRRSalt152Joint.0.AspisRR.RoundSalt152.joined p
        (fun j : Fin 8 => forcedBuild D m.val (tapeOf s m.val) j.val))
        (end_equation D s m 0 post dec))))
    (Eq.trans (joint_constructor (honest := call D m.val (tapeOf s m.val))
      (post := fun p => post (reply D m.val (tapeOf s m.val) p))
      (terminal := fun f => AspisRR.experiment dec (RoundSalt68.terminal RoundSalt46.nodeC)
        (.done (localOutcome D m.val f)))
      (forced := fun j : Fin 8 => forcedBuild D m.val (tapeOf s m.val) j.val)
      (k := k) (H := H))
      (congrArg (fun p => (eval H p).2) (Eq.symm (end_equation D s m k post dec))))

#print axioms joint_constructor
#print axioms joint_equation
#print axioms joint_selected_at
end AspisRR.RoundSalt154
end
