import AspisRRSalt154Algebra

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt154
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt149
open AspisRR.RoundSalt46 AspisRR.RoundSalt152

/-- Each concrete program gets one constructor equation, without evaluation. -/
theorem common_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt153.commonEnd D s m post dec = commonBody (localEnd D s m post dec)
      (fun k : Fin 8 => observationProgram D s m k post) := by
  delta RoundSalt153.commonEnd
  rfl

theorem end_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    endObservation D s m k post dec =
      endBody (call D m.val (tapeOf s m.val))
        (fun p => post (reply D m.val (tapeOf s m.val) p))
        (fun f => AspisRR.experiment dec (RoundSalt68.terminal nodeC)
          (.done (localOutcome D m.val f)))
        (forcedBuild D m.val (tapeOf s m.val) k.val) := by
  delta endObservation
  rfl

theorem observation_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) :
    observationProgram D s m k post =
      observationBody (call D m.val (tapeOf s m.val))
        (enrichedCall D m.val (tapeOf s m.val))
        (fun p => post (reply D m.val (tapeOf s m.val) p))
        (forcedBuild D m.val (tapeOf s m.val) k.val) := by
  delta observationProgram
  rfl

theorem local_equation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    localEnd D s m post dec = AspisRR.experiment dec (RoundSalt68.terminal nodeC)
      (bind (Round87.capture (call D m.val (tapeOf s m.val))) fun p =>
       bind (post (reply D m.val (tapeOf s m.val) p)) fun f =>
       .done (localOutcome D m.val f)) := by
  delta localEnd
  rfl

theorem local_program {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    localEnd D s m post dec = localBody (call D m.val (tapeOf s m.val))
      (fun p => post (reply D m.val (tapeOf s m.val) p))
      (fun f => AspisRR.experiment dec (RoundSalt68.terminal nodeC)
        (.done (localOutcome D m.val f))) :=
  Eq.trans (local_equation D s m post dec)
    (experiment_factor (honest := call D m.val (tapeOf s m.val))
      (post := fun p => post (reply D m.val (tapeOf s m.val) p))
      (out := localOutcome D m.val) (dec := dec) (decision := RoundSalt68.terminal nodeC))

theorem common_program {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt153.commonEnd D s m post dec =
      commonBody (localBody (call D m.val (tapeOf s m.val))
        (fun p => post (reply D m.val (tapeOf s m.val) p))
        (fun f => AspisRR.experiment dec (RoundSalt68.terminal nodeC)
          (.done (localOutcome D m.val f))))
        (fun k : Fin 8 => observationBody (call D m.val (tapeOf s m.val))
          (enrichedCall D m.val (tapeOf s m.val))
          (fun p => post (reply D m.val (tapeOf s m.val) p))
          (forcedBuild D m.val (tapeOf s m.val) k.val)) :=
  Eq.trans (common_equation D s m post dec)
    (congrArg₂ commonBody (local_program D s m post dec)
      (funext (fun k => observation_equation D s m k post)))

/-- Concrete bridge composed exclusively through the constructor equations. -/
theorem common_selected_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt153.selected (eval H (RoundSalt153.commonEnd D s m post dec)).2 k =
      (eval H (endObservation D s m k post dec)).2 :=
  Eq.trans (congrArg (fun p => RoundSalt153.selected (eval H p).2 k)
    (common_program D s m post dec))
    (Eq.trans (constructor_bridge
      (honest := call D m.val (tapeOf s m.val))
      (enriched := enrichedCall D m.val (tapeOf s m.val))
      (post := fun p => post (reply D m.val (tapeOf s m.val) p))
      (terminal := fun f => AspisRR.experiment dec (RoundSalt68.terminal nodeC)
        (.done (localOutcome D m.val f)))
      (forced := fun j : Fin 8 => forcedBuild D m.val (tapeOf s m.val) j.val)
      (k := k) (H := H) (projection := call_projection D m.val (tapeOf s m.val) H))
      (congrArg (fun p => (eval H p).2) (Eq.symm (end_equation D s m k post dec))))

#print axioms common_equation
#print axioms end_equation
#print axioms observation_equation
#print axioms local_equation
#print axioms local_program
#print axioms common_program
#print axioms common_selected_at
end AspisRR.RoundSalt154
end
