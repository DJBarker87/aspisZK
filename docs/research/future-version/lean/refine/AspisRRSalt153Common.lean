import AspisRRSalt153Join

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt153
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143
open OraclePortStoredExperimentC4 AspisRR.RoundSalt145
open AspisRR.RoundSalt146 AspisRR.RoundSalt149 AspisRR.RoundSalt152

attribute [local irreducible] localEnd endObservation observationProgram call enrichedCall

abbrev CommonObservation := (Fin 8 → Observation) × Run

def selected (e : CommonObservation) (k : Fin 8) : Observation × Run := (e.1 k,e.2)

/-- The actual END executes first. All subsequent programs are private
diagnostic replays on that same oracle; none of their outputs is published. -/
def commonEnd {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    Program Bytes State CommonObservation :=
  joined (Round87.capture (localEnd D s m post dec))
    (fun k : Fin 8 => observationProgram D s m k post)

/-- Direct generic-join application. Its proof does not inspect the call. -/
theorem common_marginal {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    selected (eval H (commonEnd D s m post dec)).2 k =
      ((eval H (observationProgram D s m k post)).2,eval H (localEnd D s m post dec)) := by
  exact (selected_core (Round87.capture (localEnd D s m post dec))
    (fun j : Fin 8 => observationProgram D s m j post) k H).trans
      (congrArg (fun r => ((eval H (observationProgram D s m k post)).2,r))
        (congrArg Prod.snd (Round87.capture_eval H (localEnd D s m post dec))))

/-- The selected coordinate is round 152's already bounded observation.
Both equations used below were compiled in round 152. -/
theorem common_selected_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    selected (eval H (commonEnd D s m post dec)).2 k =
      (eval H (endObservation D s m k post dec)).2 := by
  exact (common_marginal D s m k H post dec).trans
    (Prod.ext (end_observation_at D s m k H post dec).symm
      (end_prefix_at D s m k H post dec).1.symm)

/-- The retained Run is the original END, before any diagnostic reads. -/
theorem common_retained_run {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (commonEnd D s m post dec)).2.2 = eval H (localEnd D s m post dec) := by
  exact (congrArg Prod.snd (common_marginal D s m 0 H post dec))

#print axioms common_marginal
#print axioms common_selected_at
#print axioms common_retained_run
end AspisRR.RoundSalt153
end
