import AspisRRSalt153Common
import AspisRRSalt152Joint

set_option autoImplicit false
set_option diagnostics true
set_option pp.proofs true
set_option pp.explicit true
noncomputable section
namespace AspisRR.RoundSalt154.KernelProbe
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt149
open AspisRR.RoundSalt152 AspisRR.RoundSalt153
attribute [local irreducible] localEnd endObservation observationProgram call enrichedCall

theorem pair_step {A B : Type} (x : A) (y : B) (z : A × B)
    (hx : x = z.1) (hy : y = z.2) : (x,y) = z :=
  Prod.ext hx hy
#print pair_step

/- Minimal guard reproducer, compiled at bc0dd09910e. The inactive text is
retained so this diagnostic module itself has a clean checked form.
/-- Isolated conversion from the two compiled components to their product. -/
theorem common_selected_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    ((eval H (observationProgram D s m k post)).2,eval H (localEnd D s m post dec)) =
      (eval H (endObservation D s m k post dec)).2 := by
  show_term
    exact Prod.ext (end_observation_at D s m k H post dec).symm
      (end_prefix_at D s m k H post dec).1.symm
-/
#print axioms pair_step
set_option pp.privateNames true in
#print AspisRR.RoundSalt152.jointEnd
end AspisRR.RoundSalt154.KernelProbe
end
