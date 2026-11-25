import AspisRRSalt151Good

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt151
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

open AspisRR.RoundSalt150

def observedSalt (d : Observation) (f : Fin 3) (i : Fin 262144) : State :=
  (familyAt d.1 f).salts[i.val]?.getD 0

/-- The event diagnostic's selected salt is the same installed coordinate.
Only the observation characteristic equation and the family projection reduce. -/
theorem observed_salt_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (H : Bytes → State) (post : Reply → Program Bytes State Input) :
    observedSalt (eval (RoundSalt147.installed D s v H)
      (observationProgram D s m k post)).2 f i = v (coordinate m k f i) := by
  rw [observation_at D s distinct]
  change ((familyAt (builtAt D v m k H) f).salts)[i.val]?.getD 0 = _
  rw [built_family]
  simp only [installedTrace, List.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some, saltsAt]

#print axioms observed_salt_at
end AspisRR.RoundSalt151
end
