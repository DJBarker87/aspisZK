import AspisRRSalt150Queried

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149

/-- Exact identification with round 147's actual queried branch. The event
requires non-visibility only for the actually accepted selected attempt. -/
theorem queried_data_actual {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input) :
    queriedData D shown s v m k f i r
      (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2 ↔
      openingSafe D shown s v m k f i H ∧
        readsThree D s v m k f i r H (afterCall D s v m H post) := by
  rw [observation_at D s distinct]
  rfl

#print axioms queried_data_actual
end AspisRR.RoundSalt150
end
