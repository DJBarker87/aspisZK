import AspisRRSalt146Instance

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt145

/-- The outer option records the existing reply's success/bottom distinction.
The inner replay remains total even on malformed internal trace values. -/
def publicCallReplay (shown : ShowPlan) (m : Nat) (t : CallTrace) :
    Option (Option AttemptReplay) :=
  match t.exit with
  | .accepted _ => some (publicReplay shown m t)
  | _ => none

def serialiseCall (g : Nat → Option AttemptReplay → Input) (m : Nat)
    (r : Option (Option AttemptReplay)) : Reply := r.map (g m)

/-- Exact factorisation of the existing reply, failures included. It is derived
from publication factorisation and execution projection, not assumed. -/
theorem reply_factorisation {Private : Type} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ m s H,
      reply D m s (eval H (call D m s)) =
      serialiseCall g m (publicCallReplay shown m (eval H (enrichedCall D m s)).2) := by
  obtain ⟨g,hg⟩ := publication_factorisation D shown factors
  refine ⟨g,fun m s H => ?_⟩
  have he := congrArg Prod.snd (call_projection D m s H)
  dsimp only [projectCallView] at he
  unfold reply
  rw [← he]
  cases hx : (eval H (enrichedCall D m s)).2.exit <;>
    simp only [publicCallReplay, hx, serialiseCall, Option.map_some, Option.map_none, hg]

/-- The concrete public-data example meets this exact reply interface too.
No whole-call salt swap or terminal mass statement is asserted here. -/
theorem example_reply_factorisation (base : Input) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ m s H,
      reply (exampleData base) m s (eval H (call (exampleData base) m s)) =
      serialiseCall g m (publicCallReplay exampleShown m
        (eval H (enrichedCall (exampleData base) m s)).2) :=
  reply_factorisation _ _ (example_publish_factors base)

#print axioms reply_factorisation
#print axioms example_reply_factorisation
end AspisRR.RoundSalt146
end
