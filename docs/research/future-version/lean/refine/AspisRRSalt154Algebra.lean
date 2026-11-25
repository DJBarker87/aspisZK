import AspisRRSalt153Common

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt154
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt143 AspisRR.RoundSalt146 AspisRR.RoundSalt149

/-- All four effectful components are parameters, with no concrete call body. -/
def localBody (honest : Program Bytes State Exit)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool)) :
    Program Bytes State (Outcome × Bool) :=
  bind (Round87.capture honest) fun p => bind (post p) terminal

def endBody (honest : Program Bytes State Exit)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool))
    (forced : Program Bytes State Built) : Program Bytes State (Observation × Run) :=
  bind (Round87.capture honest) fun p =>
  bind (Round87.capture (post p)) fun z =>
  bind (Round87.capture (terminal z.2)) fun t =>
  bind forced fun b => .done ((b,p.2,z),(p.1 ++ z.1 ++ t.1,t.2))

def observationBody (honest : Program Bytes State Exit)
    (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (forced : Program Bytes State Built) : Program Bytes State Observation :=
  bind forced fun b =>
  bind (Round87.capture enriched) fun c =>
  bind (Round87.capture honest) fun p =>
  bind (Round87.capture (post p)) fun z => .done (b,c.2.exit,z)

def commonBody (head : Program Bytes State (Outcome × Bool))
    (diagnostics : Fin 8 → Program Bytes State Observation) :
    Program Bytes State RoundSalt153.CommonObservation :=
  RoundSalt153.joined (Round87.capture head) diagnostics

/-- This is checked while every program being evaluated is a variable. -/
theorem constructor_bridge (honest : Program Bytes State Exit)
    (enriched : Program Bytes State CallTrace)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool))
    (forced : Fin 8 → Program Bytes State Built) (k : Fin 8) (H : Bytes → State)
    (projection : projectCallView (eval H enriched) = eval H honest) :
    RoundSalt153.selected (eval H (commonBody (localBody honest post terminal)
      (fun j => observationBody honest enriched post (forced j)))).2 k =
      (eval H (endBody honest post terminal (forced k))).2 := by
  have exits := congrArg Prod.snd projection
  dsimp only [projectCallView] at exits
  simp only [RoundSalt153.selected, commonBody, RoundSalt153.joined_at,
    Round87.capture_eval, localBody, observationBody, endBody, eval_bind, eval, exits, List.append_nil, List.append_assoc]

private theorem assoc {A B C : Type} (p : Program Bytes State A)
    (f : A → Program Bytes State B) (g : B → Program Bytes State C) :
    bind (bind p f) g = bind p (fun a => bind (f a) g) := by
  induction p with
  | done a => rfl
  | ask a next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext v
    exact ih v

/-- Distribution of the experiment constructor, before concrete arguments. -/
theorem experiment_factor (honest : Program Bytes State Exit)
    (post : View Bytes State Exit → Program Bytes State Input)
    (out : Input → Outcome) (dec : LiteralByteProtocol.Decoder) (decision : Decision) :
    AspisRR.experiment dec decision
      (bind (Round87.capture honest) fun p => bind (post p) fun f => .done (out f)) =
    localBody honest post (fun f => AspisRR.experiment dec decision (.done (out f))) := by
  simp only [AspisRR.experiment, localBody, assoc, AspisV8R19.OracleProgramOps.bind]

/-- The build projection, with the terminal experiment still a variable. -/
theorem constructor_build (honest : Program Bytes State Exit)
    (post : View Bytes State Exit → Program Bytes State Input)
    (terminal : Input → Program Bytes State (Outcome × Bool))
    (forced : Program Bytes State Built) (H : Bytes → State) :
    (eval H (endBody honest post terminal forced)).2.1.1 = (eval H forced).2 := by
  simp only [endBody, eval_bind, Round87.capture_eval, eval]

#print axioms constructor_bridge
#print axioms experiment_factor
#print axioms constructor_build
end AspisRR.RoundSalt154
end
