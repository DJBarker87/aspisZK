import CausalCode

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude

/-- Symbolic evaluation of the salt loop, including every repeated binding read. -/
theorem saltsCode_eval (H : Hash) (c : Context) (seed : State) (tag : Fin 256)
    (is : List Nat) :
    eval H (saltsCode c seed tag is) =
      (reads H (is.flatMap fun i => [bindingFrame c, saltFrame H c seed tag i]),
       (is.map fun i => answer H (saltFrame H c seed tag i),
        is.flatMap fun i => [bindingFrame c, saltFrame H c seed tag i])) := by
  induction is with
  | nil => simp [saltsCode,eval,reads]
  | cons i rest ih =>
    simp [saltsCode,askAll_eval,eval_bind,eval,answerAt,saltFrame,answer,reads,ih]

/-- Every queried salt is read back at its original index. -/
theorem salt_lookup (H : Hash) (c : Context) (seed : State) (tag : Fin 256)
    (i : Nat) (hi : i < 2^18) :
    answerAt (eval H (saltsCode c seed tag (List.range (2^18)))).2.1 i =
      answer H (saltFrame H c seed tag i) := by
  simp only [saltsCode_eval, answerAt, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

#print axioms saltsCode_eval
#print axioms salt_lookup
end PVSim.Causal
end
