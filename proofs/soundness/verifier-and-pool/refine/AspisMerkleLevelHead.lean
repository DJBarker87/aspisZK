import AspisMerkleLevelBody

/-! A pointwise head equation for the existing model runLevel, used to match
one actual mutable-loop step. No model definition is changed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OracleDecisionMultiTree AspisR1.BinMerkle32Path

attribute [local instance] Classical.propDecidable

def levelHead (H : Oracle) : Live → Bytes → Option ((Nat × State) × Live × Bytes)
  | [], _ => none
  | (i,v)::rest, nodes =>
      if (match rest with | (j,_)::_ => decide (paired i j) | [] => false) then
        some ((i/2, H (nodeInput (children v (rest.head!).2))), rest.drop 1, nodes)
      else match AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) with
        | none => none
        | some sibling => some ((i/2, H (nodeInput
            (if i % 2 = 0 then children v sibling else children sibling v))),
            rest, nodes.drop 32)

theorem runLevel_head (fuel : Nat) (H : Oracle) (i : Nat) (v : State)
    (rest : Live) (nodes : Bytes) :
    (eval H (runLevel (fuel+1) ((i,v)::rest) nodes)).2 =
      match levelHead H ((i,v)::rest) nodes with
      | none => none
      | some (parent, tail, remaining) =>
        ((eval H (runLevel fuel tail remaining)).2).map
          (fun out => (parent::out.1, out.2)) := by
  cases rest with
  | nil =>
    simp only [runLevel, levelHead, Bool.false_eq_true, ↓reduceIte]
    cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;>
      simp [hd, eval, eval_bind]
  | cons head rest =>
    rcases head with ⟨j,u⟩
    by_cases hp : paired i j
    · simp [runLevel, levelHead, hp, eval, eval_bind]
    · simp only [runLevel, levelHead, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;>
        simp [hd, eval, eval_bind]

#print axioms runLevel_head
end AspisRefine.Merkle
end
