import AspisMerkleLevelLoop
import AspisMerkleCounting

/-! Existing-model output depends only on the counted sibling-byte prefix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OracleDecisionMultiTree AspisR1.BinMerkle32Path
attribute [local instance] Classical.propDecidable

def levelBytes (fuel : Nat) (live : Live) : Nat :=
  32 * (countLevel fuel (live.map Prod.fst)).2

def levelOutput (H : Oracle) (fuel : Nat) (live : Live) (nodes : Bytes) : Option Live :=
  ((eval H (runLevel fuel live nodes)).2).map Prod.fst

def suppliedSibling (i : Nat) : Live → Prop
  | [] => True
  | (j,_)::_ => ¬ paired i j

theorem levelBytes_supplied (fuel i : Nat) (v : State) (rest : Live)
    (supplied : suppliedSibling i rest) :
    levelBytes (fuel+1) ((i,v)::rest) = 32 + levelBytes fuel rest := by
  cases rest with
  | nil => simp [levelBytes, countLevel]
  | cons head tail =>
    rcases head with ⟨j,u⟩
    have hp : ¬ paired i j := supplied
    simp [levelBytes, countLevel, hp, Nat.mul_add, Nat.add_comm]

theorem levelBytes_paired (fuel i j : Nat) (v u : State) (rest : Live) (both : paired i j) :
    levelBytes (fuel+1) ((i,v)::(j,u)::rest) = levelBytes fuel rest := by
  simp [levelBytes, countLevel, both]

theorem levelOutput_supplied (fuel i : Nat) (H : Oracle) (v : State) (rest : Live)
    (nodes : Bytes) (supplied : suppliedSibling i rest) :
    levelOutput H (fuel+1) ((i,v)::rest) nodes =
      match AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) with
      | none => none
      | some sibling => (levelOutput H fuel rest (nodes.drop 32)).map
          (fun out => (i/2,H (nodeInput
            (if i%2 = 0 then children v sibling else children sibling v)))::out) := by
  cases rest with
  | nil =>
    simp only [levelOutput, runLevel, Bool.false_eq_true, ↓reduceIte]
    cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;>
      simp [hd, eval, eval_bind, Option.map_map, Function.comp_def]
  | cons head tail =>
    rcases head with ⟨j,u⟩
    have hp : ¬ paired i j := supplied
    simp only [levelOutput, runLevel, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;>
      simp [hd, eval, eval_bind, Option.map_map, Function.comp_def]

theorem levelOutput_paired (fuel i j : Nat) (H : Oracle) (v u : State) (rest : Live)
    (nodes : Bytes) (both : paired i j) :
    levelOutput H (fuel+1) ((i,v)::(j,u)::rest) nodes =
      (levelOutput H fuel rest nodes).map (fun out => (i/2,H (nodeInput (children v u)))::out) := by
  simp [levelOutput, runLevel, both, eval, eval_bind, Option.map_map, Function.comp_def]

theorem levelOutput_take (fuel : Nat) (H : Oracle) (live : Live) (nodes : Bytes) :
    levelOutput H fuel live (nodes.take (levelBytes fuel live)) = levelOutput H fuel live nodes := by
  induction fuel generalizing live nodes with
  | zero => simp [levelBytes, countLevel, levelOutput, runLevel, eval]
  | succ fuel ih =>
    cases live with
    | nil => simp [levelBytes, levelOutput, eval]
    | cons head rest =>
      rcases head with ⟨i,v⟩
      by_cases supplied : suppliedSibling i rest
      · rw [levelBytes_supplied fuel i v rest supplied,
          levelOutput_supplied fuel i H v rest _ supplied,
          levelOutput_supplied fuel i H v rest _ supplied]
        have first : (nodes.take (32+levelBytes fuel rest)).take 32 = nodes.take 32 := by
          simp [List.take_take, Nat.min_eq_left (by omega : 32 ≤ 32+levelBytes fuel rest)]
        have tail : (nodes.take (32+levelBytes fuel rest)).drop 32 =
            (nodes.drop 32).take (levelBytes fuel rest) := by
          simp [List.drop_take]
        rw [first,tail,ih rest (nodes.drop 32)]
      · cases rest with
        | nil => simp [suppliedSibling] at supplied
        | cons head rest =>
          rcases head with ⟨j,u⟩
          have both : paired i j := by simpa [suppliedSibling] using supplied
          rw [levelBytes_paired fuel i j v u rest both,
            levelOutput_paired fuel i j H v u rest _ both,
            levelOutput_paired fuel i j H v u rest _ both,
            ih rest nodes]

#print axioms levelBytes_supplied
#print axioms levelBytes_paired
#print axioms levelOutput_supplied
#print axioms levelOutput_paired
#print axioms levelOutput_take
end AspisRefine.Merkle
end
