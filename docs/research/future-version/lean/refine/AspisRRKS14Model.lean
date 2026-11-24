import AspisRRKS9Layout
import AspisRRKS8Trace

/-! Parameterized merged-node programs. This is model infrastructure, not a campaign bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS14
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx AspisRR.RoundKS9
attribute [local instance] Classical.propDecidable

def oldNode (c : Fin 2 → State) : Bytes := BinMerkle32Path.nodeInput c

def level (node : (Fin 2 → State) → Bytes) : Nat → Live → Bytes → Program Bytes State (Option (Live × Bytes))
  | 0, _, nodes => .done (some ([],nodes))
  | _+1, [], nodes => .done (some ([],nodes))
  | fuel+1, (i,v)::rest, nodes =>
      let both := match rest with | (j,_)::_ => decide (paired i j) | [] => false
      if both then
        let right := (rest.head!).2
        .ask (node (children v right)) fun d =>
          bind (level node fuel (rest.drop 1) nodes) fun out =>
            .done (out.map fun x => ((i/2,d)::x.1,x.2))
      else match SemanticRecordCodec.decodeState (nodes.take 32) with
        | none => .done none
        | some sibling =>
          .ask (node (if i % 2 = 0 then children v sibling else children sibling v)) fun d =>
            bind (level node fuel rest (nodes.drop 32)) fun out =>
              .done (out.map fun x => ((i/2,d)::x.1,x.2))

theorem level_old : ∀ (fuel : Nat) (live : Live) (nodes : Bytes),
    level oldNode fuel live nodes = runLevel fuel live nodes := by
  intro fuel
  induction fuel with
  | zero => intro live nodes; rfl
  | succ fuel ih =>
    intro live nodes
    cases live with
    | nil => rfl
    | cons e rest =>
      obtain ⟨i,v⟩ := e
      simp only [level, runLevel, ih, oldNode]
      rfl

def levels (node : (Fin 2 → State) → Bytes) : Nat → Live → Bytes → Program Bytes State (Option (Live × Bytes))
  | 0, live, nodes => .done (some (live,nodes))
  | h+1, live, nodes => bind (level node live.length live nodes) fun out =>
      match out with
      | none => .done none
      | some (next,remaining) => levels node h next remaining

theorem levels_old : ∀ (h : Nat) (live : Live) (nodes : Bytes),
    levels oldNode h live nodes = runLevels h live nodes := by
  intro h
  induction h with
  | zero => intro live nodes; rfl
  | succ h ih => intro live nodes; simp only [levels, runLevels, level_old, ih] <;> rfl

theorem separated_nodeC : NodeTagSeparated (nodeC 0xFF) := nodeC_ff_separated

#print axioms level_old
#print axioms levels_old
#print axioms separated_nodeC
end AspisRR.RoundKS14
end
