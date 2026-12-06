import AspisRRKSC2Level
import AspisRRKS17Collision
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8PairedCommitment AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder AspisR1.OraclePortFrozen2Resource
open AspisOneTx AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable
theorem inPlace_bound_node (node : Node) (n : Nat) (H : Bytes → State) (root : State) (live : Live) (nodes : Bytes)
    (nonempty : live ≠ []) :
    (eval H (inPlace node n root live nodes)).1.length + 1 ≤ live.length + nodes.length / 32 := by
  have positive : 0 < live.length := List.length_pos_iff.mpr nonempty
  unfold AspisRR.RoundKS14.inPlace
  split
  · have bound := levels_node node H 18 live nodes
    have one : 1 ≤ potential (eval H (AspisRR.RoundKS14.levels node 18 live nodes)).2 := le_max_left _ _
    simp only [eval_bind,eval,List.append_nil]
    omega
  · simp only [eval,List.length_nil]; omega

theorem tail_bound_node (node : Node) (n cap start : Nat) (H : Bytes → State) (p : Parsed) (kind : Nat)
    (live : Live) (cap_pos : 0 < cap) :
    (eval H (tail node n cap start p kind live)).1.length + 1 ≤ live.length + cap := by
  unfold AspisRR.RoundKS14.tail
  dsimp only
  split
  · rename_i formed
    have nonempty : live ≠ [] := by
      intro empty
      apply formed.1
      simp only [empty,List.map_nil]
    split
    · have bound := inPlace_bound_node node n H (committedRoot p kind) live
        ((slice p.wire start (32*cap)).take (32*nodeCount 18 (live.map Prod.fst))) nonempty
      have len : ((slice p.wire start (32*cap)).take
          (32*nodeCount 18 (live.map Prod.fst))).length / 32 ≤ cap := by
        rw [List.length_take]; omega
      omega
    · simp only [eval,List.length_nil]; omega
  · simp only [eval,List.length_nil]; omega

/-- Generic slot bound: leaves plus capacity, minus one. -/
theorem merged_bound_node (node : Node) (n cap start : Nat) (ps : List Nat) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (cap_pos : 0 < cap) :
    (eval H (bind (hashLeaves p q kind ps []) (fun out => match out with | none => .done false | some live => tail node n cap start p kind live))).1.length + 1 ≤ 2*ps.length + cap := by
  have bound := leaves_bound H p q kind ps []
  simp only [eval_bind,List.length_append]
  cases out : (eval H (hashLeaves p q kind ps [])).2 with
  | none => simp only [eval,List.length_nil]; omega
  | some live =>
    have tb := tail_bound_node node n cap start H p kind live cap_pos
    simp only [out,leafWeight,List.length_nil,Nat.add_zero] at bound
    simp only
    omega


#print axioms inPlace_bound_node
#print axioms tail_bound_node
#print axioms merged_bound_node
end AspisRR.RoundKSC2
end
