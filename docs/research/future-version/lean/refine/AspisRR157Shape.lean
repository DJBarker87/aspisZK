import AspisRR157Published

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open Round89 (cellCount)
open Round155 (proofInput)
attribute [local instance] Classical.propDecidable

theorem rootOf_joint (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public) :
    rootOf n (jointRun base n H x) = indexedValue base H n 0 := by
  rw [rootOf,joint_marker]

theorem source_eval (base : Leaf) (n : Nat) (seed : Fin 1) (H : Bytes → State)
    (x : Public) (pub : Round84.SourcePublic x) (h : History) :
    eval H (publishedCodeAt base n seed x h) =
      (jointLog base n H x,
       Round47.replay x h {jointRun base n H x with
         result := some (proofInput x (indexedValue base H n 0))}) := by
  rw [published_eval]
  simp only [codeAt,jointCode,if_pos pub,joint_eval]
  rw [publish_replay,rootOf_joint]

theorem published_fields (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    let call := (eval H (publishedCode base 0 x h)).2
    call.reply = some (proofInput x (rootOf 18 (eval H (code base 0 x h)).2.privateRun)) ∧
    (call.reply.getD (proofInput x (fun _ => 0))).statement = x ∧
    (call.reply.getD (proofInput x (fun _ => 0))).stored = [] := by
  simp only [publishedCode,published_eval,publish,Option.getD_some,proofInput]
  trivial

/-- Both saved positions and both counted openings occur in the returned run.
The build, root and labels remain functions of the oracle. -/
theorem joint_saved (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (h : History)
    (agree : TableAgrees K h.table) (j : Nat) (l : Leaf)
    (mem : (j,l) ∈ (indexedBuild base K (indexedValue base K n 0) n 0 0).leaves) :
    Round49.Saved (jointRun base n K x) .C1 l := by
  have valid := indexed_valid base K (indexedValue base K n 0) x h (indexedRun base K n) agree
    (by rw [indexed_run_reads]; exact indexed_log_consistent base K n 0) n 0 0 [] _ rfl rfl
  obtain ⟨_,_,v,p,c,o,hit,_⟩ := Round50.covered_leaf_receipt x h _ base.instanceId .C1 _ _ 0 j l valid mem
  refine ⟨v,p,c,o,?_⟩
  exact List.mem_append_left _ (List.mem_of_getElem? hit)

theorem source_shape (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public)
    (pub : Round84.SourcePublic x) (h : History) (agree : TableAgrees H h.table) :
    let call := (eval H (publishedCodeAt base n 0 x h)).2
    let root := indexedValue base H n 0
    let l := indexedLeaf base 0 (H (indexedAddress base 0)) root
    let m := indexedLeaf base 1 (H (indexedAddress base 1)) root
    call.reply = some (proofInput x root) ∧
    call.privateRun.eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
      (indexedBuild base H root n 0 0).event root) ∧
    Round49.Saved call.privateRun .C1 l ∧
    Round71.openings call.privateRun = [l,m] ∧
    call.log = jointLog base n H x := by
  intro call root l m
  have logged := joint_replay_log base n x pub h H
  rw [complete_agrees H h.table agree] at logged
  simp only [jointCode,if_pos pub,joint_eval] at logged
  have save := joint_saved base H n x h agree 0 l (indexed_first base H root n)
  have marker := joint_marker base n H x
  have opens := joint_openings base n H x
  dsimp only [call]
  rw [source_eval base n 0 H x pub h]
  exact ⟨rfl,marker,save,opens,logged⟩

#print axioms joint_saved
#print axioms rootOf_joint
#print axioms source_eval
#print axioms published_fields
#print axioms source_shape
end AspisRR.Round157
end
