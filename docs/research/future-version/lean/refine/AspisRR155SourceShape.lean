import AspisRR155Published

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem rootOf_joint (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public) :
    rootOf n (Round89.jointRun base n H x) = Round89.uniformValue base H n := by
  rw [rootOf,Round89.joint_marker]

theorem source_eval (base : Leaf) (n : Nat) (seed : Fin 1) (H : Bytes → State)
    (x : Public) (pub : Round84.SourcePublic x) (h : History) :
    eval H (publishedCodeAt base n seed x h) =
      (Round89.jointLog base n H x,
       Round47.replay x h {Round89.jointRun base n H x with
         result := some (proofInput x (Round89.uniformValue base H n))}) := by
  rw [published_eval]
  simp only [codeAt,Round89.jointCode,if_pos pub,Round89.joint_eval]
  rw [publish_replay,rootOf_joint]

theorem published_fields (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    let call := (eval H (publishedCode base 0 x h)).2
    call.reply = some (proofInput x (rootOf 18 (eval H (code base 0 x h)).2.privateRun)) ∧
    call.reply.getD (proofInput x (fun _ => 0)) |>.statement = x ∧
    call.reply.getD (proofInput x (fun _ => 0)) |>.stored = [] := by
  simp only [publishedCode,published_eval,publish,Option.getD_some,proofInput]
  exact ⟨rfl,rfl,rfl⟩

/-- Both saved positions and both counted openings occur in the returned run.
The build, root and labels remain functions of the oracle. -/
theorem source_shape (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public)
    (pub : Round84.SourcePublic x) (h : History) (agree : TableAgrees H h.table) :
    let call := (eval H (publishedCodeAt base n 0 x h)).2
    let root := Round89.uniformValue base H n
    let l := Round89.uniformLeaf base 0 (H (Round89.uniformAddress base)) root
    let m := Round89.uniformLeaf base 1 (H (Round89.uniformAddress base)) root
    call.reply = some (proofInput x root) ∧
    call.privateRun.eventAt (Round89.cellCount n) = some (.treeBuilt base.instanceId .C1 n
      (Round89.uniformBuild base H root n 0 0).event root) ∧
    Round49.Saved call.privateRun .C1 l ∧
    Round71.openings call.privateRun = [l,m] ∧
    call.log = Round89.jointLog base n H x := by
  intro call root l m
  have logged := Round89.joint_replay_log base n x pub h H
  rw [complete_agrees H h.table agree] at logged
  simp only [Round89.jointCode,if_pos pub,Round89.joint_eval] at logged
  have save := Round89.joint_saved base H n x h agree 0 l (Round89.uniform_first base H root n)
  have marker := Round89.joint_marker base n H x
  have opens := joint_openings base n H x
  dsimp only [call]
  rw [source_eval base n 0 H x pub h]
  exact ⟨rfl,marker,save,opens,logged⟩

#print axioms rootOf_joint
#print axioms source_eval
#print axioms published_fields
#print axioms source_shape
end AspisRR.Round155
end
