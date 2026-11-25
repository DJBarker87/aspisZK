import AspisRR327Visible

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round327
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

/-- A retained call at a submission cut is an actual call in the whole run. -/
theorem submission_call_member (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ (submissionObservation pre L V inp ok).2.2.2) :
    v ∈ (run H (genNK node tape C D d)).2.2.2 := by
  rw [(blocks_run node tape C D d H).2.1,split]
  simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
  exact List.mem_append_left _ member

/-- Actual calls inherit structured saving from the concrete honest code. -/
theorem genNK_visit_structured (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun := by
  obtain ⟨seed,code⟩ := genNK_visit_code node tape C D d H v member
  have structured := (callN_classified node width head tape).1.1.2 seed v.publicInput v.history H
  rw [complete_agrees H v.history.table (genNK_visit_agree node tape C D d H v member)] at structured
  rwa [code]

/-- Equal known labels identify the owning leaf's position, using exactly the
already charged full-log collision and duplicate-save events. The visible
annotation's address is not presumed to be the saving leaf's address. -/
theorem known_label_position (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d))))
    (noDuplicate : ¬ Round67.DuplicateHonestLeaf (submissionObservation pre L V inp ok))
    (j : Nat) (v : Invocation SRun) (atCall : (pre.flatMap KBlk.vis)[j]? = some v)
    (event : Nat) (t : Tree) (l : Leaf)
    (read : Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l)
    (known : Semantics.KnownLabel node (pre.flatMap KBlk.vis) l.instanceId l.label) :
    ∃ a w m, a < (pre.flatMap KBlk.vis).length ∧ (pre.flatMap KBlk.vis)[a]? = some w ∧
      Semantics.Visible node w m ∧ m.instanceId = l.instanceId ∧ m.position = l.position := by
  let z := submissionObservation pre L V inp ok
  let T := genNK node tape C D d
  obtain ⟨a,w,m,bound,hit,visible,mi,ml⟩ := known
  have wm : w ∈ (run H T).2.2.2 := submission_call_member node tape C D d H
    pre post L V inp ok split w (List.mem_of_getElem? hit)
  obtain ⟨u,s,saved,si,sp,sl⟩ := visible_save node w m
    (genNK_visit_structured node width head tape C D d H w wm) visible
  obtain ⟨tail,shared⟩ := genNK_visit_shared_log node tape C D d H w wm
  have sLogged : (s.address,s.label) ∈ (eval H (erase T)).1 := by
    rw [← congrArg Prod.fst (run_projection H T)]
    change (s.address,s.label) ∈ (run H T).1
    rw [shared]
    exact List.mem_append_left _ (saved_logged node w.publicInput w.history w.call.privateRun
      (genNK_visit_wellformed node width head tape C D d H w wm).2 u s saved)
  have lLogged : (l.address,l.label) ∈ (eval H (erase T)).1 := by
    have logged := List.mem_of_getElem? read.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    obtain ⟨P,actual⟩ := submission_prefix_prover node tape C D d H pre post L V inp ok split
    have prefix : (eval H (erase T)).1 = z.1 ++ post.flatMap KBlk.log := by
      rw [← congrArg Prod.fst (run_projection H T),(blocks_run node tape C D d H).1,split]
      simp only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc]
      rfl
    rw [prefix]
    exact List.mem_append_left _ logged
  have consistent : ∀ av ∈ (eval H (erase T)).1, av.2 = H av.1 := FS.eval_consistent H _
  have sValue : s.label = H s.address := consistent _ sLogged
  have lValue : l.label = H l.address := consistent _ lLogged
  have equalAddress : s.address = l.address := by
    rcases Round50.recorded_equal_or_collision iv Q H (eval H (erase T)) consistent budget
      s.address l.address (by simpa only [sValue] using sLogged)
      (by simpa only [lValue] using lLogged)
      (sValue.symm.trans ((sl.trans ml).trans lValue)) with eq | collision
    · exact eq
    · exact False.elim (clean collision)
  have coordinates := Round67.saved_coordinates z u t s l noDuplicate
    ⟨w,List.mem_of_getElem? hit,saved⟩
    (leafRead_save node z j v event t l atCall read) equalAddress
  have positions : s.position = l.position := congrArg
    (fun c : CommitmentId × Tree × Nat => c.2.2) coordinates
  exact ⟨a,w,m,bound,hit,visible,mi,sp.symm.trans positions⟩

#print axioms submission_call_member
#print axioms genNK_visit_structured
#print axioms known_label_position
end AspisRR.Round327
end
