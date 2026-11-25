import AspisRR328Coordinate

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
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

open AspisRR.Round327

/-- Each canonical call block retains the exact ordered suffix after that call. -/
theorem blocksAt_call_after {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (pre post : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (split : blocksAt sample code nc pc D d H C j h = pre ++ KBlk.call S CL v :: post) :
    v.after = post.flatMap KBlk.log := by
  induction C generalizing j h pre with
  | stop => simp [blocksAt] at split
  | ask a f ih =>
    cases pre with
    | nil => simp [blocksAt] at split
    | cons b pre =>
      simp only [blocksAt,List.cons_append,List.cons.injEq] at split
      exact ih (H a) j _ pre split.2
  | call f ih =>
    cases pre with
    | nil =>
      simp only [blocksAt,List.nil_append,List.cons.injEq,KBlk.call.injEq] at split
      obtain ⟨⟨_,_,hv⟩,ht⟩ := split
      rw [← hv]
      exact congrArg (List.flatMap KBlk.log) ht
    | cons b pre =>
      simp only [blocksAt,List.cons_append,List.cons.injEq] at split
      exact ih _ (j+1) _ pre split.2
  | submit P f ih =>
    cases pre with
    | nil => simp [blocksAt] at split
    | cons b pre =>
      simp only [blocksAt,List.cons_append,List.cons.injEq] at split
      exact ih _ j _ pre split.2

/-- A preceding call's entire shared log is a prefix of this submission's log.
Earlier verifier passes remain in this equality in their actual order. -/
theorem submission_shared_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ pre.flatMap KBlk.vis) :
    ∃ tail, (submissionObservation pre L V inp ok).1 =
      Round321.sharedLog node v.publicInput v.history v.call.privateRun ++ tail := by
  obtain ⟨b,bmem,vmem⟩ := List.mem_flatMap.mp member
  cases b with
  | adv A => cases vmem
  | sub A x verdict B => cases vmem
  | call S CL w =>
    have eq : v = w := List.mem_singleton.mp vmem
    subst w
    obtain ⟨before,between,preEq⟩ := List.append_of_mem bmem
    have fullSplit : blocks node tape C D d H = before ++ KBlk.call S CL v ::
        (between ++ KBlk.sub L inp ok V :: post) := by
      simpa only [preEq,List.append_assoc,List.cons_append] using split
    have suffix := blocksAt_call_after (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial
      before (between ++ KBlk.sub L inp ok V :: post) S CL v fullSplit
    have vm := submission_call_member node tape C D d H pre post L V inp ok split v member
    have actual := genNK_visit_decomposition node tape C D d H v vm
    have replay := genNK_visit_replay node tape C D d H v vm
    have logs := congrArg (fun c : JointCall SRun => c.log) replay
    simp only [Round320.replay,Round321.execute_eq_raw] at logs
    have whole : (run H (genNK node tape C D d)).1 =
        (submissionObservation pre L V inp ok).1 ++ post.flatMap KBlk.log := by
      rw [(blocks_run node tape C D d H).1,split]
      simp only [submissionObservation,List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc]
    rw [whole,suffix,logs] at actual
    simp only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] at actual
    refine ⟨between.flatMap KBlk.log ++ L ++ V,?_⟩
    apply List.append_cancel_right (bs := post.flatMap KBlk.log)
    simpa only [Round321.sharedLog,List.append_assoc] using actual

/-- Every authenticated commit of a retained call supplies the existing LeafRead
predicate at this submission boundary, without a read witness premise. -/
theorem submission_leaf_read (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ pre.flatMap KBlk.vis)
    (event : Nat) (t : Tree) (l : Leaf) (fallback : State) (pole commit : Bool)
    (origin : State × List Bytes)
    (atEvent : v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin))
    (received : Round321.receivedAt node v.publicInput v.history v.call.privateRun
      event l.address fallback = l.label) :
    Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l := by
  have coordinate := commit_coordinate node v.publicInput v.history v.call.privateRun
    event t l fallback pole commit origin atEvent received
  obtain ⟨tail,logPrefix⟩ := submission_shared_prefix node tape C D d H pre post L V inp ok split v member
  refine ⟨fallback,pole,commit,origin,atEvent,received,?_⟩
  change (submissionObservation pre L V inp ok).1[Semantics.readOffset node v event]? = _
  change (Round321.sharedLog node v.publicInput v.history v.call.privateRun)[Semantics.readOffset node v event]? = _ at coordinate
  rw [logPrefix,List.getElem?_append_left (List.getElem?_eq_some_iff.mp coordinate).1]
  exact coordinate

#print axioms blocksAt_call_after
#print axioms submission_shared_prefix
#print axioms submission_leaf_read
end AspisRR.Round328
end
