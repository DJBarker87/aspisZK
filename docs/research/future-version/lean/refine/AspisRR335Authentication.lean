import AspisRR335Chronology
import AspisRR328Authentication

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round335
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

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open AspisRR.Round331

open AspisRR.Round334

open AspisRR.Round321 AspisRR.Round323
open Round50 (TreeBuild RecordedInputs)
open AspisR1.BinMerkle32Path

/-- A retained call at a submission cut is an actual call in the whole run. -/
theorem campaign_submission_call_member (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ (submissionObservation pre L V inp ok).2.2.2) :
    v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2 := by
  rw [(blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).2.1,split]
  simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
  exact List.mem_append_left _ member

/-- Code-level well-formedness is inherited by each actual call. -/
theorem campaign_visit_wellformed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2) :
    WellFormedCommit node v.publicInput v.history v.call.privateRun ∧
      Round321.WellFormedTree node v.publicInput v.history v.call.privateRun := by
  obtain ⟨agree,codeEq,_⟩ := campaign_visit_data node tape sample nc pc D d C H v member
  have wf := (callN_classified node width head tape).1.1.1.1 0 v.publicInput v.history H
  rw [complete_agrees H v.history.table agree,← codeEq] at wf
  exact wf

/-- The shared source log is a prefix of the full sampler-generic campaign. -/
theorem campaign_visit_shared_log (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2) :
    ∃ tail, (run H (campaign sample (callCodeN node tape) nc pc D d C)).1 =
      Round321.sharedLog node v.publicInput v.history v.call.privateRun ++ tail := by
  have rep := (campaign_visit_data node tape sample nc pc D d C H v member).2.2
  have lg := congrArg (fun c : JointCall SRun => c.log) rep
  simp only [Round320.replay,execute_eq_raw] at lg
  refine ⟨v.after,?_⟩
  rw [campaign_visit_decomposition _ sample (callCodeN node tape) (callN_provider node tape)
    nc pc D d C H v member,lg]
  rfl

/-- Actual read shapes retain source heights under an arbitrary sampler. -/
theorem campaign_visit_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2)
    (i : Nat) (a : Bytes) (w : State) (read : v.call.log[i]? = some (a,w)) :
    ∃! kind, ReadOfKind node v.publicInput v.history v.call v.call.log i a w kind := by
  obtain ⟨agree,hc,_⟩ := campaign_visit_data node tape sample nc pc D d C H v member
  rw [hc,call_log_eq node tape 0 v.publicInput v.history H agree] at read ⊢
  have good := published_reads_classified node width head (Round196.saltsN tape v.history)
    (Round196.baseN v.history.replies.length) 0 v.publicInput v.history H i a w
  rw [complete_agrees H v.history.table agree] at good
  exact good read

/-- An accepted-height path turns a reused received root into a completed-tree root. -/
theorem campaign_received_completed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))))
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (tag : Fin 256) (packed salt : Bytes) (slot : Nat)
    (path : Path (BinMultiproof.slots 18 slot))
    (recorded : RecordedInputs H (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1
      (fullTrace node H path (BinMerkle32Leaf.leafInput tag packed salt)))
    (fold : RoundKS28.fold (childrenNode node) path
      (H (BinMerkle32Leaf.leafInput tag packed salt)) H = root) :
    Round54.BuiltRoot v.call.privateRun root := by
  let view := eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))
  have consistent : ∀ q ∈ view.1, q.2 = H q.1 := FS.eval_consistent H _
  obtain ⟨tail,shared⟩ := campaign_visit_shared_log node tape sample nc pc C D d H v member
  have included : ∀ q ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      q ∈ view.1 := by
    intro q hq
    change q ∈ (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1
    rw [← congrArg Prod.fst (run_projection H (campaign sample (callCodeN node tape) nc pc D d C))]
    change q ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).1
    rw [shared]
    exact List.mem_append_left _ hq
  obtain ⟨address,read⟩ := campaign_drawn_read node tape sample nc pc D d C H v member root drawn
  have actual : (address,root) ∈ view.1 := by
    change (address,root) ∈ (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1
    rw [← congrArg Prod.fst (run_projection H (campaign sample (callCodeN node tape) nc pc D d C))]
    change (address,root) ∈ (run H (campaign sample (callCodeN node tape) nc pc D d C)).1
    rw [campaign_visit_decomposition _ sample (callCodeN node tape) (callN_provider node tape) nc pc D d C H v member]
    exact List.mem_append_left _ (List.mem_append_right _ read)
  have answer : root = H address := consistent _ actual
  obtain ⟨children,topRead,topValue⟩ := path_root_read node H view.1 path
    (H (BinMerkle32Leaf.leafInput tag packed salt)) (by simp [BinMultiproof.slots_length])
    (fun a ha => recorded a (List.mem_cons_of_mem _ ha))
  have topRoot : H (childrenNode node children) = root := topValue.symm.trans fold
  have same : address = childrenNode node children := by
    rcases Round50.recorded_equal_or_collision iv Q H view consistent budget address
      (childrenNode node children) (by simpa only [answer] using actual) topRead
      (answer.symm.trans topRoot.symm) with eq | bad
    · exact eq
    · exact False.elim (clean bad)
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp read
  obtain ⟨kind,classified,_⟩ := campaign_visit_reads_classified node width head tape sample nc pc C D d H v member i address root hit
  have nodeFrame : Round321.Frame node v.publicInput .node address := by
    rw [same]
    exact .node (children 0) (children 1)
  have kindEq := frame_kind_unique node width head v.publicInput kind .node address classified.1.1 nodeFrame
  subst kind
  obtain ⟨j,id,t,level,index,le,re,left,right,fallback,pole,commit,origin,event,addr,received⟩ := classified.1.2
  have wf := (campaign_visit_wellformed node width head tape sample nc pc C D d H v member).2
  obtain ⟨height,b,done,broot,rootEq,valid,prior,marker,nodeMem⟩ :=
    wf.2.1 j id t level index le re left right fallback pole commit origin event
  have heightEq : height = 18 := (classified.2 done id t height b.event broot marker).trans (Round89.height_eq t)
  have checked := node_checked_height node head injective iv Q H view consistent budget clean
    v.publicInput v.history v.call.privateRun included b 0 id t broot 0 valid
    (NodeReceipt.mk 0 j id t level index left right) nodeMem tag packed salt path recorded
    (by simpa only [nodeAddress,addr] using fold.trans answer)
  have topHeight : level+1 = height := by simpa only [BinMultiproof.slots_length] using checked.trans heightEq.symm
  have top := nodes_top node H v.publicInput v.history v.call.privateRun
    (fun q hq => consistent q (included q hq)) b 0 id t broot 0 valid
    (NodeReceipt.mk 0 j id t level index left right) nodeMem topHeight
  have rootSame : broot = root := rootEq.symm.trans (top.1.trans (by simpa only [nodeAddress,addr] using answer.symm))
  exact ⟨done,id,t,height,b.event,by simpa only [rootSame] using marker⟩

/-- A preceding call's entire shared log is a prefix of this submission's log.
Earlier verifier passes remain in this equality in their actual order. -/
theorem campaign_submission_shared_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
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
    have fullSplit : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = before ++ KBlk.call S CL v ::
        (between ++ KBlk.sub L inp ok V :: post) := by
      simpa only [preEq,List.append_assoc,List.cons_append] using split
    have suffix := Round328.blocksAt_call_after (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial
      before (between ++ KBlk.sub L inp ok V :: post) S CL v fullSplit
    have vm := campaign_submission_call_member node tape sample nc pc C D d H pre post L V inp ok split v member
    have actual := campaign_visit_decomposition _ sample (callCodeN node tape) (callN_provider node tape) nc pc D d C H v vm
    have replay := (campaign_visit_data node tape sample nc pc D d C H v vm).2.2
    have logs := congrArg (fun c : JointCall SRun => c.log) replay
    simp only [Round320.replay,Round321.execute_eq_raw] at logs
    have whole : (run H (campaign sample (callCodeN node tape) nc pc D d C)).1 =
        (submissionObservation pre L V inp ok).1 ++ post.flatMap KBlk.log := by
      rw [(blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).1,split]
      simp only [submissionObservation,List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc]
    rw [whole,suffix,logs] at actual
    simp only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] at actual
    refine ⟨between.flatMap KBlk.log ++ L ++ V,?_⟩
    apply List.append_cancel_right (bs := post.flatMap KBlk.log)
    simpa only [Round321.sharedLog,List.append_assoc] using actual

/-- Every authenticated commit of a retained call supplies the existing LeafRead
predicate at this submission boundary, without a read witness premise. -/
theorem campaign_submission_leaf_read (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (v : Invocation SRun) (member : v ∈ pre.flatMap KBlk.vis)
    (event : Nat) (t : Tree) (l : Leaf) (fallback : State) (pole commit : Bool)
    (origin : State × List Bytes)
    (atEvent : v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin))
    (received : Round321.receivedAt node v.publicInput v.history v.call.privateRun
      event l.address fallback = l.label) :
    Semantics.LeafRead node (submissionObservation pre L V inp ok) v event t l := by
  have coordinate := Round328.commit_coordinate node v.publicInput v.history v.call.privateRun
    event t l fallback pole commit origin atEvent received
  obtain ⟨tail,logPrefix⟩ := campaign_submission_shared_prefix node tape sample nc pc C D d H pre post L V inp ok split v member
  refine ⟨fallback,pole,commit,origin,atEvent,received,?_⟩
  change (submissionObservation pre L V inp ok).1[Semantics.readOffset node v event]? = _
  change (Round321.sharedLog node v.publicInput v.history v.call.privateRun)[Semantics.readOffset node v event]? = _ at coordinate
  rw [logPrefix,List.getElem?_append_left (List.getElem?_eq_some_iff.mp coordinate).1]
  exact coordinate

/-- Consistency at an indexed boundary is inherited from the actual oracle execution. -/
theorem campaign_submission_consistent (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post) :
    ∀ av ∈ (submissionObservation pre L V inp ok).1, av.2 = H av.1 := by
  intro av member
  apply FS.eval_consistent H (erase (campaign sample (callCodeN node tape) nc pc D d C)) av
  rw [← congrArg Prod.fst (run_projection H (campaign sample (callCodeN node tape) nc pc D d C)),
    (blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).1,split]
  change av ∈ pre.flatMap KBlk.log ++ L ++ V at member
  simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] using
    (List.mem_append_left (post.flatMap KBlk.log) member)

/-- The prefix read budget is inherited from the complete interleaved log. -/
theorem campaign_submission_read_budget (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1 ≤ Q) :
    firstReads emptyTable (submissionObservation pre L V inp ok).1 ≤ Q := by
  have bound := TraceAppend.firstReads_le_append emptyTable
    (submissionObservation pre L V inp ok).1 (post.flatMap KBlk.log)
  apply bound.trans
  have full := congrArg Prod.fst (run_projection H (campaign sample (callCodeN node tape) nc pc D d C))
  rw [(blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).1,split] at full
  rw [← full] at budget
  simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc,
    submissionObservation] using budget

/-- Prefix collisions are covered by the same full-log event used by authentication. -/
theorem campaign_submission_collision_full (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (hit : Semantics.Collision iv Q (submissionObservation pre L V inp ok)) :
    BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))) := by
  change hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
    (pre.flatMap KBlk.log ++ L ++ V) at hit
  change hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
    (eval H (erase (campaign sample (callCodeN node tape) nc pc D d C))).1
  rw [← congrArg Prod.fst (run_projection H (campaign sample (callCodeN node tape) nc pc D d C)),
    (blocksAt_run sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial [] [] 0 []).1,split]
  simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] using
    (TraceAppend.hitsBad_of_prefix _ emptyTable
      (pre.flatMap KBlk.log ++ L ++ V) (post.flatMap KBlk.log) hit)

/-- Acceptance supplies every owning-read witness on the actual candidate's
completed instance. No LeafRead, owner, root, address or position premise is retained. -/
theorem campaign_candidate_reads (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN node tape) nc pc D (RoundKS14.decision (childrenNode node)) H C 0 Round168.Fixed.initial =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (campaign sample (callCodeN node tape) nc pc D (RoundKS14.decision (childrenNode node)) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample (callCodeN node tape) nc pc D (RoundKS14.decision (childrenNode node)) C))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ event l,
      Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l ∧
      l.instanceId = id ∧ l.root = committedRoot p kind ∧
      l.position = index q kind pos.val ∧ l.address = leaf p kind pos.val := by
  let z := submissionObservation pre L V inp true
  let J := Semantics.oracle z
  obtain ⟨P,replayed,inputEq,parsed,query⟩ :=
    selected_candidate_prefix node sample (callCodeN node tape) nc pc C D H pre post L V inp split p q kind j v candidate
  obtain ⟨p',q',parsed',query',paths⟩ := Round323.accepted_paths node D P J (by rw [replayed])
  have samep : p' = p := Option.some.inj (parsed'.symm.trans parsed)
  have sameq : q' = q := Option.some.inj (query'.symm.trans query)
  subst p'
  subst q'
  have vm := campaign_submission_call_member node tape sample nc pc C D _ H pre post L V inp true split v
    (List.mem_of_getElem? candidate.2.2.2.1)
  have wf := (campaign_visit_wellformed node width head tape sample nc pc C D _ H v vm).2
  obtain ⟨done,height,rootEvent,marker⟩ := built
  obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  obtain ⟨tail,shared⟩ := campaign_submission_shared_prefix node tape sample nc pc C D _ H pre post L V inp true split
    v (List.mem_of_getElem? candidate.2.2.2.1)
  have included : ∀ av ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      av ∈ z.1 := by
    intro av member
    rw [shared]
    exact List.mem_append_left _ member
  have consistent : ∀ av ∈ z.1, av.2 = J av.1 := by
    intro av member
    have actual := campaign_submission_consistent node tape sample nc pc C D _ H pre post L V inp true split
    have same := OracleProgramReplay.oracleOf_eq H z.1 actual av.1
      (List.mem_map.mpr ⟨av,member,rfl⟩)
    exact (actual av member).trans same.symm
  have localBudget := campaign_submission_read_budget node tape sample nc pc C D _ H pre post L V inp true split Q budget
  have localClean : ¬ BinCombinedMerkleCollision.Coll iv Q (z.1,()) := by
    intro hit
    exact clean (campaign_submission_collision_full node tape sample nc pc C D _ H pre post L V inp true split iv Q hit)
  intro pos
  obtain ⟨path,fold,recorded⟩ := paths kind candidate.2.2.1 pos.val pos.isLt
  have fields := AspisOneTx.leaf_fields_summed inp.stored p
    (by simpa only [inputEq] using (parsedS _ _ p parsed).1) kind pos.val candidate.2.2.1 pos.isLt
  rw [fields.1,replayed] at recorded
  rw [fields.1] at fold
  rcases build_leaf_alignment node head injective iv Q J (z.1,()) consistent localBudget
      v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
      b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos.val) (salt p kind pos.val)
      path recorded (fold.trans rootEq.symm) with good | bad
  · obtain ⟨_,event,l,member,position,address⟩ := good
    have bound : index q kind pos.val < 2^18 := by
      have hq := (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).isLt
      change (if kind = 2 then (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val / 4
        else (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
      split <;> omega
    rw [Round55.position_index 18 _ bound] at position
    obtain ⟨owner,root,fallback,pole,commit,origin,atEvent,received⟩ :=
      Round321.covered_leaf_receipt node v.publicInput v.history v.call.privateRun
        id t (committedRoot p kind) b 0 event l valid member
    exact ⟨event,l,campaign_submission_leaf_read node tape sample nc pc C D _ H pre post L V inp true split v
      (List.mem_of_getElem? candidate.2.2.2.1) event t l fallback pole commit origin atEvent received,
      owner,root,position,address.trans fields.1.symm⟩
  · exact False.elim (localClean bad)


#print axioms campaign_submission_call_member
#print axioms campaign_visit_wellformed
#print axioms campaign_visit_shared_log
#print axioms campaign_visit_reads_classified
#print axioms campaign_received_completed
#print axioms campaign_submission_shared_prefix
#print axioms campaign_submission_leaf_read
#print axioms campaign_submission_consistent
#print axioms campaign_submission_read_budget
#print axioms campaign_submission_collision_full
#print axioms campaign_candidate_reads
end AspisRR.Round335
end
