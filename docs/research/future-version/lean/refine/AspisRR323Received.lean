import AspisRR323Node

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round323
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321 AspisRR.Round322
attribute [local instance] Classical.propDecidable


open Round50 (TreeBuild RecordedInputs)
open Round51 (position)
open AspisRefine.HonestMerkleTree (appendPath)



/-- A nonempty checked path ends with a recorded read of its root value. -/
theorem path_root_read (node : NodeAddress) (H : Bytes → State) (log : List (Bytes × State))
    {ss : List (Fin 2)} (p : Path ss) (v : State) (nonempty : 0 < ss.length)
    (recorded : RecordedInputs H log (RoundKS28.trace (childrenNode node) p v H)) :
    ∃ c : Children, (childrenNode node c,H (childrenNode node c)) ∈ log ∧
      RoundKS28.fold (childrenNode node) p v H = H (childrenNode node c) := by
  induction p generalizing v with
  | nil => simp at nonempty
  | @cons s ss siblings tail ih =>
    cases ss with
    | nil =>
      cases tail
      exact ⟨fillChild s siblings v,recorded _ List.mem_cons_self,rfl⟩
    | cons t ts =>
      apply ih (H (childrenNode node (fillChild s siblings v))) (by simp)
      intro a mem
      exact recorded a (List.mem_cons_of_mem _ mem)

/-- The roots observer reports received values of the actual call log. -/
theorem genNK_drawn_read (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    ∃ address, (address,root) ∈ v.call.log := by
  obtain ⟨pre,f,a,p,c,o,post,split,value⟩ :=
    received_query node v.publicInput ⟨v.history.table,[],[],[],false⟩
      v.call.privateRun.erase.events root drawn
  have logged := query_logged node v.publicInput v.history v.call.privateRun.erase.events
    pre post f a p c o split
  rw [← value] at logged
  have rep := genNK_visit_replay node tape C D d H v member
  have lg := congrArg (fun c : JointCall SRun => c.log) rep
  simp only [Round320.replay,execute_eq_raw] at lg
  refine ⟨Round320.frameAddress node v.publicInput f,?_⟩
  rw [lg]
  exact logged

/-- An accepted-height path turns a reused received root into a completed-tree root. -/
theorem genNK_received_completed (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D d))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d))))
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (tag : Fin 256) (packed salt : Bytes) (slot : Nat)
    (path : Path (BinMultiproof.slots 18 slot))
    (recorded : RecordedInputs H (eval H (erase (genNK node tape C D d))).1
      (fullTrace node H path (BinMerkle32Leaf.leafInput tag packed salt)))
    (fold : RoundKS28.fold (childrenNode node) path
      (H (BinMerkle32Leaf.leafInput tag packed salt)) H = root) :
    Round54.BuiltRoot v.call.privateRun root := by
  let view := eval H (erase (genNK node tape C D d))
  have consistent : ∀ q ∈ view.1, q.2 = H q.1 := FS.eval_consistent H _
  obtain ⟨tail,shared⟩ := genNK_visit_shared_log node tape C D d H v member
  have included : ∀ q ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      q ∈ view.1 := by
    intro q hq
    change q ∈ (eval H (erase (genNK node tape C D d))).1
    rw [← congrArg Prod.fst (run_projection H (genNK node tape C D d))]
    change q ∈ (run H (genNK node tape C D d)).1
    rw [shared]
    exact List.mem_append_left _ hq
  obtain ⟨address,read⟩ := genNK_drawn_read node tape C D d H v member root drawn
  have actual : (address,root) ∈ view.1 := by
    change (address,root) ∈ (eval H (erase (genNK node tape C D d))).1
    rw [← congrArg Prod.fst (run_projection H (genNK node tape C D d))]
    change (address,root) ∈ (run H (genNK node tape C D d)).1
    rw [genNK_visit_decomposition node tape C D d H v member]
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
  obtain ⟨kind,classified,_⟩ := genNK_visit_reads_classified node width head tape C D d H v member i address root hit
  have nodeFrame : Round321.Frame node v.publicInput .node address := by
    rw [same]
    exact .node (children 0) (children 1)
  have kindEq := frame_kind_unique node width head v.publicInput kind .node address classified.1.1 nodeFrame
  subst kind
  obtain ⟨j,id,t,level,index,le,re,left,right,fallback,pole,commit,origin,event,addr,received⟩ := classified.1.2
  have wf := (genNK_visit_wellformed node width head tape C D d H v member).2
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

#print axioms path_root_read
#print axioms genNK_drawn_read
#print axioms genNK_received_completed
end AspisRR.Round323
end
