import AspisRR334Routing
import AspisRR334Boundary

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round334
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

/-- The cached-root case descends the actual authenticated tree, then routes
its first leaf definition at this same selected boundary. Only the two already
charged events are excluded. The sampler remains arbitrary. -/
theorem cached_producer_tree_route {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D decision C))).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D decision C))))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D decision C))).1)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (event pos : Nat) (l : Leaf) (bound : pos < 22)
    (read : Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D decision C) [] [])[i]? = some f)
    (prestart : i < v.history.log.length)
    (producer : Bytes) (cached : (producer,committedRoot p kind) ∈ f.beforeLog) :
    Semantics.Outside2 item29Node D (submissionObservation pre L V inp true) ∨
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
    (∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ .sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ firstIdx l.address (submissionObservation pre L V inp true).1 ∧
      firstIdx l.address (submissionObservation pre L V inp true).1 < plenK before + L'.length + V'.length ∧
      eval H (HitMass.verifier D decision inp') = (V',ok') ∧
      Round227.fcount entAddr l.address
        (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
        (blockSeg (.sub L inp true V)) = 0) := by
  let T := campaign sample (callCodeN item29Node tape) nc pc D decision C
  let z := submissionObservation pre L V inp true
  have atCall : v ∈ pre.flatMap KBlk.vis := List.mem_of_getElem? candidate.2.2.2.1
  have blocks := blocksAt_run sample (callCodeN item29Node tape) nc pc D decision H C 0
    Round168.Fixed.initial [] [] 0 []
  have member : v ∈ (run H T).2.2.2 := by
    rw [blocks.2.1,split]
    simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
    exact List.mem_append_left _ atCall
  have projection := congrArg Prod.fst (run_projection H T)
  have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
    rw [projection]; exact FS.eval_consistent H _
  have full : (run H T).1 = z.1 ++ post.flatMap KBlk.log := by
    rw [blocks.1,split]
    simp only [submissionObservation,List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc,z]
  have agree := Round224.vagree_member H _
    (Round321.gameNK_vagree H sample (callCodeN item29Node tape) nc pc D decision C 0 [] [] 0
      Round168.Fixed.initial [] (by intro a value hit; cases hit)) v member
  obtain ⟨seed,codeEq⟩ := Round321.codeVisits_member H _ _
    (Round321.gameNK_codeVisits H sample (callCodeN item29Node tape) nc pc D decision C 0 [] [] 0
      Round168.Fixed.initial []) v member
  have seedZero : seed = 0 := Subsingleton.elim _ _
  subst seed
  have wf := ((callN_classified item29Node item29_node_length Round321.item29_head tape).1.1.1.1
    0 v.publicInput v.history H).2
  rw [complete_agrees H v.history.table agree,← codeEq] at wf
  obtain ⟨fallback,pole,commit,origin,atEvent,received,logged⟩ := read
  have saved : Round49.Saved v.call.privateRun t l :=
    ⟨fallback,pole,commit,origin,List.mem_of_getElem? atEvent⟩
  obtain ⟨height,b,done,broot,valid,_,_,coverage⟩ := wf.1 t l saved
  have leafMember : (event,l) ∈ b.leaves :=
    (coverage event l).mp ⟨fallback,pole,commit,origin,atEvent,rfl⟩
  have replay : v.call = Round320.replay item29Node v.publicInput v.history v.call.privateRun := by
    rw [codeEq]
    exact published_replay_output item29Node (Round196.saltsN tape v.history)
      (Round196.baseN v.history.replies.length) v.publicInput v.history H
  have callLog := congrArg (fun c : JointCall SRun => c.log) replay
  simp only [Round320.replay,Round321.execute_eq_raw] at callLog
  have decomposition := campaign_visit_decomposition _ sample (callCodeN item29Node tape)
    (callN_provider item29Node tape) nc pc D decision C H v member
  have included : ∀ av ∈ Round321.sharedLog item29Node v.publicInput v.history v.call.privateRun,
      av ∈ (run H T).1 := by
    intro av mem
    rw [decomposition,callLog]
    exact List.mem_append_left _ mem
  have historyBound : v.history.log.length ≤ plenK pre := by
    obtain ⟨blk,blkMem,vm⟩ := List.mem_flatMap.mp atCall
    cases blk with
    | adv A => cases vm
    | sub A x verdict B => cases vm
    | call S CL w =>
      have same : v = w := List.mem_singleton.mp vm
      subst w
      obtain ⟨before,between,eq⟩ := List.append_of_mem blkMem
      have callSplit : blocksAt sample (callCodeN item29Node tape) nc pc D decision H C 0 Round168.Fixed.initial =
          before ++ .call S CL v :: (between ++ .sub L inp true V :: post) := by
        simpa only [eq,List.append_assoc,List.cons_append] using split
      have history := (blocksAt_call_data sample (callCodeN item29Node tape) nc pc D decision H C 0
        Round168.Fixed.initial before _ S CL v callSplit).1
      rw [history,eq]
      simp only [Round168.Fixed.initial,List.length_append,List.length_nil,Nat.zero_add,
        plenK,List.flatMap_append,List.flatMap_cons,KBlk.log,List.length_append]
      omega
  obtain ⟨tail,whole⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? cut)).1
  simp only [List.nil_append] at whole
  have len := (Round73.indexed_cut H T [] [] i f cut).1
  simp only [List.length_nil,Nat.zero_add] at len
  have descended := cached_tree_prefix iv Q H (run H T).1 f.beforeLog ((f.address,f.answer)::tail) whole
    consistent (by rw [projection]; exact budget)
    (by change ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable (run H T).1;
        rw [projection]; exact noCollision)
    (by rw [projection]; exact noTarget) v.publicInput v.history v.call.privateRun included
    l.instanceId t l.root b valid producer (by simpa only [broot,root] using cached) event l leafMember
  have leafLogged := Round321.commit_logged item29Node v.publicInput v.history v.call.privateRun
    event t l fallback pole commit origin atEvent
  rw [received] at leafLogged
  have leafGlobal := included _ leafLogged
  obtain ⟨firstAnswer,firstRead⟩ := Round95.firstIdx_read (run H T).1 l.address
    (List.mem_map.mpr ⟨_,leafGlobal,rfl⟩)
  have firstBound : firstIdx l.address (run H T).1 < plenK pre := by omega
  have zLength : plenK pre ≤ z.1.length := by
    change (pre.flatMap KBlk.log).length ≤ (pre.flatMap KBlk.log ++ L ++ V).length
    simp only [List.length_append]; omega
  have lookup := congrArg (fun xs : List (Bytes × State) => xs[firstIdx l.address (run H T).1]?) full
  rw [List.getElem?_append_left (lt_of_lt_of_le firstBound zLength)] at lookup
  have localFirst := lookup.symm.trans firstRead
  have earlier : firstIdx l.address z.1 ≤ firstIdx l.address (run H T).1 :=
    Round95.firstIdx_le_at z.1 l.address firstAnswer _ localFirst
  have earlyZ : firstIdx l.address z.1 < plenK pre := by omega
  have prestartZ : firstIdx l.address z.1 < v.history.log.length := by omega
  have sourceWidth := Round95.accepted_leaf_width inp.stored p candidate.1 kind pos candidate.2.2.1 bound l address
  rcases first_leaf_route _ sample (callCodeN item29Node tape) (callN_provider item29Node tape)
      (callN_classified item29Node item29_node_length Round321.item29_head tape).2 nc pc D decision C H
      pre post L V inp split (selected_instance_per_call item29Node tape sample nc pc D decision C H
        pre post L V inp true split) v atCall event t (Round58.slotTree kind) l
      ⟨fallback,pole,commit,origin,atEvent,received,logged⟩ sourceWidth earlyZ prestartZ with
      outside | duplicate | verifier
  · exact Or.inl ⟨p,q,kind,j,v,id,t,candidate,built,pos,bound,by simpa only [owner,address] using outside⟩
  · exact Or.inr (Or.inl duplicate)
  · exact Or.inr (Or.inr verifier)

#print axioms cached_producer_tree_route
end AspisRR.Round334
end
