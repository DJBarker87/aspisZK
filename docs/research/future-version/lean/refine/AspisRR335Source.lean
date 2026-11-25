import AspisRR334Cached
import AspisRR329EarliestScanner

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

/-- Actual code, table agreement and replay, for an arbitrary honest sampler. -/
theorem campaign_visit_data {n k : Nat} (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) (C : CampNK n k) (H : Bytes → State)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D decision C)).2.2.2) :
    TableAgrees H v.history.table ∧
    v.call = (eval H (callCodeN node tape 0 v.publicInput v.history)).2 ∧
    v.call = Round320.replay node v.publicInput v.history v.call.privateRun := by
  have agree := Round224.vagree_member H _
    (Round321.gameNK_vagree H sample (callCodeN node tape) nc pc D decision C 0 [] [] 0
      Round168.Fixed.initial [] (by intro a value hit; cases hit)) v member
  obtain ⟨seed,codeEq⟩ := Round321.codeVisits_member H _ _
    (Round321.gameNK_codeVisits H sample (callCodeN node tape) nc pc D decision C 0 [] [] 0
      Round168.Fixed.initial []) v member
  have zero : seed = 0 := Subsingleton.elim _ _
  subst seed
  refine ⟨agree,codeEq,?_⟩
  rw [codeEq]
  exact published_replay_output node (Round196.saltsN tape v.history)
    (Round196.baseN v.history.replies.length) v.publicInput v.history H

/-- A received root has an actual read in the owning call, with no sampler law. -/
theorem campaign_drawn_read {n k : Nat} (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (decision : Decision) (C : CampNK n k) (H : Bytes → State)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D decision C)).2.2.2)
    (root : State) (drawn : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    ∃ address, (address,root) ∈ v.call.log := by
  obtain ⟨pre,f,a,p,c,o,post,split,value⟩ :=
    Round321.received_query node v.publicInput ⟨v.history.table,[],[],[],false⟩
      v.call.privateRun.erase.events root drawn
  have logged := Round321.query_logged node v.publicInput v.history v.call.privateRun.erase.events
    pre post f a p c o split
  rw [← value] at logged
  have rep := (campaign_visit_data node tape sample nc pc D decision C H v member).2.2
  have lg := congrArg (fun c : JointCall SRun => c.log) rep
  simp only [Round320.replay,Round321.execute_eq_raw] at lg
  exact ⟨Round320.frameAddress node v.publicInput f,by rw [lg]; exact logged⟩

/-- A previously parsed root target forces the received root's producer
strictly before the cut, outside the existing full-log collision event.
This includes earlier verifier reads and cached reads. -/
theorem campaign_root_producer_before_cut (node : NodeAddress) {n k : Nat}
    (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN node tape) nc pc D decision C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample (callCodeN node tape) nc pc D decision C))))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample (callCodeN node tape) nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (campaign sample (callCodeN node tape) nc pc D decision C)).2.2.2)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (target : Fin 5) (address : Bytes) (answer : State)
    (targetRead : (address,answer) ∈ f.beforeLog)
    (parsedTarget : BinRawByteCollisionTargets.pred target address = some root) :
    ∃ producer, (producer,root) ∈ v.call.log ∧
      firstIdx producer (run H (campaign sample (callCodeN node tape) nc pc D decision C)).1 < i ∧
      (producer,root) ∈ f.beforeLog := by
  let T := campaign sample (callCodeN node tape) nc pc D decision C
  have projection := congrArg Prod.fst (run_projection H T)
  have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
    rw [projection]; exact FS.eval_consistent H _
  obtain ⟨producer,received⟩ := campaign_drawn_read node tape sample nc pc D decision C H v member root owns
  have fullRead : (producer,root) ∈ (run H T).1 := by
    rw [campaign_visit_decomposition _ sample (callCodeN node tape) (callN_provider node tape) nc pc D decision C H v member]
    exact List.mem_append_left _ (List.mem_append_right _ received)
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? cut)).1
  simp only [List.nil_append] at split
  obtain ⟨j,localTarget⟩ := List.mem_iff_getElem?.mp targetRead
  have bound := (List.getElem?_eq_some_iff.mp localTarget).1
  have fullTarget : (run H T).1[j]? = some (address,answer) := by
    rw [split,List.getElem?_append_left bound]; exact localTarget
  have len := (Round73.indexed_cut H T [] [] i f cut).1
  simp only [List.length_nil,Nat.zero_add] at len
  have prediction := AllAddressCollisionTrace.parsed_target_after iv BinRawByteCollisionTargets.pred
    H (run H T).1 Q consistent (by rw [projection]; exact budget)
    (by change ¬ BinCombinedMerkleCollision.Coll iv Q ((run H T).1,());
        change ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable (run H T).1;
        rw [projection]; exact clean)
    target producer address (List.mem_map.mpr ⟨_,fullRead,rfl⟩)
    (List.mem_map.mpr ⟨_,List.mem_of_getElem? fullTarget,rfl⟩)
    (by rw [← consistent _ fullRead]; exact parsedTarget)
  have before : firstIdx producer (run H T).1 < i :=
    lt_of_lt_of_le prediction.2 (le_trans (Round95.firstIdx_le_at _ _ _ j fullTarget)
      (by omega : j ≤ i))
  obtain ⟨value,first⟩ := Round95.firstIdx_read (run H T).1 producer
    (List.mem_map.mpr ⟨_,fullRead,rfl⟩)
  have same : value = root := (consistent _ (List.mem_of_getElem? first)).trans (consistent _ fullRead).symm
  have lookup := congrArg (fun xs : List (Bytes × State) => xs[firstIdx producer (run H T).1]?) split
  rw [List.getElem?_append_left (by omega : firstIdx producer (run H T).1 < f.beforeLog.length)] at lookup
  have localRead := lookup.symm.trans first
  exact ⟨producer,received,before,by simpa only [same] using List.mem_of_getElem? localRead⟩

#print axioms campaign_visit_data
#print axioms campaign_drawn_read
#print axioms campaign_root_producer_before_cut
end AspisRR.Round335
end
