import AspisRR330Intervals

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round330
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

/-- A previously parsed root target forces the received root's producer
strictly before the cut, outside the existing full-log collision event.
This includes earlier verifier reads and cached reads. -/
theorem genNK_root_producer_before_cut (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D decision))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D decision))))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (target : Fin 5) (address : Bytes) (answer : State)
    (targetRead : (address,answer) ∈ f.beforeLog)
    (parsedTarget : BinRawByteCollisionTargets.pred target address = some root) :
    ∃ producer, (producer,root) ∈ v.call.log ∧
      firstIdx producer (run H (genNK node tape C D decision)).1 < i ∧
      (producer,root) ∈ f.beforeLog := by
  let T := genNK node tape C D decision
  have projection := congrArg Prod.fst (run_projection H T)
  have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
    rw [projection]; exact FS.eval_consistent H _
  obtain ⟨producer,received⟩ := genNK_drawn_read node tape C D decision H v member root owns
  have fullRead : (producer,root) ∈ (run H T).1 := by
    rw [genNK_visit_decomposition node tape C D decision H v member]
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

/-- In case (c), a root target from before the cut cannot be a fresh later
root definition outside Coll: an actual owning producer address was already
read before the call started. The cached branch is retained explicitly. -/
theorem genNK_prestart_root_cached (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D decision))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D decision))))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (prestart : i < v.history.log.length)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots)
    (target : Fin 5) (address : Bytes) (answer : State)
    (targetRead : (address,answer) ∈ f.beforeLog)
    (parsedTarget : BinRawByteCollisionTargets.pred target address = some root) :
    ∃ producer, (producer,root) ∈ v.call.log ∧ (producer,root) ∈ v.history.log := by
  obtain ⟨producer,received,before,_⟩ := genNK_root_producer_before_cut node tape C D decision H iv Q
    budget clean i f cut v member root owns target address answer targetRead parsedTarget
  have full : (producer,root) ∈ (run H (genNK node tape C D decision)).1 := by
    rw [genNK_visit_decomposition node tape C D decision H v member]
    exact List.mem_append_left _ (List.mem_append_right _ received)
  obtain ⟨value,first⟩ := Round95.firstIdx_read _ producer (List.mem_map.mpr ⟨_,full,rfl⟩)
  have consistent := FS.eval_consistent H (erase (genNK node tape C D decision))
  rw [← congrArg Prod.fst (run_projection H (genNK node tape C D decision))] at consistent
  have same : value = root := (consistent _ (List.mem_of_getElem? first)).trans (consistent _ full).symm
  have lookup := congrArg (fun xs : List (Bytes × State) =>
    xs[firstIdx producer (run H (genNK node tape C D decision)).1]?)
    (genNK_visit_decomposition node tape C D decision H v member)
  rw [List.append_assoc,List.getElem?_append_left
    (by omega : firstIdx producer (run H (genNK node tape C D decision)).1 < v.history.log.length)] at lookup
  have localRead := lookup.symm.trans first
  exact ⟨producer,received,by simpa only [same] using List.mem_of_getElem? localRead⟩

#print axioms genNK_root_producer_before_cut
#print axioms genNK_prestart_root_cached
end AspisRR.Round330
end
