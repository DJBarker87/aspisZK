import AspisRR335Boundary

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

/-- One actual selected boundary supplies the candidate, earliest all-origin
cut, canonical receipts, and the completed-or-cached consequence. The inside
case is discharged from NewStatement. Cached routing is still a separate goal. -/
theorem selected_residual_root_chronology {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q
      (submissionTraceAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) fallback C 0 [] [] 0 Round168.Fixed.initial
        (pre.filter KBlk.isSub).length) coins (submissionObservation pre L V inp true)) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
      (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v ∧
      (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram i (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])).2 = some (Round105.prefixOfCut f) ∧
      ((v ∈ f.beforeCalls ∧ committedRoot p kind ∈ f.beforeCalls.flatMap
          (fun w => (Round321.drawn item29Node w.publicInput w.history w.call).roots)) ∨
       (i < v.history.log.length ∧ ∃ producer, (producer,committedRoot p kind) ∈ v.call.log ∧
         (producer,committedRoot p kind) ∈ f.beforeLog)) := by
  let code := callCodeN item29Node tape
  let decision := RoundKS14.decision RoundKS14.separatedNode
  let T := campaign sample code nc pc D decision C
  let z := submissionObservation pre L V inp true
  obtain ⟨fresh,p,q,kind,owner,v,candidate⟩ := selected_residual_candidate item29Node
    sample code nc pc D fallback C H pre post L V inp split iv Q coins residual
  have data := blocksAt_run sample code nc pc D decision H C 0 Round168.Fixed.initial [] [] 0 []
  have member : v ∈ (run H T).2.2.2 := by
    rw [data.2.1,split]
    simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
    exact List.mem_append_left _ (List.mem_of_getElem? candidate.2.2.2.1)
  have whole : (run H T).1 = z.1 ++ post.flatMap KBlk.log := by
    rw [data.1,split]
    simp only [submissionObservation,List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc,z]
  obtain ⟨d,i,f,cut,address,len,origin,earliest,program,later,prefixEq⟩ :=
    Round329.earliest_in_prefix H T
      (fun d : Fin 8 => actualQueryInput D (Semantics.oracle z) inp d.val) z.1
      (post.flatMap KBlk.log) whole
      (selected_query_reads item29Node sample code nc pc C D H pre post L V inp split
        p q kind owner v candidate)
  obtain ⟨root,pay,recorded,canonical,targets⟩ := selected_candidate_cut_receipts item29Node sample code
    nc pc D decision (decision_receiptAligned _) C H pre post L V inp split iv Q budget clean
    p q kind owner v candidate i f cut d address
  refine ⟨p,q,kind,owner,v,d,i,f,candidate,cut,address,len,earliest,program,?_⟩
  rcases campaign_owner_interval _ sample code (callN_provider item29Node tape)
      nc pc D decision C H i f cut v member with completed | inside | prestart
  · exact Or.inl ⟨completed.1,List.mem_flatMap.mpr ⟨v,completed.1,candidate.2.2.2.2⟩⟩
  · obtain ⟨tail,cutWhole⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? cut)).1
    simp only [List.nil_append] at cutWhole
    have recFull : BuildRecorded H (run H T).1 inp.statement root pay (64+d.val) := by
      intro av mem
      rw [cutWhole]
      exact List.mem_append_left _ (recorded av mem)
    exact False.elim (clean (selected_inside_collision _ sample code (callN_provider item29Node tape)
      (callN_classified item29Node item29_node_length Round321.item29_head tape).1.2
      nc pc D decision C H pre post L V inp true split fresh iv Q budget i f cut v
      (List.mem_of_getElem? candidate.2.2.2.1) inside.1 inside.2 root pay d recFull canonical))
  · obtain ⟨target,a,answer,read,parsed⟩ := targets ⟨kind,candidate.2.2.1⟩
    obtain ⟨producer,callRead,_,cached⟩ := campaign_root_producer_before_cut item29Node tape
      sample nc pc C D decision H iv Q budget clean i f cut v member (committedRoot p kind)
      candidate.2.2.2.2 target a answer read parsed
    exact Or.inr ⟨prestart,producer,callRead,cached⟩

#print axioms selected_residual_root_chronology
end AspisRR.Round335
end
