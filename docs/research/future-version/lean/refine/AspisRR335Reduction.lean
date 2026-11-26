import AspisRR335Inventory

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

/-- Same-boundary semantic reduction with every candidate, build, owning-read,
root-target and cached-producer antecedent constructed internally. The last
alternative is an earlier-verifier receipt, not a bounded-event conclusion. -/
theorem selected_residual_chronological_reduction {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable
      (eval H (erase (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C))).1)
    (coins : HonestIdeal.Coins)
    (residual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q
      (submissionTraceAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) fallback C 0 [] [] 0 Round168.Fixed.initial
        (pre.filter KBlk.isSub).length) coins (submissionObservation pre L V inp true)) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree) (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v ∧
      Semantics.Instance v id t (committedRoot p kind) ∧
      Round96.rawChoice q ⊆ Round70.pullback kind (Round328.openingInventory v id) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264 ∧
      (Round72.cuts H (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram i (campaign sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) C) [] [])).2 = some (Round105.prefixOfCut f) ∧
      (v ∈ f.beforeCalls ∨
       (i < v.history.log.length ∧ ∀ pos : Fin 22, ∃ (event : Nat) (l : Leaf),
        Semantics.LeafRead item29Node (submissionObservation pre L V inp true) v event t l ∧
        l.instanceId = id ∧ l.root = committedRoot p kind ∧
        l.position = index q kind pos.val ∧ l.address = leaf p kind pos.val ∧
        ∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
          pre = before ++ .sub L' inp' ok' V' :: between ∧
          plenK before + L'.length ≤ firstIdx l.address (submissionObservation pre L V inp true).1 ∧
          firstIdx l.address (submissionObservation pre L V inp true).1 < plenK before + L'.length + V'.length ∧
          eval H (HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp') = (V',ok') ∧
          Round227.fcount entAddr l.address
            (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
            (blockSeg (.sub L inp true V)) = 0)) := by
  obtain ⟨p,q,kind,owner,v,d,i,f,candidate,cut,address,len,earliest,program,cases⟩ :=
    selected_residual_root_chronology tape sample nc pc D fallback C H pre post L V inp split
      iv Q budget noCollision coins residual
  obtain ⟨id,t,built⟩ := selected_candidate_instance tape sample nc pc D C H pre post L V inp split
    iv Q budget noCollision p q kind owner v candidate
  obtain ⟨coverage,cap⟩ := selected_residual_inventory tape sample nc pc D C H pre post L V inp split
    iv Q budget noCollision _ coins residual p q kind owner v id t candidate built
  refine ⟨p,q,kind,owner,v,id,t,d,i,f,candidate,built,coverage,cap,cut,address,len,earliest,program,?_⟩
  rcases cases with completed | ⟨prestart,producer,callRead,cached⟩
  · exact Or.inl completed.1
  right
  refine ⟨prestart,?_⟩
  intro pos
  obtain ⟨event,l,read,lowner,lroot,position,laddress⟩ := campaign_candidate_reads item29Node
    item29_node_length Round321.item29_head item29_children_injective tape sample nc pc C D H
    pre post L V inp split iv Q budget noCollision p q kind owner v id t candidate built pos
  refine ⟨event,l,read,lowner,lroot,position,laddress,?_⟩
  rcases cached_producer_tree_route tape sample nc pc D _ C H pre post L V inp split iv Q budget
      noCollision noTarget p q kind owner v id t candidate built event pos.val l pos.isLt
      read lowner lroot laddress i f cut prestart producer cached with outside | duplicate | verifier
  · exact False.elim (residual.2.2.2.2.1 outside)
  · exact False.elim (residual.2.2.2.1 duplicate)
  · exact verifier

#print axioms selected_residual_chronological_reduction
end AspisRR.Round335
end
