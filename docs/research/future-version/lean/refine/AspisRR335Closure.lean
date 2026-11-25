import AspisRR335Reduction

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

theorem selected_inventory_available {n k : Nat} (tape : Nat → State)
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
      v ∈ f.beforeCalls := by
  obtain ⟨p,q,kind,owner,v,id,t,d,i,f,candidate,built,coverage,cap,cut,address,len,earliest,program,cases⟩ :=
    selected_residual_chronological_reduction tape sample nc pc D fallback C H pre post L V inp split
      iv Q budget noCollision noTarget coins residual
  refine ⟨p,q,kind,owner,v,id,t,d,i,f,candidate,built,coverage,cap,cut,address,len,earliest,program,?_⟩
  rcases cases with completed | ⟨prestart,verifiers⟩
  · exact completed
  · obtain ⟨event,l,read,lowner,lroot,position,laddress,before,between,L',V',inp',ok',bs,lo,hi,verifier,zero⟩ := verifiers 0
    have earlierSplit : blocksAt sample (callCodeN item29Node tape) nc pc D
        (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
        before ++ .sub L' inp' ok' V' :: (between ++ .sub L inp true V :: post) := by
      simpa only [bs,List.append_assoc,List.cons_append] using split
    have earlierAccepted : ok' = true := by
      done
    have earlierResidual : acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q
        (submissionTraceAt sample (callCodeN item29Node tape) nc pc D
          (RoundKS14.decision RoundKS14.separatedNode) fallback C 0 [] [] 0 Round168.Fixed.initial
          (before.filter KBlk.isSub).length) coins (submissionObservation before L' V' inp' true) := by
      done
    done

#print axioms selected_inventory_available
end AspisRR.Round335
end
