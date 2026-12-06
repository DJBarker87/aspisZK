import AspisRR329Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round329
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

/-- Join the actual all-origin earliest cut to the recovered completed-call
scanner. The inventory remains that completed call's data; no assertion that
it is visible at the cut, or selected by a predictable rule, is made. -/
theorem indexed_earliest_scanner (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind index : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind index v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∃ (d : Fin 8) (j : Nat) (f : Round72.QueryCut),
      (Round72.cuts H (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])[j]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = j ∧
      (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.1[j]? = some f.origin ∧
      (∀ block : Fin 8, ∀ i, i < j → ∀ value,
        (submissionObservation pre L V inp true).1[i]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      (eval H (Round105.prefixProgram j
        (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])).2 =
          some (Round105.prefixOfCut f) ∧
      (∀ value, (f.address,value) ∉ f.beforeLog) ∧
      ChainInside node (Semantics.oracle (submissionObservation pre L V inp true)) f.beforeLog
        f.address d.val (Round70.pullback kind (Round328.openingInventory v id)) ∧
      (Round70.pullback kind (Round328.openingInventory v id)).card ≤ 264 := by
  obtain ⟨d,j,f,atCut,addr,len,origin,earliest,program,after,cut⟩ :=
    indexed_earliest_cut node tape C D H pre post L V inp split p q kind index v candidate
  obtain ⟨chain,cap⟩ := Round328.indexed_residual_call_scanner node width head injective tape C D H
    pre post L V inp split iv Q budget clean T coins residual p q kind index v id t candidate built
    d f.beforeLog after f.answer (by simpa only [addr] using cut)
  refine ⟨d,j,f,atCut,addr,len,origin,earliest,program,?_,?_,cap⟩
  · intro value member
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    have actual : (submissionObservation pre L V inp true).1[i]? = some (f.address,value) := by
      rw [cut,List.getElem?_append_left bound]
      exact hit
    rw [addr] at actual
    exact earliest d i (by omega) value actual
  · simpa only [addr] using chain

/-- An actual selected index spends one slot of the existing total-read
family. This uses the accepted round-328 count without multiplying by k. -/
theorem item29_cut_index_bound {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H)
    (tape : Fin n → State) (injective : Function.Injective tape) (H : Bytes → State)
    (j : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H (genNK item29Node (Round196.extTape tape) C D
      (RoundKS14.decision RoundKS14.separatedNode)) [] [])[j]? = some f) :
    j < totalReadBound Q_H k n := by
  have bound := (List.getElem?_eq_some_iff.mp atCut).1
  exact lt_of_lt_of_le bound (Round328.item29_all_cut_count C D Q_H budget tape injective H)

#print axioms indexed_earliest_scanner
#print axioms item29_cut_index_bound
end AspisRR.Round329
end
