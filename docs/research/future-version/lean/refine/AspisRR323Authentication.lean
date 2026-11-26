import AspisRR323Entry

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
open AspisR1.OraclePortAllSelectedRecoveryC6
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321 AspisRR.Round322
attribute [local instance] Classical.propDecidable


open Round50 (TreeBuild RecordedInputs)
open Round51 (position)
open AspisRefine.HonestMerkleTree (appendPath)




/-- The actual indexed accepted submission, with every path and root association derived. -/
theorem accepted_reused_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (inRange : i < k)
    (accepted : (run H (genNK node tape C D
      (RoundKS14.decision (childrenNode node)))).2.1.subs[i]? = some (inp,true)) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      (BinCombinedMerkleCollision.Coll iv Q
          (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) ∨
      ∀ kind, kind < 3 →
      ∀ v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2,
      committedRoot p kind ∈ (Round321.drawn node v.publicInput v.history v.call).roots →
      ∃ done id t rootEvent, ∃ b : TreeBuild 18,
        v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
        b.event = rootEvent ∧ b.root = committedRoot p kind ∧
        b.validAt node v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
        ∀ pos, pos < 22 → ∃ j l,
          (j,l) ∈ b.leaves ∧ Round49.Saved v.call.privateRun t l ∧
          l.instanceId = id ∧ l.root = committedRoot p kind ∧
          l.position = index q kind pos ∧ l.address = leaf p kind pos) := by
  obtain ⟨L,inp',verdict,tail,entry,log,submission,selected,boundary,verdictEq⟩ :=
    campaign_entry_prefix node tape C D (RoundKS14.decision (childrenNode node)) inp H i inRange
  have eq : (inp',verdict) = (inp,true) := Option.some.inj (submission.symm.trans accepted)
  cases eq
  exact genNK_accepted_reused_authentication node width head injective tape C D H iv Q budget
    i inp selected verdictEq.symm

/-- Item-29 accepted/reused-root authentication has only the read budget and case selection. -/
theorem item29_accepted_reused_authentication
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (inRange : i < k)
    (accepted : (run H (genNK item29Node tape C D
      (RoundKS14.decision RoundKS14.separatedNode))).2.1.subs[i]? = some (inp,true)) :
    ∃ p q, parseReachedS inp.stored (reached40 D (.done inp) H) = some p ∧
      queries (take33 (reached40 D (.done inp) H)) = some q ∧
      (BinCombinedMerkleCollision.Coll iv Q
          (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))) ∨
      ∀ kind, kind < 3 →
      ∀ v ∈ (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2,
      committedRoot p kind ∈ (Round321.drawn item29Node v.publicInput v.history v.call).roots →
      ∃ done id t rootEvent, ∃ b : TreeBuild 18,
        v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
        b.event = rootEvent ∧ b.root = committedRoot p kind ∧
        b.validAt item29Node v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
        ∀ pos, pos < 22 → ∃ j l,
          (j,l) ∈ b.leaves ∧ Round49.Saved v.call.privateRun t l ∧
          l.instanceId = id ∧ l.root = committedRoot p kind ∧
          l.position = index q kind pos ∧ l.address = leaf p kind pos) := by
  exact accepted_reused_authentication item29Node item29_node_length item29_head
    item29_children_injective tape C D H iv Q budget i inp inRange accepted

#print axioms accepted_reused_authentication
#print axioms item29_accepted_reused_authentication
end AspisRR.Round323
end
