import AspisRR323Received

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




/-- Every accepted reused root has its completed height-18 build and exact saved openings. -/
theorem genNK_accepted_reused_authentication (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (i : Nat) (inp : Input)
    (selected : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D (RoundKS14.decision (childrenNode node))
      C 0 Round168.Fixed.initial i)).2 = some inp)
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true) :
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
  obtain ⟨p,q,parsed,queried,paths⟩ := genNK_accepted_paths node tape C D H i inp selected accepted
  refine ⟨p,q,parsed,queried,?_⟩
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))))
  · exact Or.inl collision
  right
  intro kind hk v member drawn
  have fields (pos : Nat) (hpos : pos < 22) :=
    AspisOneTx.leaf_fields_summed inp.stored p (parsedS _ _ p parsed).1 kind pos hk hpos
  obtain ⟨path0,fold0,recorded0⟩ := paths kind hk 0 (by omega)
  rw [(fields 0 (by omega)).1] at fold0 recorded0
  have built := genNK_received_completed node width head injective tape C D
    (RoundKS14.decision (childrenNode node)) H iv Q budget collision v member
    (committedRoot p kind) drawn (tag kind) (OraclePortPackedChoiceC4.payload p kind 0)
    (salt p kind 0) (index q kind 0) path0 recorded0 fold0
  obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  have wf := (genNK_visit_wellformed node width head tape C D
    (RoundKS14.decision (childrenNode node)) H v member).2
  obtain ⟨b,eventEq,rootEq,valid,prior⟩ := wf.2.2 done id t height rootEvent _ marker
  obtain ⟨seed,code⟩ := genNK_visit_code node tape C D (RoundKS14.decision (childrenNode node)) H v member
  have heights := callN_heights node tape seed v.publicInput v.history H
  rw [← code] at heights
  have heightEq : height = 18 := (heights done id t height rootEvent _ marker).trans (Round89.height_eq t)
  subst height
  obtain ⟨tail,shared⟩ := genNK_visit_shared_log node tape C D
    (RoundKS14.decision (childrenNode node)) H v member
  have included : ∀ a ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      a ∈ (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 := by
    intro a ha
    rw [← congrArg Prod.fst (run_projection H (genNK node tape C D (RoundKS14.decision (childrenNode node))))]
    change a ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).1
    rw [shared]
    exact List.mem_append_left _ ha
  refine ⟨done,id,t,rootEvent,b,marker,eventEq,rootEq,valid,?_⟩
  intro pos hpos
  obtain ⟨path,fold,recorded⟩ := paths kind hk pos hpos
  rw [(fields pos hpos).1] at fold recorded
  have alignment := build_leaf_alignment node head injective iv Q H _ (FS.eval_consistent H _)
    budget v.publicInput v.history v.call.privateRun included id t (committedRoot p kind) b 0 valid
    (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) path recorded
    (fold.trans rootEq.symm)
  rcases alignment with good | bad
  · obtain ⟨_,j,l,lmem,position,address⟩ := good
    have bound : index q kind pos < 2^18 := by
      have hq := (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).isLt
      change (if kind = 2 then (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val / 4
        else (q ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
      split <;> omega
    rw [Round55.position_index 18 _ bound] at position
    obtain ⟨instanceEq,leafRoot,vv,po,c,o,hit,_⟩ :=
      covered_leaf_receipt node v.publicInput v.history v.call.privateRun id t (committedRoot p kind) b 0 j l valid lmem
    have saved : Round49.Saved v.call.privateRun t l := ⟨vv,po,c,o,List.mem_of_getElem? hit⟩
    exact ⟨j,l,lmem,saved,instanceEq,leafRoot,position,address.trans (fields pos hpos).1.symm⟩
  · exact False.elim (collision bad)

/-- The item-29 execution inherits the whole accepted/reused-root join. -/
theorem item29_node_conditions :
    (∀ l r, (item29Node l r).length = 66) ∧
    (∀ l r, Round84.octet (item29Node l r) 0 = 18) ∧
    Function.Injective (childrenNode item29Node) :=
  ⟨item29_node_length,item29_head,item29_children_injective⟩

#print axioms genNK_accepted_reused_authentication
#print axioms item29_node_conditions
end AspisRR.Round323
end
