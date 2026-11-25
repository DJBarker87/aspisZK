import AspisRR325Residuals
import AspisRR323Authentication

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round326
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round226 AspisRR.Round320 AspisRR.Round322 AspisRR.Round323
open AspisRR.Round325 (Semantics)
attribute [local instance] Classical.propDecidable

/-- The selected node interpreter is irrelevant to the structured-save projection. -/
theorem leafRead_save (node : NodeAddress) (z : Round56.Observation) (k : Nat)
    (v : Invocation SRun) (event : Nat) (t : Tree) (l : Leaf)
    (atCall : z.2.2.2[k]? = some v) (read : Semantics.LeafRead node z v event t l) :
    Round67.HonestSave z.2.2.2 t l := by
  obtain ⟨fallback,pole,commit,origin,atEvent,_,_⟩ := read
  exact ⟨v,List.mem_of_getElem? atCall,fallback,pole,commit,origin,List.mem_of_getElem? atEvent⟩

/-- Authentication is applied to the very completed instance named by the event.
The observation may retain any actual call cut; the collision is charged on
the complete execution, including all verifier passes. -/
theorem accepted_candidate_linkage (node : NodeAddress)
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
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true)
    (z : Round56.Observation) (inputEq : z.2.1.1.forgery = inp)
    (calls : ∀ v ∈ z.2.2.2,
      v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D z p q kind j v)
    (instance : Semantics.Instance v id t (committedRoot p kind))
    (pos : Nat) (bound : pos < 22) :
    ∃ l, Round67.HonestSave z.2.2.2 t l ∧ l.instanceId = id ∧ l.address = leaf p kind pos := by
  obtain ⟨p',q',parsed,_,paths⟩ := genNK_accepted_paths node tape C D H i inp selected accepted
  have parsedInput := (parsedS _ _ p' parsed).1
  have same : p' = p := Option.some.inj (parsedInput.symm.trans (by simpa only [inputEq] using candidate.1))
  subst p'
  have member := calls v (List.mem_of_getElem? candidate.2.2.2.1)
  have wf := (genNK_visit_wellformed node width head tape C D
    (RoundKS14.decision (childrenNode node)) H v member).2
  obtain ⟨done,height,rootEvent,marker⟩ := instance
  obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  obtain ⟨tail,shared⟩ := genNK_visit_shared_log node tape C D
    (RoundKS14.decision (childrenNode node)) H v member
  have included : ∀ a ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      a ∈ (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 := by
    intro a ha
    rw [← congrArg Prod.fst (run_projection H (genNK node tape C D (RoundKS14.decision (childrenNode node))))]
    change a ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).1
    rw [shared]
    exact List.mem_append_left _ ha
  obtain ⟨path,fold,recorded⟩ := paths kind candidate.2.2.1 pos bound
  have fields := AspisOneTx.leaf_fields_summed inp.stored p parsedInput kind pos candidate.2.2.1 bound
  rw [fields.1] at fold recorded
  rcases build_leaf_alignment node head injective iv Q H _ (FS.eval_consistent H _)
      budget v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
      b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos)
      path recorded (fold.trans rootEq.symm) with good | collision
  · obtain ⟨_,event,l,lmem,_,address⟩ := good
    obtain ⟨owner,_,fallback,pole,commit,origin,hit,_⟩ :=
      covered_leaf_receipt node v.publicInput v.history v.call.privateRun id t _ b 0 event l valid lmem
    exact ⟨l,⟨v,List.mem_of_getElem? candidate.2.2.2.1,fallback,pole,commit,origin,
      List.mem_of_getElem? hit⟩,owner,address.trans fields.1.symm⟩
  · exact False.elim (clean collision)

/-- Raw semantic reuse on an accepted indexed input is a duplicate save or
the full-log collision charge. No query contents or submitted bytes are restricted. -/
theorem accepted_reuse_charged (node : NodeAddress)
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
    (accepted : (eval H (HitMass.verifier D (RoundKS14.decision (childrenNode node)) inp)).2 = true)
    (z : Round56.Observation) (inputEq : z.2.1.1.forgery = inp)
    (calls : ∀ v ∈ z.2.2.2,
      v ∈ (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2)
    (reuse : Semantics.Reuse node D z) :
    Round67.DuplicateHonestLeaf z ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) := by
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))))
  · exact Or.inr collision
  left
  obtain ⟨p,q,kind,j,v,id,t,candidate,instance,pos,bound,other⟩ := reuse
  obtain ⟨l,save,owner,address⟩ := accepted_candidate_linkage node width head injective tape C D H iv Q
    budget i inp selected accepted z inputEq calls collision p q kind j v id t candidate instance pos bound
  obtain ⟨j,w,event,u,m,atCall,read,different,same,_⟩ := other
  refine ⟨t,u,l,m,save,leafRead_save node z j w event u m atCall read,?_,address.trans same.symm⟩
  intro eq
  have ids := congrArg (fun c : CommitmentId × Tree × Nat => c.1) eq
  exact different (ids.symm.trans owner)

#print axioms leafRead_save
#print axioms accepted_candidate_linkage
#print axioms accepted_reuse_charged
end AspisRR.Round326
end
