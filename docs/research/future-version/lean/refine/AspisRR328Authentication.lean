import AspisRR328Read

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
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

/-- Acceptance supplies every owning-read witness on the actual candidate's
completed instance. No LeafRead, owner, root, address or position premise is retained. -/
theorem indexed_candidate_reads (node : NodeAddress)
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
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ event l,
      Semantics.LeafRead node (submissionObservation pre L V inp true) v event t l ∧
      l.instanceId = id ∧ l.root = committedRoot p kind ∧
      l.position = index q kind pos.val ∧ l.address = leaf p kind pos.val := by
  let z := submissionObservation pre L V inp true
  let J := Semantics.oracle z
  obtain ⟨P,replayed,inputEq,parsed,query⟩ :=
    indexed_candidate_prefix node tape C D H pre post L V inp split p q kind j v candidate
  obtain ⟨p',q',parsed',query',paths⟩ := Round323.accepted_paths node D P J (by rw [replayed])
  have samep : p' = p := Option.some.inj (parsed'.symm.trans parsed)
  have sameq : q' = q := Option.some.inj (query'.symm.trans query)
  subst p'
  subst q'
  have vm := submission_call_member node tape C D _ H pre post L V inp true split v
    (List.mem_of_getElem? candidate.2.2.2.1)
  have wf := (genNK_visit_wellformed node width head tape C D _ H v vm).2
  obtain ⟨done,height,rootEvent,marker⟩ := built
  obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  obtain ⟨tail,shared⟩ := submission_shared_prefix node tape C D _ H pre post L V inp true split
    v (List.mem_of_getElem? candidate.2.2.2.1)
  have included : ∀ av ∈ Round321.sharedLog node v.publicInput v.history v.call.privateRun,
      av ∈ z.1 := by
    intro av member
    rw [shared]
    exact List.mem_append_left _ member
  have consistent : ∀ av ∈ z.1, av.2 = J av.1 := by
    intro av member
    have actual := submission_consistent node tape C D _ H pre post L V inp true split
    have same := OracleProgramReplay.oracleOf_eq H z.1 actual av.1
      (List.mem_map.mpr ⟨av,member,rfl⟩)
    exact (actual av member).trans same.symm
  have localBudget := submission_read_budget node tape C D _ H pre post L V inp true split Q budget
  have localClean : ¬ BinCombinedMerkleCollision.Coll iv Q (z.1,()) := by
    intro hit
    exact clean (submission_collision_full node tape C D _ H pre post L V inp true split iv Q hit)
  intro pos
  obtain ⟨path,fold,recorded⟩ := paths kind candidate.2.2.1 pos.val pos.isLt
  have fields := AspisOneTx.leaf_fields_summed inp.stored p
    (by simpa only [inputEq] using (parsedS _ _ p parsed).1) kind pos.val candidate.2.2.1 pos.isLt
  rw [fields.1,replayed] at recorded
  rw [fields.1] at fold
  rcases build_leaf_alignment node head injective iv Q J (z.1,()) consistent localBudget
      v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
      b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos.val) (salt p kind pos.val)
      path recorded (fold.trans rootEq.symm) with good | bad
  · obtain ⟨_,event,l,member,position,address⟩ := good
    have bound : index q kind pos.val < 2^18 := by
      have hq := (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).isLt
      change (if kind = 2 then (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val / 4
        else (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
      split <;> omega
    rw [Round55.position_index 18 _ bound] at position
    obtain ⟨owner,root,fallback,pole,commit,origin,atEvent,received⟩ :=
      Round321.covered_leaf_receipt node v.publicInput v.history v.call.privateRun
        id t (committedRoot p kind) b 0 event l valid member
    exact ⟨event,l,submission_leaf_read node tape C D _ H pre post L V inp true split v
      (List.mem_of_getElem? candidate.2.2.2.1) event t l fallback pole commit origin atEvent received,
      owner,root,position,address.trans fields.1.symm⟩
  · exact False.elim (localClean bad)

#print axioms indexed_candidate_reads
end AspisRR.Round328
end
