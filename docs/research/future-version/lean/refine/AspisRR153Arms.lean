import AspisRR153Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment AspisR1
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open OraclePortCompactDraft OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

/-- The terminal arm uses the proved verifier-parent window, with its original
same-instance visibility. These are pointwise inventory/view attachments. -/
theorem terminal_arm {R O Z : Type}
    (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (v : Round146.CompleteView Bytes State R O Z)
    (publication : CommitmentId → Option O → Nat → List State)
    (inputs : (Round133.terminalReads D z).map Prod.snd = v.2.2.1.map Prod.fst)
    (inventory : ∀ id label, label ∈ Round133.honestFor z id → label ∈ v.2.1.1.map Prod.snd)
    (visibility : ∀ id k, publication id v.2.1.2 k = Round132.shownFor z.2.2.2 id)
    (arm : Round56.Semantic D z (fun p _ kind call id tree =>
      Round64.PreimageAt D z p kind call id tree)) :
    ∃ id, HonestLabelWindow byteCandidates (publication id) v := by
  obtain ⟨id,event⟩ := Round133.semantic_preimage_included D z arm
  exact ⟨id,consumer_honest_included v (Round133.terminalReads D z)
    (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id)
    (publication id) inputs (fun _ => inventory id) (visibility id) event⟩

/-- The stored arm additionally needs its stored bytes routed to an actually
issued suffix input. MissingAt alone is a supplied-byte predicate, not that
routing theorem. No query is inserted into the producer by this statement. -/
theorem stored_arm {R O Z : Type}
    (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (v : Round146.CompleteView Bytes State R O Z)
    (publication : CommitmentId → Option O → Nat → List State)
    (issued : ∃ a, (z.2.1.1.forgery.stored,a) ∈ v.2.2.1)
    (inventory : ∀ id label, label ∈ Round133.honestFor z id → label ∈ v.2.1.1.map Prod.snd)
    (visibility : ∀ id k, publication id v.2.1.2 k = Round132.shownFor z.2.2.2 id)
    (arm : Round56.MissingLabelSHA D z) :
    ∃ id, HonestLabelWindow byteCandidates (publication id) v := by
  obtain ⟨p,q,kind,k,call,id,tree,_,_,event,leaf,read,hi,_,window,unseen⟩ := arm
  obtain ⟨a,ha⟩ := issued
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  refine ⟨id,j,z.2.1.1.forgery.stored,a,leaf.label,hj,?_,?_,(byteCandidates_iff _ _).mpr window⟩
  · apply inventory id
    simp only [Round133.honestFor,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]
    exact ⟨call,event,tree,leaf,read,hi,rfl⟩
  · change leaf.label ∉ publication id v.2.1.2 j
    rw [visibility id j,Round132.mem_shownFor]
    exact unseen

#print axioms terminal_arm
#print axioms stored_arm
end AspisRR.Round153
