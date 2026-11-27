import AspisPrivacyCertificate63_69av

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Same actual tag lists match receipts at the SAME attempt index.
ADDED facts are list equality and local receipt membership, supplied later
by the native class and reached-receipt lemmas. No read-value claim. -/
theorem receipt_tags_match69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (fuel start : Nat) (store store' : Store)
    (tags_added : (callAnswers21 H s fuel start store).2.attempts.map (fun r => pathClass21 r.result.outcome) =
      (callAnswers21 H' s' fuel start store').2.attempts.map (fun r => pathClass21 r.result.outcome))
    (r : AttemptReceipt21) (member_added : r ∈ (callAnswers21 H s fuel start store).2.attempts) :
    ∃ r' ∈ (callAnswers21 H' s' fuel start store').2.attempts,
      r'.index = r.index ∧ pathClass21 r'.result.outcome = pathClass21 r.result.outcome := by
  obtain ⟨i,bound_added,element_added⟩ := List.mem_iff_getElem.mp member_added
  have slot_added := List.getElem?_eq_some_iff.mpr ⟨bound_added,element_added⟩
  have right_tag_added :
      ((callAnswers21 H' s' fuel start store').2.attempts.map
        (fun r => pathClass21 r.result.outcome))[i]? = some (pathClass21 r.result.outcome) := by
    rw [← tags_added,List.getElem?_map,slot_added,Option.map_some]
  rw [List.getElem?_map] at right_tag_added
  obtain ⟨r',right_slot_added,same_tag_added⟩ := Option.map_eq_some_iff.mp right_tag_added
  refine ⟨r',List.mem_of_getElem? right_slot_added,?_,same_tag_added⟩
  exact (receipt_slot_index69 H' s' fuel start store' i r' right_slot_added).trans
    (receipt_slot_index69 H s fuel start store i r slot_added).symm

#print axioms receipt_tags_match69
end PTOP.AspisPrivacyCertificate62
