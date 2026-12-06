import AspisPrivacyCertificate63_69dc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Literal segment decomposition supplies indexed native attachment;
segment length and answer comparisons are unnecessary. ADDED facts are
only the displayed list identity, sampler block and indexed read. -/
theorem marked_stream_attachment69 (history before after : List ((Occurrence33 × Bytes) × State))
    (attempt : Nat) (block : Block33) (start : Nat) (reads : List (Bytes × State))
    (segment_added : history = before ++ markReads36s attempt block start reads ++ after)
    (block_added : block = .maskStream ∨ block = .dStream) :
    ∀ j e, reads[j]? = some e → ∃ a, history[before.length+j]? = some a ∧
      unlabelRead36s a = e ∧ (a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream) := by
  intro j e read_added
  refine ⟨(((attempt,block,start+j),e.1),e.2),?_,rfl,block_added⟩
  rw [segment_added,List.append_assoc,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  have bound_added : j < reads.length := (List.getElem?_eq_some_iff.mp read_added).1
  rw [List.getElem?_append_left (by simpa only [mark_reads_length36s] using bound_added)]
  have slot_added := mark_reads_get36s attempt block start reads j bound_added
  have value_added := (List.getElem?_eq_some_iff.mp read_added).2
  simpa only [value_added] using slot_added

#print axioms marked_stream_attachment69
end PTOP.AspisPrivacyCertificate62
