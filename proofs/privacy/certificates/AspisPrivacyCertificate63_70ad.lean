import AspisPrivacyCertificate63_70aa

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Exact event and physical index for any literal marked segment.
ADDED facts are its list decomposition and the original segment slot. -/
theorem marked_read_index70 (history before after : List ((Occurrence33 × Bytes) × State))
    (attempt : Nat) (block : Block33) (start : Nat) (reads : List (Bytes × State))
    (segment_added : history = before ++ markReads36s attempt block start reads ++ after)
    (j : Nat) (e : Bytes × State) (slot_added : reads[j]? = some e) :
    history[before.length+j]? = some (((attempt,block,start+j),e.1),e.2) := by
  rw [segment_added,List.append_assoc,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  have range_added : j < reads.length := (List.getElem?_eq_some_iff.mp slot_added).1
  rw [List.getElem?_append_left (by simpa only [mark_reads_length36s] using range_added)]
  have marked_added := mark_reads_get36s attempt block start reads j range_added
  have value_added := (List.getElem?_eq_some_iff.mp slot_added).2
  simpa only [value_added] using marked_added

/-- A marked native segment supplies the ORIGINAL reader binding without a
freshness, Good, public-validity or whole-trace equality hypothesis. -/
theorem native_marked_reader70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (before after : List ((Occurrence33 × Bytes) × State))
    (attempt : Nat) (block : Block33) (start : Nat) (reads : List (Bytes × State))
    (segment_added : nativeHistory68 s0 store x u = before ++ markReads36s attempt block start reads ++ after)
    (j : Nat) (e : Bytes × State) (slot_added : reads[j]? = some e) :
    nativeReader62 (nativeHistory68 s0 store x u) attempt block (start+j) = e.2 := by
  exact nativeReader_index70 s0 store x u (before.length+j) _
    (marked_read_index70 _ before after attempt block start reads segment_added j e slot_added)

#print axioms marked_read_index70
#print axioms native_marked_reader70
end PTOP.AspisPrivacyCertificate62
