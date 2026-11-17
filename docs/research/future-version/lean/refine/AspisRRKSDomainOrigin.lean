import AspisRRTightScope
import AspisRRKSDomainBound

/-! Call-local address provenance for every concrete decoder start, retaining
its exact position in the complete log. This does not identify the hash read
that produced a leading input state: S6' alone specifies address membership. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open AspisRR.ReadScope
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment

/-- Every S entry, including cached reads and rejected work, belongs to one
of THIS call's two scope arms. No final statement has been selected here. -/
theorem call_address_origin (S : Simulator)
    (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (av : Bytes × State) (entry : av ∈ ow.1.log) :
    av.1 ∈ pubPrefix x (drawn x h ow.1).pubData ∨
      av.1 ∈ build x (drawn x h ow.1) := by
  exact List.mem_append.mp (hs x h ow supported positive av entry)

/-- Bind the actual decoder's chronological table to an exact log position.
The table includes all preceding A/S/materialization entries. Neither an
empty-table decoder nor an isolated-call decoder is substituted for it. -/
theorem complete_log_decoder_origin (S : Simulator)
    (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (before pre post after : List (Bytes × State)) (av : Bytes × State)
    (position : ow.1.log = pre ++ av :: post)
    (T : Table Bytes State)
    (decoded : AspisRows40.FinalStarts.decFinal av.1
      ((before ++ pre).foldl (fun tab q => put tab q.1 q.2) T) ≠ none) :
    (before ++ ow.1.log ++ after = (before ++ pre) ++ av :: (post ++ after)) ∧
    av ∈ before ++ ow.1.log ++ after ∧
    AspisRows40.FinalStarts.decFinal av.1
      ((before ++ pre).foldl (fun tab q => put tab q.1 q.2) T) ≠ none ∧
    (av.1 ∈ pubPrefix x (drawn x h ow.1).pubData ∨
      av.1 ∈ build x (drawn x h ow.1)) := by
  have entry : av ∈ ow.1.log := by
    rw [position]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨?_, ?_, decoded,
    call_address_origin S pubPrefix build drawn hs x h ow supported positive av entry⟩
  · simp only [position, List.append_assoc, List.cons_append]
  · exact List.mem_append_left _ (List.mem_append_right _ entry)

/-- Programming introduces no unlogged decoder origins under the existing
S2 contract: its original occurrence remains in the call and complete log.
No uniform law for programmed answers is inferred from this statement. -/
theorem programmed_address_origin (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn) (hs2 : S2 S spec)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (before after : List (Bytes × State)) (av : Bytes × State)
    (programmed : av ∈ ow.1.programmed) :
    av ∈ ow.1.log ∧ av ∈ before ++ ow.1.log ++ after ∧
    (av.1 ∈ pubPrefix x (drawn x h ow.1).pubData ∨
      av.1 ∈ build x (drawn x h ow.1)) := by
  have entry := (((hs2 x h).2 ow supported positive).2 av programmed).1
  exact ⟨entry, List.mem_append_left _ (List.mem_append_right _ entry),
    call_address_origin S pubPrefix build drawn hs x h ow supported positive av entry⟩

#check @call_address_origin
#print axioms call_address_origin
#check @complete_log_decoder_origin
#print axioms complete_log_decoder_origin
#check @programmed_address_origin
#print axioms programmed_address_origin
end AspisRR.KSDomain
end
