import AspisPrivacyCertificate63_69dh
import AspisPrivacyCertificate63_64q

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- The actual native labelled history has the original physical-slot cap.
No input validity, Good or execution premise is added. -/
theorem native_history_length69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    (nativeHistory68 s0 store x u).length ≤ 28427056 := by
  simpa only [sim_native_history68,List.length_map] using
    sim_log_length64 s0 store (fun _ : Publication => ()) x u

/-- Two native sampler segments starting at the same physical offset have
equal answers wherever both contain a read. Segment lengths and labels
are not assumed equal. ADDED attachments are indexed source membership,
not an answer or output comparison premise. -/
theorem native_stream_segment_answers69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (offset : Nat) (left right : List (Bytes × State))
    (left_attachment_added : ∀ j e, left[j]? = some e → ∃ a,
      (nativeHistory68 s0 store x u)[offset+j]? = some a ∧ unlabelRead36s a = e ∧
        (a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream))
    (right_attachment_added : ∀ j e, right[j]? = some e → ∃ a,
      (nativeHistory68 s0 store x v)[offset+j]? = some a ∧ unlabelRead36s a = e ∧
        (a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream))
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    ∀ (j : Nat) (a b : Bytes × State), left[j]? = some a → right[j]? = some b → a.2 = b.2 := by
  intro j a b left_read_added right_read_added
  obtain ⟨aa,left_added,left_equal_added,left_block_added⟩ := left_attachment_added j a left_read_added
  obtain ⟨bb,right_added,right_equal_added,right_block_added⟩ := right_attachment_added j b right_read_added
  have range_added : offset+j < 28427056 :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.mp left_added).1 (native_history_length69 s0 store x u)
  have values_added := native_stream_overlap69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added ⟨offset+j,range_added⟩ aa bb left_added right_added
    left_block_added right_block_added overlap_added
  exact (congrArg Prod.snd left_equal_added).symm.trans
    (values_added.trans (congrArg Prod.snd right_equal_added))

#print axioms native_history_length69
#print axioms native_stream_segment_answers69
end PTOP.AspisPrivacyCertificate62
