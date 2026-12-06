import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- COMPLETE native rejection-stream comparison under inventory overlap.
The only ADDED synchronization facts are literal marked-segment attachments
and equality of their starting offsets. Stream lengths, results, candidate
acceptance, cursor equality, label equality, answer equality and tape
equality are not assumed. No concrete publishing fixture is evaluated. -/
theorem native_stream_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (source source' : Bool) (seed seed' : State) (n : Nat) (cursor : Cursor)
    (left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_attempt right_attempt : Nat) (left_block right_block : Block33)
    (left_start right_start : Nat)
    (left_block_added : left_block = .maskStream ∨ left_block = .dStream)
    (right_block_added : right_block = .maskStream ∨ right_block = .dStream)
    (left_segment_added : nativeHistory68 s0 store x u = left_before ++
      markReads36s left_attempt left_block left_start
        (eval (nativeHash68 s0 store x u) (streamCode source seed n cursor)).1 ++ left_after)
    (right_segment_added : nativeHistory68 s0 store x v = right_before ++
      markReads36s right_attempt right_block right_start
        (eval (nativeHash68 s0 store x v) (streamCode source' seed' n cursor)).1 ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    let left := eval (nativeHash68 s0 store x u) (streamCode source seed n cursor)
    let right := eval (nativeHash68 s0 store x v) (streamCode source' seed' n cursor)
    streamView69 left.2 = streamView69 right.2 ∧ left.1.map Prod.snd = right.1.map Prod.snd := by
  let left := eval (nativeHash68 s0 store x u) (streamCode source seed n cursor)
  let right := eval (nativeHash68 s0 store x v) (streamCode source' seed' n cursor)
  have left_attachment_added := marked_stream_attachment69 _ left_before left_after
    left_attempt left_block left_start left.1 left_segment_added left_block_added
  have right_attachment_added := marked_stream_attachment69 _ right_before right_after
    right_attempt right_block right_start right.1 right_segment_added right_block_added
  have aligned_right_added : ∀ j e, right.1[j]? = some e → ∃ a,
      (nativeHistory68 s0 store x v)[left_before.length+j]? = some a ∧ unlabelRead36s a = e ∧
        (a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream) := by
    rw [offset_added]
    exact right_attachment_added
  have answers_added := native_stream_segment_answers69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added left_before.length left.1 right.1
    left_attachment_added aligned_right_added overlap_added
  exact programPair_eval69 _ (nativeHash68 s0 store x u) (nativeHash68 s0 store x v) _ _
    (stream_program_pair69 source source' seed seed' n cursor) answers_added

#print axioms native_stream_pair69
end PTOP.AspisPrivacyCertificate62
