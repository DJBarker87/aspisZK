import AspisPrivacyCertificate63_69di
import AspisPrivacyCertificate63_68be
import AspisPrivacyCertificate63_68cb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- Every actual Good/distinct sampler answer is its physical fresh draw.
Nonsharing and nonbinding are supplied from the native block tag. ADDED
facts are original validity/width, Good, indexed read and sampler block. -/
theorem native_stream_value69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (block_added : a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream) :
    a.2 = u (.inl i) := by
  obtain ⟨nonshared_added,nonbinding_added⟩ := native_stream_sites69 s0 store x u guard_added
    precheck_added c2width_added a (List.mem_of_getElem? read_added) block_added
  exact native_nonbinding_value68 s0 store publish0 x u guard_added precheck_added c2width_added
    good_added i.val i.isLt a read_added nonshared_added nonbinding_added

/-- At the same physical position, two actual native sampler reads have
identical answers under common-inventory overlap. Selection, byte kinds,
freshness and producer values are discharged internally. No whole label
or whole-tape equality premise. ADDED indexed/block facts are local. -/
theorem native_stream_overlap69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (right_read_added : (nativeHistory68 s0 store x v)[i.val]? = some b)
    (left_block_added : a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream)
    (right_block_added : b.1.1.2.1 = .maskStream ∨ b.1.1.2.1 = .dStream)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) : a.2 = b.2 := by
  have draw_added := overlap_added _
    (native_stream_unselected69 s0 store publish0 x u guard_added i a left_read_added left_block_added)
    (native_stream_unselected69 s0 store publish0 x v guard_added i b right_read_added right_block_added)
  exact (native_stream_value69 s0 store publish0 x u guard_added precheck_added c2width_added
    left_good_added i a left_read_added left_block_added).trans
      (draw_added.trans (native_stream_value69 s0 store publish0 x v guard_added precheck_added c2width_added
        right_good_added i b right_read_added right_block_added).symm)

#print axioms native_stream_value69
#print axioms native_stream_overlap69
end PTOP.AspisPrivacyCertificate62
