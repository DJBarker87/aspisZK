import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm
import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69dx
import AspisPrivacyCertificate63_69ea
import AspisPrivacyCertificate63_69eb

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

/-- All native MATERIAL labels compare from their initial attachments
and offsets. Both complete rejection streams and the source-phase offset
are supplied internally. ADDED attachments/offset name material boundaries;
no whole-call label, whole-tape or output equality premise. -/
theorem native_material_labels69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (k : Nat) (left_enc right_enc : Encoder480) (left_w right_w : Witness)
    (left_ctx right_ctx : Context) (left_sec right_sec : Secrets) (left_store right_store : Store)
    (left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_segment_added : nativeHistory68 s0 store x u = left_before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (material33 k left_enc left_w left_ctx left_sec left_store)).1 ++ left_after)
    (right_segment_added : nativeHistory68 s0 store x v = right_before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
        (material33 k right_enc right_w right_ctx right_sec right_store)).1 ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (material33 k left_enc left_w left_ctx left_sec left_store)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (material33 k right_enc right_w right_ctx right_sec right_store)).1.map (fun e => e.1.1) := by
  have mask_pair_added := native_material_mask_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added k k left_enc right_enc left_w right_w left_ctx right_ctx
    left_sec right_sec left_store right_store left_before left_after right_before right_after
    left_segment_added right_segment_added offset_added overlap_added
  apply material_labels_from_counts69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v)
    k left_enc right_enc left_w right_w left_ctx right_ctx left_sec right_sec left_store right_store
  · exact congrArg Prod.fst mask_pair_added.1
  · simpa only [List.length_map] using congrArg List.length mask_pair_added.2
  · intro ms mask_success_added
    have source_pair_added := native_material_source_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added k k left_enc right_enc left_w right_w left_ctx right_ctx
      left_sec right_sec left_store right_store left_before left_after right_before right_after
      left_segment_added right_segment_added offset_added overlap_added ms mask_success_added
    refine ⟨congrArg Prod.fst source_pair_added.1,?_⟩
    simpa only [List.length_map] using congrArg List.length source_pair_added.2

#print axioms native_material_labels69
end PTOP.AspisPrivacyCertificate62
