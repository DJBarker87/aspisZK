import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm
import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69dx
import AspisPrivacyCertificate63_69dz
import AspisPrivacyCertificate63_69dv
import AspisPrivacyCertificate63_69ee

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35 material33 streamCode

/-- Complete native source-stream comparison with material attachment.
The mask stream supplies its read count, the source offset and the other
endpoint's mask-success branch. ADDED mask_success_added is only the
left local branch; no source success or sampler safety is assumed. -/
theorem native_material_source_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (left_k right_k : Nat) (left_enc right_enc : Encoder480) (left_w right_w : Witness)
    (left_ctx right_ctx : Context) (left_sec right_sec : Secrets) (left_store right_store : Store)
    (left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_segment_added : nativeHistory68 s0 store x u = left_before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (material33 left_k left_enc left_w left_ctx left_sec left_store)).1 ++ left_after)
    (right_segment_added : nativeHistory68 s0 store x v = right_before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
        (material33 right_k right_enc right_w right_ctx right_sec right_store)).1 ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (ms : List Nat)
    (mask_success_added : (eval (nativeHash68 s0 store x u)
      (streamCode false ((nativeHash68 s0 store x u) (maskFrame left_ctx left_sec.root).address)
        21345 initial)).2.value = some ms) :
    let left := eval (nativeHash68 s0 store x u) (streamCode true ((nativeHash68 s0 store x u) (ExtraFrame.dSeed ((nativeHash68 s0 store x u) (bindingFrame left_ctx).address) ((nativeHash68 s0 store x u) (sourceFrame left_ctx left_sec.root).address)).address) 4096 initial)
    let right := eval (nativeHash68 s0 store x v) (streamCode true ((nativeHash68 s0 store x v) (ExtraFrame.dSeed ((nativeHash68 s0 store x v) (bindingFrame right_ctx).address) ((nativeHash68 s0 store x v) (sourceFrame right_ctx right_sec.root).address)).address) 4096 initial)
    streamView69 left.2 = streamView69 right.2 ∧ left.1.map Prod.snd = right.1.map Prod.snd := by
  have mask_pair_added := native_material_mask_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added left_k right_k left_enc right_enc left_w right_w left_ctx right_ctx
    left_sec right_sec left_store right_store left_before left_after right_before right_after
    left_segment_added right_segment_added offset_added overlap_added
  have right_success_added : (eval (nativeHash68 s0 store x v)
      (streamCode false ((nativeHash68 s0 store x v) (maskFrame right_ctx right_sec.root).address)
      21345 initial)).2.value = some ms :=
    (congrArg Prod.fst mask_pair_added.1).symm.trans mask_success_added
  have mask_length_added := congrArg List.length mask_pair_added.2
  simp only [List.length_map] at mask_length_added
  obtain ⟨left_front,left_tail,right_front,right_tail,left_attached_added,right_attached_added,source_offset_added⟩ :=
    material_source_attachments69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v)
      left_k right_k left_enc right_enc left_w right_w left_ctx right_ctx left_sec right_sec left_store right_store
      (nativeHistory68 s0 store x u) (nativeHistory68 s0 store x v)
      left_before left_after right_before right_after left_segment_added right_segment_added
      offset_added ms mask_success_added right_success_added mask_length_added
  exact native_stream_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added true true _ _ 4096 initial
    left_front left_tail right_front right_tail left_k right_k .dStream .dStream 0 0
    (Or.inr rfl) (Or.inr rfl) left_attached_added right_attached_added source_offset_added overlap_added

#print axioms native_material_source_pair69
end PTOP.AspisPrivacyCertificate62
