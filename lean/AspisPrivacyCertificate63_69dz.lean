import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm
import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69dx
import AspisPrivacyCertificate63_69do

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

/-- The complete native mask streams compare from MATERIAL attachments.
Their own literal segments and seed-prefix offset are supplied internally.
ADDED synchronization is only material attachment and its initial offset;
all original rejection/exhaustion branches remain. -/
theorem native_material_mask_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    let left := eval (nativeHash68 s0 store x u)
      (streamCode false ((nativeHash68 s0 store x u) (maskFrame left_ctx left_sec.root).address) 21375 initial)
    let right := eval (nativeHash68 s0 store x v)
      (streamCode false ((nativeHash68 s0 store x v) (maskFrame right_ctx right_sec.root).address) 21375 initial)
    streamView69 left.2 = streamView69 right.2 ∧ left.1.map Prod.snd = right.1.map Prod.snd := by
  let H := nativeHash68 s0 store x u
  let H' := nativeHash68 s0 store x v
  obtain ⟨left_tail,left_mask_added⟩ := material_mask_segment69 H left_k left_enc left_w left_ctx left_sec left_store
  obtain ⟨right_tail,right_mask_added⟩ := material_mask_segment69 H' right_k right_enc right_w right_ctx right_sec right_store
  have left_join_added := segment_refine69 _ _ _ _ _ _ _ left_segment_added left_mask_added
  have right_join_added := segment_refine69 _ _ _ _ _ _ _ right_segment_added right_mask_added
  apply native_stream_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added false false _ _ 21375 initial
    _ _ _ _ left_k right_k .maskStream .maskStream 0 0 (Or.inl rfl) (Or.inl rfl)
    left_join_added right_join_added ?_ overlap_added
  simp only [List.length_append,mark_reads_length36s,List.length_singleton,offset_added]

#print axioms native_material_mask_pair69
end PTOP.AspisPrivacyCertificate62
