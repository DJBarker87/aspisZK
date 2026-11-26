import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69ed
import AspisPrivacyCertificate63_69dv

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- Generic source-segment attachment and offset join. ADDED antecedents
are literal material attachments, initial offsets, mask branches and counts.
There is no native hash expansion or output-comparison premise. -/
theorem material_source_attachments69 (H H' : Hash) (left_k right_k : Nat) (left_enc right_enc : Encoder480)
    (left_w right_w : Witness) (left_ctx right_ctx : Context) (left_sec right_sec : Secrets)
    (left_store right_store : Store)
    (whole_left whole_right left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_segment_added : whole_left = left_before ++
      (eval (nativeLabelHash36s H) (material33 left_k left_enc left_w left_ctx left_sec left_store)).1 ++ left_after)
    (right_segment_added : whole_right = right_before ++
      (eval (nativeLabelHash36s H') (material33 right_k right_enc right_w right_ctx right_sec right_store)).1 ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (ms : List Nat)
    (left_mask_added : (eval H (streamCode false (H (maskFrame left_ctx left_sec.root).address) 21375 initial)).2.value = some ms)
    (right_mask_added : (eval H' (streamCode false (H' (maskFrame right_ctx right_sec.root).address) 21375 initial)).2.value = some ms)
    (count_added : (eval H (streamCode false (H (maskFrame left_ctx left_sec.root).address) 21375 initial)).1.length =
      (eval H' (streamCode false (H' (maskFrame right_ctx right_sec.root).address) 21375 initial)).1.length) :
    ∃ left_front left_tail right_front right_tail,
      whole_left = left_front ++ markReads36s left_k .dStream 0
        (eval H (streamCode true
          (H (ExtraFrame.dSeed (H (bindingFrame left_ctx).address) (H (sourceFrame left_ctx left_sec.root).address)).address)
          4096 initial)).1 ++ left_tail ∧
      whole_right = right_front ++ markReads36s right_k .dStream 0
        (eval H' (streamCode true
          (H' (ExtraFrame.dSeed (H' (bindingFrame right_ctx).address) (H' (sourceFrame right_ctx right_sec.root).address)).address)
          4096 initial)).1 ++ right_tail ∧ left_front.length = right_front.length := by
  obtain ⟨left_tail,left_source_added⟩ := material_source_segment69 H left_k left_enc left_w left_ctx left_sec left_store ms left_mask_added
  obtain ⟨right_tail,right_source_added⟩ := material_source_segment69 H' right_k right_enc right_w right_ctx right_sec right_store ms right_mask_added
  refine ⟨_,left_tail ++ left_after,_,right_tail ++ right_after,
    segment_refine69 _ _ _ _ _ _ _ left_segment_added left_source_added,
    segment_refine69 _ _ _ _ _ _ _ right_segment_added right_source_added,?_⟩
  simp only [List.length_append,mark_reads_length36s,List.length_cons,List.length_nil]
  exact source_offset69 _ _ _ _ offset_added count_added

#print axioms material_source_attachments69
end PTOP.AspisPrivacyCertificate62
