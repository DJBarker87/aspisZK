import AspisPrivacyCertificate63_69dv
import AspisPrivacyCertificate63_68cl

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

/-- Symbolic material label comparison. ADDED mask/source facts concern
only the two actual stream values and read counts. Salt counts and all
fixed blocks are supplied; no safety or whole-address equality premise. -/
theorem material_labels_from_counts69 (H H' : Hash) (k : Nat)
    (enc enc' : Encoder480) (w w' : Witness) (ctx ctx' : Context)
    (sec sec' : Secrets) (store store' : Store)
    (mask_value_added : (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21345 initial)).2.value = (eval H' (streamCode false (H' (maskFrame ctx' sec'.root).address) 21345 initial)).2.value)
    (mask_count_added : (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21345 initial)).1.length = (eval H' (streamCode false (H' (maskFrame ctx' sec'.root).address) 21345 initial)).1.length)
    (source_added : ∀ ms, (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21345 initial)).2.value = some ms →
      (eval H (streamCode true (H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address) 4096 initial)).2.value = (eval H' (streamCode true (H' (ExtraFrame.dSeed (H' (bindingFrame ctx').address) (H' (sourceFrame ctx' sec'.root).address)).address) 4096 initial)).2.value ∧
      (eval H (streamCode true (H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address) 4096 initial)).1.length = (eval H' (streamCode true (H' (ExtraFrame.dSeed (H' (bindingFrame ctx').address) (H' (sourceFrame ctx' sec'.root).address)).address) 4096 initial)).1.length) :
    (eval (nativeLabelHash36s H) (material33 k enc w ctx sec store)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (material33 k enc' w' ctx' sec' store')).1.map (fun e => e.1.1) := by
  have mask_labels_added := mark_labels_length68 k .maskStream _ _ mask_count_added 0
  have c1_labels_added := mark_labels_length68 k .c1Salts _ _
    ((salt_reads_length68 H ctx sec.saltSeed 0x71).trans
      (salt_reads_length68 H' ctx' sec'.saltSeed 0x71).symm) 0
  have c2_labels_added := mark_labels_length68 k .c2Salts _ _
    ((salt_reads_length68 H ctx sec.saltSeed 0xf1).trans
      (salt_reads_length68 H' ctx' sec'.saltSeed 0xf1).symm) 0
  rw [labelled_material_reads36s,labelled_material_reads36s]
  unfold materialReads36s materialReadsAt36s
  dsimp only
  cases mask_left_added : (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21345 initial)).2.value with
  | none =>
    have mask_right_added := mask_value_added.symm.trans mask_left_added
    simp only [materialOptionReads36s,mask_left_added,mask_right_added,List.map_append,
      markReads36s,List.map_cons,List.map_nil,mask_labels_added]
  | some ms =>
    have mask_right_added := mask_value_added.symm.trans mask_left_added
    obtain ⟨source_value_added,source_count_added⟩ := source_added ms mask_left_added
    have source_labels_added := mark_labels_length68 k .dStream _ _ source_count_added 0
    cases source_left_added : (eval H (streamCode true (H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address) 4096 initial)).2.value with
    | none =>
      have source_right_added := source_value_added.symm.trans source_left_added
      simp only [materialOptionReads36s,mask_left_added,mask_right_added,source_left_added,source_right_added,
        List.map_append,markReads36s,List.map_cons,List.map_nil,mask_labels_added,source_labels_added]
    | some ds =>
      have source_right_added := source_value_added.symm.trans source_left_added
      simp only [materialOptionReads36s,mask_left_added,mask_right_added,source_left_added,source_right_added,
        List.map_append,markReads36s,List.map_cons,List.map_nil,mask_labels_added,source_labels_added,
        c1_labels_added,c2_labels_added]

#print axioms material_labels_from_counts69
end PTOP.AspisPrivacyCertificate62
