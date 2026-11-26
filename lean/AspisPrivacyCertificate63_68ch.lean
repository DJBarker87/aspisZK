import AspisPrivacyCertificate63_68cl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] streamCode saltsCode

/-- Equal safe stream lengths, at the literal program log interface. -/
theorem safe_stream_reads68 (H H' : Hash) (source source' : Bool) (seed seed' : State)
    (answers_left_added : ∀ a, SafeBlock67 (H a)) (answers_right_added : ∀ a, SafeBlock67 (H' a))
    (n : Nat) :
    (eval H (streamCode source seed n initial)).1.length =
      (eval H' (streamCode source' seed' n initial)).1.length := by
  simp only [streamCode_eval,reads,List.length_map]
  exact (safe_stream_shape68 H H' source source' seed seed'
    (fun _ => answers_left_added _) (fun _ => answers_right_added _) n initial initial
    safe_zero67 safe_zero67 (by decide) (by decide) rfl).2

/-- Every safe native material run has the same chronological label list,
with original binding rereads retained. No equality of roots, mask/source
seeds, payloads, addresses or oracle answers is an ADDED premise. -/
theorem safe_material_labels68 (H H' : Hash) (attempt : Nat)
    (enc enc' : Encoder480) (w w' : Witness) (ctx ctx' : Context)
    (sec sec' : Secrets) (store store' : Store)
    (answers_left_added : ∀ a, SafeBlock67 (H a)) (answers_right_added : ∀ a, SafeBlock67 (H' a)) :
    (eval (nativeLabelHash36s H) (material33 attempt enc w ctx sec store)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (material33 attempt enc' w' ctx' sec' store')).1.map (fun e => e.1.1) := by
  have safe_value_added (G : Hash) (source : Bool) (seed : State) (n : Nat)
      (safe_added : ∀ a, SafeBlock67 (G a)) :
      ∃ values, (eval G (streamCode source seed n initial)).2.value = some values := by
    rw [streamCode_eval]
    exact stream_safe67 G source seed (fun _ => safe_added _) n initial safe_zero67 (by decide)
  obtain ⟨ms,mask_added⟩ := safe_value_added H false (H (maskFrame ctx sec.root).address) 21375 answers_left_added
  obtain ⟨ms',mask_right_added⟩ := safe_value_added H' false (H' (maskFrame ctx' sec'.root).address) 21375 answers_right_added
  obtain ⟨ds,source_added⟩ := safe_value_added H true
    (H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address) 4096 answers_left_added
  obtain ⟨ds',source_right_added⟩ := safe_value_added H' true
    (H' (ExtraFrame.dSeed (H' (bindingFrame ctx').address) (H' (sourceFrame ctx' sec'.root).address)).address) 4096 answers_right_added
  rw [labelled_material_reads36s,labelled_material_reads36s]
  unfold materialReads36s materialReadsAt36s materialOptionReads36s
  dsimp only
  rw [mask_added,mask_right_added,source_added,source_right_added]
  simp only [List.map_append,markReads36s,List.map_cons,List.map_nil]
  rw [mark_labels_length68 attempt .maskStream _ _
        (safe_stream_reads68 H H' false false _ _ answers_left_added answers_right_added 21375) 0,
      mark_labels_length68 attempt .dStream _ _
        (safe_stream_reads68 H H' true true _ _ answers_left_added answers_right_added 4096) 0,
      mark_labels_length68 attempt .c1Salts _ _
        ((salt_reads_length68 H ctx sec.saltSeed 0x71).trans (salt_reads_length68 H' ctx' sec'.saltSeed 0x71).symm) 0,
      mark_labels_length68 attempt .c2Salts _ _
        ((salt_reads_length68 H ctx sec.saltSeed 0xf1).trans (salt_reads_length68 H' ctx' sec'.saltSeed 0xf1).symm) 0]

#print axioms safe_stream_reads68
#print axioms safe_material_labels68
end PTOP.AspisPrivacyCertificate62
