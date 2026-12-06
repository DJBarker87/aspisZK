import AspisPrivacyCertificate63_69dw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 material33

/-- Material-label comparison transports through the exact two-read
prelude header. ADDED entries and material_added are local source/list
facts, without any native stability or output premise. -/
theorem prelude_labels_of_material69 (H H' : Hash) (k : Nat) (d d' : AttemptData)
    (pub pub' : AspisRR.Public) (left_entry_added : MaterialEntry35 H d pub)
    (right_entry_added : MaterialEntry35 H' d' pub')
    (material_added :
      (eval (nativeLabelHash36s H) (material33 k d.encoder d.witness
        (entryContext35 H d pub left_entry_added) left_entry_added.sec left_entry_added.nextStore)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (material33 k d'.encoder d'.witness
        (entryContext35 H' d' pub' right_entry_added) right_entry_added.sec right_entry_added.nextStore)).1.map (fun e => e.1.1)) :
    (eval (nativeLabelHash36s H)
      (prelude33 k ⟨pub,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s H')
      (prelude33 k ⟨pub',d'.variant⟩ d'.witness d'.coins d'.encoder d'.available d'.store)).1.map (fun e => e.1.1) := by
  rw [entry_context_values36s,entry_context_values36s] at material_added
  rw [labelled_prelude_reads36s,labelled_prelude_reads36s,left_entry_added.secrets,right_entry_added.secrets]
  dsimp only
  have left_reservation_added : reserve (H pub.pubBytes) left_entry_added.sec.nonce d.store =
      some left_entry_added.nextStore := left_entry_added.reservation
  have right_reservation_added : reserve (H' pub'.pubBytes) right_entry_added.sec.nonce d'.store =
      some right_entry_added.nextStore := right_entry_added.reservation
  rw [left_reservation_added,right_reservation_added]
  simpa only [List.map_append,List.map_cons,List.map_nil] using
    congrArg (fun xs => [(k,Block33.statement,0),(k,Block33.precommit,0)] ++ xs) material_added

#print axioms prelude_labels_of_material69
end PTOP.AspisPrivacyCertificate62
