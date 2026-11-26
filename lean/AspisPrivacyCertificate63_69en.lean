import AspisPrivacyCertificate63_69eh
import AspisPrivacyCertificate63_69ek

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

/-- All prelude branches compare from entropy/material branch existence
and the reached material comparisons. ADDED facts are local branch and
material-label antecedents; the two header labels are supplied internally. -/
theorem prelude_labels_from_branches69 (H H' : Hash) (k : Nat) (d d' : AttemptData)
    (pub pub' : AspisRR.Public)
    (entropy_added : (∃ sec, getSecrets d.coins d.available = .ok sec) ↔
      (∃ sec, getSecrets d'.coins d'.available = .ok sec))
    (entry_added : Nonempty (MaterialEntry35 H d pub) ↔ Nonempty (MaterialEntry35 H' d' pub'))
    (material_added : ∀ (q : MaterialEntry35 H d pub) (q' : MaterialEntry35 H' d' pub'),
      (eval (nativeLabelHash36s H) (material33 k d.encoder d.witness
        (entryContext35 H d pub q) q.sec q.nextStore)).1.map (fun e => e.1.1) =
      (eval (nativeLabelHash36s H') (material33 k d'.encoder d'.witness
        (entryContext35 H' d' pub' q') q'.sec q'.nextStore)).1.map (fun e => e.1.1)) :
    (eval (nativeLabelHash36s H)
      (prelude33 k ⟨pub,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s H')
      (prelude33 k ⟨pub',d'.variant⟩ d'.witness d'.coins d'.encoder d'.available d'.store)).1.map (fun e => e.1.1) := by
  by_cases left_entry_added : Nonempty (MaterialEntry35 H d pub)
  · obtain ⟨q⟩ := left_entry_added
    obtain ⟨q'⟩ := entry_added.mp ⟨q⟩
    exact prelude_labels_of_material69 H H' k d d' pub pub' q q' (material_added q q')
  · have right_entry_added : ¬Nonempty (MaterialEntry35 H' d' pub') := fun h => left_entry_added (entry_added.mpr h)
    exact prelude_nonmaterial_labels_pair69 H H' k d d' pub pub' left_entry_added right_entry_added entropy_added

#print axioms prelude_labels_from_branches69
end PTOP.AspisPrivacyCertificate62
