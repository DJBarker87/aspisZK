import AspisPrivacyCertificate63_69dw
import AspisPrivacyCertificate63_69dx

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

/-- A material entry at an attached attempt supplies its precise material
start. ADDED facts are the original entry and literal attempt segment only.
The offset increment is exactly two, including sampler failures. -/
theorem attempt_material_attachment69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store)
    (entry_added : MaterialEntry35 H (attemptData7 (backbone21 s).data k target) s.publicInput)
    (whole before after : List ((Occurrence33 × Bytes) × State))
    (attempt_added : whole = before ++ (eval (nativeLabelHash36s H) (attempt33 s k target)).1 ++ after) :
    let d := attemptData7 (backbone21 s).data k target
    ∃ material_before material_after, whole = material_before ++
      (eval (nativeLabelHash36s H) (material33 k d.encoder d.witness
        (entryContext35 H d s.publicInput entry_added) entry_added.sec entry_added.nextStore)).1 ++ material_after ∧
      material_before.length = before.length + 2 := by
  dsimp only
  obtain ⟨header,prelude_added,count_added⟩ := prelude_material_segment69 H k
    (attemptData7 (backbone21 s).data k target) s.publicInput entry_added
  change (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1 = _ at prelude_added
  rw [labelled_attempt_reads36s,prelude_added] at attempt_added
  refine ⟨before ++ header,(eval (nativeLabelHash36s H) (labelledAfter36s H s k target)).1 ++ after,
    ?_,?_⟩
  · simpa only [List.append_assoc] using attempt_added
  · simp only [List.length_append,count_added]

#print axioms attempt_material_attachment69
end PTOP.AspisPrivacyCertificate62
