import AspisPrivacyCertificate63_69dt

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

/-- The actual mask rejection stream is a literal material segment, with
its exact preceding seed read. No added execution premise. -/
theorem material_mask_segment69 (H : Hash) (k : Nat) (enc : Encoder480)
    (w : Witness) (ctx : Context) (sec : Secrets) (store : Store) :
    ∃ after, (eval (nativeLabelHash36s H) (material33 k enc w ctx sec store)).1 =
      markReads36s k .maskSeed 0 [((maskFrame ctx sec.root).address,H (maskFrame ctx sec.root).address)] ++
      markReads36s k .maskStream 0
        (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21345 initial)).1 ++ after := by
  rw [labelled_material_reads36s]
  unfold materialReads36s materialReadsAt36s materialOptionReads36s
  exact ⟨_,rfl⟩

#print axioms material_mask_segment69
end PTOP.AspisPrivacyCertificate62
