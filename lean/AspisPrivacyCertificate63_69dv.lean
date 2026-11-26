import AspisPrivacyCertificate63_69du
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
attribute [local irreducible] attempt33

/-- Once the mask stream reaches the source phase, the COMPLETE source
rejection stream is a literal segment. ADDED mask_added is its actual
mask-success branch, without any cross-run premise. -/
theorem material_source_segment69 (H : Hash) (k : Nat) (enc : Encoder480)
    (w : Witness) (ctx : Context) (sec : Secrets) (store : Store)
    (ms : List Nat)
    (mask_added : (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21375 initial)).2.value = some ms) :
    ∃ after, (eval (nativeLabelHash36s H) (material33 k enc w ctx sec store)).1 =
      (markReads36s k .maskSeed 0 [((maskFrame ctx sec.root).address,H (maskFrame ctx sec.root).address)] ++
      markReads36s k .maskStream 0
        (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21375 initial)).1 ++
      markReads36s k .sourceBinding 0
        [((sourceFrame ctx sec.root).address,H (sourceFrame ctx sec.root).address),
         ((bindingFrame ctx).address,H (bindingFrame ctx).address)] ++
      markReads36s k .dSeed 0
        [((ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address,
          H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address)]) ++
      markReads36s k .dStream 0
        (eval H (streamCode true
          (H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address)
          4096 initial)).1 ++ after := by
  rw [labelled_material_reads36s]
  unfold materialReads36s materialReadsAt36s
  dsimp only
  rw [mask_added]
  exact material_option_source_segment69 k _ _ _ _ _ _ _ ms _

#print axioms material_source_segment69
end PTOP.AspisPrivacyCertificate62
