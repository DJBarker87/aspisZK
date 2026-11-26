import AspisPrivacyCertificate63_69ai

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Material always begins with its actual root-seed read, including sampler
exhaustion. No success or probability hypothesis is needed. -/
theorem material_mask_member69 (H : Hash) (enc : Encoder) (w : Witness)
    (c : Context) (sec : Secrets) (store : Store) :
    maskFrame c sec.root ∈ (material H enc w c sec store).trace := by
  rw [material_events]
  exact List.mem_cons_self

#print axioms material_mask_member69
end PTOP.AspisPrivacyCertificate62
