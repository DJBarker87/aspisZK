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

/-- The source stream starts four fixed reads after the material start,
in addition to the mask stream. ADDED equalities are scalar counts only. -/
theorem source_offset69 (a b m n : Nat) (offset_added : a = b) (mask_added : m = n) :
    a + (0+1+m+(0+1+1)+(0+1)) = b + (0+1+n+(0+1+1)+(0+1)) := by
  rw [offset_added,mask_added]

#print axioms source_offset69
end PTOP.AspisPrivacyCertificate62
