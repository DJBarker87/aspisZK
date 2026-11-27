import AspisPrivacyCertificate63t6a

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
open PTOP.AspisPrivacyCertificate58dP
open AspisV8PairedCommitment
open PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeFactor38P
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate58dP PTOP.ComposeWidths35P
attribute [local irreducible] guarded33 gameTree62 extendedCode62 Finset.univ
set_option maxHeartbeats 800000
/-- The entire extended call retains the branch's source-address support. -/
theorem extended_support63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) :
    ComposeP.addresses 28427056 (erase33 (extendedCode62 (withCoins50 s0 c) store publish0)) ⊆ AD57 s0 store := by
  unfold extendedCode62
  rw [addresses_outputProgram62,erase_honest38]
  exact (source_cover35 (withCoins50 s0 c) store).trans (sourceAddresses_sub57 s0 store c)

#print axioms extended_support63
end PTOP.AspisPrivacyCertificate62
