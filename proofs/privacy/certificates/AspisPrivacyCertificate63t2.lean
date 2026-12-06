import AspisPrivacyCertificate63t1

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
/-- The exact concrete hitCode62 instance has no Round146 alias event on any joint tape. -/
theorem hitCode_noalias63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    ¬AspisRR.Round146.Alias (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) :=
  memo_noalias63 _ _ _ (erase33 (extendedCode62 (withCoins50 s0 (jointCoins62 u)) store publish0))

#print axioms hitCode_noalias63
end PTOP.AspisPrivacyCertificate62
