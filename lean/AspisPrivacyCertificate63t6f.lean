import AspisPrivacyCertificate63t6d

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
attribute [local irreducible] guarded33 gameTree62 extendedCode62 Finset.univ toCode58 AspisRR.Round146.fresh sim62
set_option maxHeartbeats 800000
set_option maxErrors 1
/-- Expose the concrete code argument before applying either interpreter.
This equation does not normalize an execution. -/
theorem hitCode_def63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (pc : PC50) :
    hitCode62 s0 store publish0 pc = toCode58 (erase33 (extendedCode62 (withCoins50 s0 pc) store publish0)) := rfl

/-- The named sim/code equality with its code argument already exposed. -/
theorem sim_code63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    sim62 s0 store publish0 (sharedHash62 s0 store x) u =
      AspisRR.Round147.run (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x) (tapeOf58 u)
        (toCode58 (erase33 (extendedCode62 (withCoins50 s0 (jointCoins62 u)) store publish0))) := by
  have mapped := congrArg (fun p => AspisRR.Round147.run (fun b => b = s0.publicInput.pubBytes)
    (sharedHash62 s0 store x) (tapeOf58 u) p) (hitCode_def63 s0 store publish0 (jointCoins62 u))
  exact (hitCode_run62 s0 store publish0 x u).symm.trans mapped

#print axioms hitCode_def63
#print axioms sim_code63
end PTOP.AspisPrivacyCertificate62
