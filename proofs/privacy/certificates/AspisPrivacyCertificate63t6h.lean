import AspisPrivacyCertificate63t6g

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
/-- Pure simulator/result join, with the observation kept symbolic.
ADDED `raw_added` names a local interpreter equality, not a protocol row. -/
theorem sim_result63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (log : List (Bytes × State)) (o : Observation31 (Pi × List (Bytes × State)))
    (raw_added : AspisRR.Round147.run (fun b => b = s0.publicInput.pubBytes)
      (sharedHash62 s0 store x) (tapeOf58 u)
      (toCode58 (erase33 (extendedCode62 (withCoins50 s0 (jointCoins62 u)) store publish0))) = (log,some o)) :
    sim62 s0 store publish0 (sharedHash62 s0 store x) u = (log,some o) :=
  (sim_code63 s0 store publish0 x u).trans raw_added

#print axioms sim_result63
end PTOP.AspisPrivacyCertificate62
