import AspisPrivacyCertificate62u2
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The observer window budget follows from its query budget and singleton windows. -/
theorem window_post_budget63 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (x : ↥(AD57 s0 store) → State) (o : Option (Observation31 (Pi × List (Bytes × State))))
    (H : Hash) (j : J57) :
    ((eval H (post62 s0 store d x o)).1.flatMap
      (fun r => windows57 s0.publicInput.pubBytes.length j r.1)).length ≤ Q2+1256 := by
  have flat := flatMap_le_length48 (eval H (post62 s0 store d x o)).1
    (fun r => windows57 s0.publicInput.pubBytes.length j r.1) 1
    (fun r => windows_length56 s0.publicInput.pubBytes.length r.1)
  exact flat.trans (by simpa only [Nat.mul_one] using post_budget62 s0 store d x o H)

#print axioms window_post_budget63
end PTOP.AspisPrivacyCertificate62
