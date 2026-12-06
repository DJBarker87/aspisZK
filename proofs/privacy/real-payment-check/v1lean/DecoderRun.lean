import AspisPrivacyCertificate62n1
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
attribute [local irreducible] gameTree62 guarded33 honestCallGuarded21 Finset.univ Fintype.card S57 fresh
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

@[irreducible] def runRaw {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (c : PC50) (u : Fin 28423216 → State)
    (sigma : ↥(S57 s store) → State) :
    FreshResult ↥(AD57 s store) State (Observation31 (Pi × List (Bytes × State))) :=
  fresh (S57 s store) (gameTree62 s store publish0 c) (fun _ => none) u sigma
#print axioms runRaw
end PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
