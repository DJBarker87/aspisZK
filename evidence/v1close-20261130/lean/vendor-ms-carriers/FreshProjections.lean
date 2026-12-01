import FreshUnion
import CarrierProjection
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV
open PTOP.AspisPrivacyCertificate55gP

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
namespace AdaptiveAspis


open PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


theorem fresh_output (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    (fresh (shared a i) (game a publish0 i c) (fun _ => none) u (sharedContext (shared a i) h)).output = observationIn a publish0 i (fresh (S57 (a i).s (a i).store) (gameFinite62 (a i).s (a i).store publish0 c)
      (fun _ => none) u (sharedContext (S57 (a i).s (a i).store) (restrictTable a i h))).output := by
  exact congrArg FreshResult.output (fresh_union a publish0 i h c u)

theorem fresh_reads (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    (fresh (shared a i) (game a publish0 i c) (fun _ => none) u (sharedContext (shared a i) h)).reads = ((fresh (S57 (a i).s (a i).store) (gameFinite62 (a i).s (a i).store publish0 c)
      (fun _ => none) u (sharedContext (S57 (a i).s (a i).store) (restrictTable a i h))).reads).image (addressIn a i) := by
  exact congrArg FreshResult.reads (fresh_union a publish0 i h c u)

theorem fresh_aliased (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    (fresh (shared a i) (game a publish0 i c) (fun _ => none) u (sharedContext (shared a i) h)).aliased = (fresh (S57 (a i).s (a i).store) (gameFinite62 (a i).s (a i).store publish0 c)
      (fun _ => none) u (sharedContext (S57 (a i).s (a i).store) (restrictTable a i h))).aliased := by
  exact (congrArg FreshResult.aliased (fresh_union a publish0 i h c u)).trans
    (Carrier.push_aliased _ _ _)

theorem fresh_cache_local (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State)
    (x : ↥(AD57 (a i).s (a i).store)) :
    (freshRun (shared a i) (game a publish0 i) (h,c,u)).cache (addressIn a i x) =
      (freshRun (S57 (a i).s (a i).store) (gameFinite62 (a i).s (a i).store publish0)
        (restrictTable a i h,c,u)).cache x := by
  simp only [freshRun,fresh_union,Carrier.pushResult,Carrier.push_apply _ (address_injective a i)]

theorem fresh_cache_outside (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State)
    (x : AU a) (hx : ¬ ∃ y, addressIn a i y = x) :
    (freshRun (shared a i) (game a publish0 i) (h,c,u)).cache x = none := by
  simp only [freshRun,fresh_union,Carrier.pushResult,Carrier.push_outside _ _ _ hx]

#print axioms fresh_output
#print axioms fresh_reads
#print axioms fresh_aliased
#print axioms fresh_cache_local
#print axioms fresh_cache_outside
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
