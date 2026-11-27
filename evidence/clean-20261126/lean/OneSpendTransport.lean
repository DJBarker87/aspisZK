import OneSpendModel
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
set_option hygiene false in
local notation "S52e" => I52 pivot g base layout words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "R52e" => canonicalRep22 base words tower
set_option hygiene false in
local notation "L52e" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)
set_option hygiene false in
local notation "T52e" => I52 pivot g base L52e words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation



open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
/-- Equality transports a constant shared-oracle state without changing its quantifier. -/
theorem oneSpend_cut_transport {C D : Type} (s t : CallInputs21 C D)
    (store : Store) (v : State) (j : Nat) (eq : s = t)
    (zero : mass (uniform : Slice38 t store → ℚ)
      (CheckedCut45 t store (fun _ => v) j) = 0) :
    mass (uniform : Slice38 s store → ℚ)
      (CheckedCut45 s store (fun _ => v) j) = 0 := by
  cases eq
  exact zero

#check oneSpend_cut_transport
#print axioms oneSpend_cut_transport
end PTOP.AspisPrivacyCertificate62
end
