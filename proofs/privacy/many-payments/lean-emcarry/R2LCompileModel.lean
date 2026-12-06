import R2LCompileData
import R2LCompileShape

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.R2L
open PTOP.AspisPrivacyCertificate62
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

open PTOP.ComposeFinal52P PTOP.ComposeFinal53
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57cP



namespace Compile
open PTOP.Satisfier
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- Residual environment and issued-record operands, listed explicitly.
These data are not claimed to be attached to the source effects. In particular
publicInput is still a parameter until the public_bytes result is bound. -/
structure Inputs where
  raw : Public F E (SemanticChallenges22 F) 10 64 22
  terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F
  allocateWeights : OpeningMaterial21 → E5 → Bool
  allocateEvaluation : Vector5 256 → Bool
  data : Nat → AttemptData
  publicInput : AspisRR.Public
  history : AspisRR.History
  earlyGuard : List Q4 → Bool
  traceGuard : PublicChallenges7 → Bool
  guard4 : PublicChallenges7 → Bool
  store : Store
  mu : PC50 → ℚ
  nu : CoinCoord50 → State → ℚ

/-- No fixture trace, public bytes or challenges occur in this construction.
The compile-dependent fields are read from the actual compiler return. -/
def model (inputs : Inputs) (payment : I3.Payment32) (compiled : I1.Compilation) :
    ModelData F E :=
  let g := publicTemplate inputs.raw
  let shape := template_terminal_shape inputs.raw
  let family := template_family inputs.raw
  let card := template_code_card
  let pre := I3.preOf39 (I3.canonicalEmbedding42 base) compiled
  let index := I3.indexOf47 compiled
  let variant := I3.modelVariantOf48 payment
  let layout := layout25 maskPivot g shape.toSelectedShape.toPublicShape
    family.pv_notin (countShape_of_family maskPivot g family card)
  { pivot := maskPivot, g := g, base := base, words := words, ext := ext, tower := tower
    pre := pre, index := index, variant := variant
    terminal := inputs.terminal, allocateWeights := inputs.allocateWeights
    allocateEvaluation := inputs.allocateEvaluation, data := inputs.data
    publicInput := inputs.publicInput, history := inputs.history
    domain := Native.domain, queryPoint := Native.queryPoint, foldPoint := nativeFoldPoint
    earlyGuard := inputs.earlyGuard, traceGuard := inputs.traceGuard, guard4 := inputs.guard4
    terminalShape := shape, Code := inactiveCode, hfacts := family, hcode := card
    store := inputs.store, mu := inputs.mu, nu := inputs.nu
    s := I52 maskPivot g base layout words tower ext pre index variant inputs.terminal
      inputs.data inputs.publicInput inputs.history Native.domain Native.queryPoint nativeFoldPoint
      inputs.earlyGuard inputs.traceGuard inputs.guard4 inputs.allocateWeights inputs.allocateEvaluation }

theorem model_binding (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    CompileBinding (model i p c) p c := ⟨rfl, rfl, rfl⟩

theorem model_instance (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    (model i p c).instance_added := rfl

theorem model_w26 (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    (model i p c).w26 := template_w26 i.raw

theorem model_hpre (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (platform : I1.PlatformWord64) (returned : I3.CompileReturn32 p c) :
    (model i p c).hpre := compile_hpre _ p c (model_binding i p c) platform returned

theorem model_geometry (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    (model i p c).geometry := template_geometry i.raw

theorem model_chart (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    (model i p c).chart := template_chart

theorem model_nodes (i : Inputs) (p : I3.Payment32) (c : I1.Compilation) :
    (model i p c).nodes_distinct_added := template_nodes i.raw

/-- The one remaining Package2 premise is explicit; no public byte equation
is inferred from the compiler return in this assembly theorem. -/
theorem model_package2 (i : Inputs) (p : I3.Payment32) (c : I1.Compilation)
    (platform : I1.PlatformWord64) (returned : I3.CompileReturn32 p c)
    (guard : PVSim.Causal.sourcePublicCheck i.publicInput = true) :
    Package2 (model i p c) :=
  ⟨model_instance i p c, guard, model_w26 i p c, model_hpre i p c platform returned,
    model_geometry i p c, model_chart i p c, model_nodes i p c⟩

#print axioms model_binding
#print axioms model_instance
#print axioms model_w26
#print axioms model_hpre
#print axioms model_geometry
#print axioms model_chart
#print axioms model_nodes
#print axioms model_package2
end Compile
end PTOP.R2L
end
