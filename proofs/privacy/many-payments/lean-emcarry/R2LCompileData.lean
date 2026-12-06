import R2LCompilePre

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



/-- Reconstruct the compile-dependent coordinates and the literal model call.
The remaining record is an explicit parameter: this does NOT discharge its
terminal shape, inactive family/cardinality, source bytes or effect bindings.
In particular the seed's old pre/index/variant/s are ignored. -/
def fromCompilation {E : Type} [Field E]
    (seed : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (payment : I3.Payment32) (compiled : I1.Compilation) :
    ModelData AspisV8R15.ExactTowerBase.QM31Exact E :=
  let pre := I3.preOf39 (I3.canonicalEmbedding42 seed.base) compiled
  let index := I3.indexOf47 compiled
  let variant := I3.modelVariantOf48 payment
  { seed with
    pre := pre
    index := index
    variant := variant
    s := I52 seed.pivot seed.g seed.base
      (layout25 seed.pivot seed.g seed.terminalShape.toSelectedShape.toPublicShape
        seed.hfacts.pv_notin (countShape_of_family seed.pivot seed.g seed.hfacts seed.hcode))
      seed.words seed.tower seed.ext pre index variant seed.terminal seed.data
      seed.publicInput seed.history seed.domain seed.queryPoint seed.foldPoint
      seed.earlyGuard seed.traceGuard seed.guard4 seed.allocateWeights seed.allocateEvaluation }

theorem fromCompilation_binding {E : Type} [Field E]
    (seed : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (payment : I3.Payment32) (compiled : I1.Compilation) :
    CompileBinding (fromCompilation seed payment compiled) payment compiled :=
  ⟨rfl, rfl, rfl⟩

theorem fromCompilation_instance {E : Type} [Field E]
    (seed : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (payment : I3.Payment32) (compiled : I1.Compilation) :
    (fromCompilation seed payment compiled).instance_added := rfl

theorem fromCompilation_hpre {E : Type} [Field E]
    (seed : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled) :
    (fromCompilation seed payment compiled).hpre :=
  compile_hpre _ payment compiled (fromCompilation_binding seed payment compiled)
    platform returned

#print axioms fromCompilation_binding
#print axioms fromCompilation_instance
#print axioms fromCompilation_hpre
end PTOP.R2L
end
