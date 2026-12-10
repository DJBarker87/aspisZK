import R2LAssembly
import R2LCompileSourceConstructor
import R2LMaterialCube
import R2LAttemptSumDegree
import R2LAttemptSumValid

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.R2L
open PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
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


open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55gP
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq


/-- Seventeen literal published hypotheses at the constructed source model.
The three environment laws are deliberately absent. -/
def AllPaymentFacts (m : ModelData PTOP.Satisfier.F PTOP.Satisfier.E) : Prop :=
  TraceReadsP.TerminalShape m.pivot m.g ∧
  FamilyInactiveFacts m.pivot m.g.inactive m.Code ∧
  m.Code.card = 810 ∧
  m.instance_added ∧ m.guard ∧ m.w26 ∧ m.hpre ∧ m.geometry ∧ m.chart ∧
  m.degree ∧ m.valid ∧ m.nodes_distinct_added ∧ m.helper_balance_added ∧
  m.material_degree_added ∧ m.material_cube_clear_added ∧
  m.padding_support_added ∧ m.padding_total_added

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- Every successful translated compiler return supplies the seventeen model
hypotheses. The terminal, shifts, weights and semantic public bindings are
constructed here, rather than retained as propositions. No fixture is used.
This theorem does not assert a native attempt/observer refinement. -/
theorem all_compiled_payment_hypotheses
    (effects : Compile.SourceEffects) (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 payment compiled) :
    CompileBinding (Compile.compiledSourceModel effects payment compiled) payment compiled ∧
    AllPaymentFacts (Compile.compiledSourceModel effects payment compiled) := by
  let m := Compile.compiledSourceModel effects payment compiled
  obtain ⟨_, _, binding, h2, degree, _⟩ :=
    Compile.source_constructor_returns effects payment compiled platform returned
  have terminal : m.terminal = I3.terminal40
      (I3.terminalTransport42 m.base (I3.canonicalEmbedding42 m.base))
      (CompileB.sourceSemantic payment compiled) := rfl
  have weights : I3.PublicWeightsOnPoints42 m.g.w := PTOP.Satisfier.Native.weights_record
  have coordinates : I3.PublicShiftCoordinates42 m.g.shift := PTOP.Satisfier.Native.shift_coordinates
  have shift : I3.PublicShiftOn10_45 m.g.shift := fun point _ w j => coordinates point w j
  have publicEq := CompileB.source_semantic_spec payment compiled
  have h4 := Material.package4 m reserve trailing platform
    payment compiled returned binding _ publicEq shift terminal
  have valid := AttemptSum.valid_of_compilation_binding m payment compiled reserve
    trailing platform returned binding _ terminal publicEq shift
  have materialDegree := AttemptSum.material_degree_of_terminal_binding m _ terminal weights coordinates
  exact ⟨binding, m.terminalShape, m.hfacts, m.hcode,
    h2.instance_added, h2.guard, h2.w26, h2.hpre, h2.geometry, h2.chart,
    degree, valid, h2.nodes_distinct_added, h4.helper_balance_added,
    materialDegree, h4.material_cube_clear_added, h4.padding_support_added, h4.padding_total_added⟩

/-- Unconditional 6-field witness facts under the muted copy residual and total LogUp helper
(no `helperClear23` guard, no `reserve` assumption). -/
theorem all_compiled_payment_total_facts
    (effects : Compile.SourceEffects) (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 payment compiled) :
    let m := Compile.compiledSourceModel effects payment compiled
    m.nodes_distinct_added ∧
    (∀ lambda chi, ∑ r, PTOP.TraceValidityP.helperR m.pre m.index m.variant lambda chi r = 0) ∧
    m.material_degree_added ∧
    (∀ mat : Material4,
      let z := arithmeticColumns23 m.pivot m.g m.base
        (PTOP.ComposeArithmetic25P.layout25 m.pivot m.g m.terminalShape.toSelectedShape.toPublicShape
          m.hfacts.pv_notin (PTOP.ComposeFinal53.countShape_of_family m.pivot m.g m.hfacts m.hcode))
        m.words m.tower (canonicalRep22 m.base m.words m.tower) m.pre m.index m.variant
        (restrictMaterial21 mat)
      row14 m.g.w (LateRowsPivot.extraCoefficients m.g.order m.g.first) z.1 =
        cube 10 (oracle23 m.g (canonicalRep22 m.base m.words m.tower) m.terminal z)) ∧
    m.padding_support_added ∧
    m.padding_total_added := by
  let m := Compile.compiledSourceModel effects payment compiled
  obtain ⟨_, _, binding, h2, _, _⟩ :=
    Compile.source_constructor_returns effects payment compiled platform returned
  have terminal : m.terminal = I3.terminal40
      (I3.terminalTransport42 m.base (I3.canonicalEmbedding42 m.base))
      (CompileB.sourceSemantic payment compiled) := rfl
  have weights : I3.PublicWeightsOnPoints42 m.g.w := PTOP.Satisfier.Native.weights_record
  have coordinates : I3.PublicShiftCoordinates42 m.g.shift := PTOP.Satisfier.Native.shift_coordinates
  have shift : I3.PublicShiftOn10_45 m.g.shift := fun point _ w j => coordinates point w j
  have publicEq := CompileB.source_semantic_spec payment compiled
  have hhb := Material.helper_balance_total m platform payment compiled returned binding _ publicEq
  have hmc := Material.material_cube_total m trailing platform payment compiled returned binding _ publicEq shift terminal
  have hmd := AttemptSum.material_degree_of_terminal_binding m _ terminal weights coordinates
  have hps := Material.padding_support m
  have hpt := Material.padding_total m
  exact ⟨h2.nodes_distinct_added, hhb, hmd, hmc, hps, hpt⟩

section Headline
variable (effects : Compile.SourceEffects) (payment : I3.Payment32) (compiled : I1.Compilation)
local notation "M" => Compile.compiledSourceModel effects payment compiled

/-- Published epsilon headline for an arbitrary successful payment at its
source model. Of the twenty published hypotheses, only allocation totals and
the complete wallet product law remain premises. Oracle/OS attachment and
native identical-until-Dclear transport are separate, not inferred here. -/
theorem privacy_every_compiled_payment
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 payment compiled)
    (weights_total : ∀ material key, effects.allocateWeights material key = true)
    (evaluation_total : ∀ query, effects.allocateEvaluation query = true)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 effects.mu 190 effects.nu)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 (M).s (M).store) State (Obs62 (M).s (M).store publish0) R Q1 Q2)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    PrivacyBound M publish0 d epsPole (nativeG063 (M).s (M).store publish0 d) := by
  obtain ⟨_, _, _, _, hi, hg, hw, hp, hgeo, hc, hd, hv, hn, hh, hmd, hmc, hps, hpt⟩ :=
    all_compiled_payment_hypotheses effects payment compiled platform reserve
      trailing returned
  exact privacy_from_interfaces M ⟨hi,hg,hw,hp,hgeo,hc,hn⟩ ⟨walletKeys_added⟩
    ⟨hh,hmc,hps,hpt⟩ ⟨hd,hv,hmd,weights_total,evaluation_total⟩
    publish0 d epsPole hEps _ (fun _ => rfl)
end Headline

set_option pp.fullNames true in
#print axioms all_compiled_payment_hypotheses
set_option pp.fullNames true in
#print axioms privacy_every_compiled_payment
end PTOP.R2L
end
