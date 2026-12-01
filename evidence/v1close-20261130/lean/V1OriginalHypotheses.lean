import SatEpsFinal
import AdaptiveAspisStatement
import PrivacyChainAdaptive
import V1PublicView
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

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

structure OriginalHypotheses (a : AspisData pivot F E) : Prop where
  instance_added : a.s = (I52 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower a.ext a.pre a.index a.variant a.terminal a.data a.publicInput a.history a.domain a.queryPoint a.foldPoint a.earlyGuard a.traceGuard a.guard4 a.allocateWeights a.allocateEvaluation)
  guard : sourcePublicCheck a.publicInput = true
  w26 : ∀ x, a.g.w 26 x = 0
  hpre : a.pre ∈ typedColumns a.base
  geometry : GeoPoint52 a.g a.base a.queryPoint
  chart : ChartPoint52 a.domain a.queryPoint
  degree : ∀ pc : (↥(AD57 a.s a.store) → State) × PC50, ∀ c, specPassT pivot a.base (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (withCoins50 a.s pc.2) a.store c)
      (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g)) →
      terminalDegree a.terminal (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (withCoins50 a.s pc.2) a.store c)
  valid : ∀ pc : (↥(AD57 a.s a.store) → State) × PC50, PTOP.ComposeFinalW.validCov pivot a.base (ConcreteSources.aSource a.base 10)
      (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g)) a.terminal
      (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
      (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint (withCoins50 a.s pc.2) a.store)
      (CovPrefix37 (withCoins50 a.s pc.2) a.store) (fun tc => ¬ poleTC45 (withCoins50 a.s pc.2) a.store (canonicalRep22 a.base a.words a.tower) a.pre a.index a.variant tc)
      (W42 pivot a.g (canonicalRep22 a.base a.words a.tower) a.ext a.pre a.index a.variant a.queryPoint a.foldPoint (withCoins50 a.s pc.2) a.store)
  nodes_distinct_added : Function.Injective a.g.nodes
  helper_balance_added : ∀ lambda chi, helperClear23 a.pre a.index a.variant lambda chi →
    ∑ r, TraceValidityP.helperR a.pre a.index a.variant lambda chi r = 0
  material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 a.g (canonicalRep22 a.base a.words a.tower) a.terminal
      (arithmeticColumns23 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower (canonicalRep22 a.base a.words a.tower)
        a.pre a.index a.variant (restrictMaterial21 mat)))
  material_cube_clear_added : ∀ mat : Material4,
    let z := arithmeticColumns23 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower (canonicalRep22 a.base a.words a.tower)
      a.pre a.index a.variant (restrictMaterial21 mat)
    helperClear23 a.pre a.index a.variant (canonicalRep22 a.base a.words a.tower z.2.lambda)
      (canonicalRep22 a.base a.words a.tower z.2.chi) →
    row14 a.g.w (LateRowsPivot.extraCoefficients a.g.order a.g.first) z.1 =
      cube 10 (oracle23 a.g (canonicalRep22 a.base a.words a.tower) a.terminal z)
  padding_support_added : ∀ (ready : Ready21) i,
    (padding23 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower (canonicalRep22 a.base a.words a.tower) ready).active i = true →
    canonicalRep22 a.base a.words a.tower
      ((padding23 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower (canonicalRep22 a.base a.words a.tower) ready).values i) = 0
  padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 a.base a.words a.tower
      ((padding23 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower (canonicalRep22 a.base a.words a.tower) ready).values i)) = 0
  weights_total : ∀ m k, a.allocateWeights m k = true
  evaluation_total : ∀ q, a.allocateEvaluation q = true

/-- The original twenty bundles, expanded above, supply the additional
shape and checked-cut facts used by the union-carrier theorem. -/
theorem original_to_statement (a : AspisData pivot F E) (h : OriginalHypotheses a)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) : StatementHypotheses a epsPole := by
  have guardS : sourcePublicCheck a.s.publicInput = true := by
    rw [h.instance_added]
    exact h.guard
  have precheckS : publicPrecheck21 a.s = true := by
    rw [h.instance_added]
    exact precheck52 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower (canonicalRep22 a.base a.words a.tower) a.ext a.pre a.index a.variant a.terminal
      a.data a.publicInput a.history a.domain a.queryPoint a.foldPoint a.earlyGuard a.traceGuard a.guard4
      a.allocateWeights a.allocateEvaluation h.guard
  have widthS : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 a.s).encodeC2 r hs i).length = 128 := by
    rw [h.instance_added]
    exact c2width52 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower (canonicalRep22 a.base a.words a.tower) a.ext a.pre a.index a.variant a.terminal
      a.data a.publicInput a.history a.domain a.queryPoint a.foldPoint a.earlyGuard a.traceGuard a.guard4
      a.allocateWeights a.allocateEvaluation
  have widthCoins : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 a.s pc)).encodeC2 r hs i).length = 128 := by
    intro pc r hs i
    exact widthS r hs i
  have variantS : a.s.variant = 2 := by rw [h.instance_added]; rfl
  have witness : PTOP.ComposeCheckZero.witnessValidClear_added pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower a.pre a.index a.variant a.terminal :=
    ⟨h.nodes_distinct_added, h.helper_balance_added, h.material_degree_added, h.material_cube_clear_added,
      h.padding_support_added, h.padding_total_added⟩
  have allocation : PTOP.ComposeCheckZero.allocation_total_added a.allocateWeights a.allocateEvaluation :=
    ⟨h.weights_total, h.evaluation_total⟩
  have hChk : ∀ pc : (↥(AD57 a.s a.store) → State) × PC50, ∀ j : Fin 8,
      mass (uniform : Slice38 (withCoins50 a.s pc.2) a.store → ℚ)
        (fun x => CheckedCut45 (withCoins50 a.s pc.2) a.store
          (fun _ => pc.1 (anchor57 a.s a.store)) j.val x) ≤ epsPole := by
    intro pc j
    have hi : withCoins50 a.s pc.2 = I52 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower a.ext a.pre a.index a.variant a.terminal
        (fun k => if hk : k < 8 then { a.data k with coins := coinsOf50 pc.2 ⟨k,hk⟩ } else a.data k)
        a.publicInput a.history a.domain a.queryPoint a.foldPoint a.earlyGuard a.traceGuard a.guard4 a.allocateWeights a.allocateEvaluation := by
      exact (congrArg (fun t => withCoins50 t pc.2) h.instance_added).trans
        (instance_withCoins62 pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower a.ext a.pre a.index a.variant a.terminal
        a.data a.publicInput a.history a.domain a.queryPoint a.foldPoint a.earlyGuard a.traceGuard a.guard4
        a.allocateWeights a.allocateEvaluation pc.2)
    have hz : mass (uniform : Slice38 (withCoins50 a.s pc.2) a.store → ℚ)
        (fun x => CheckedCut45 (withCoins50 a.s pc.2) a.store
          (fun _ => pc.1 (anchor57 a.s a.store)) j.val x) = 0 := by
      apply oneSpend_cut_transport (withCoins50 a.s pc.2) _ a.store (pc.1 (anchor57 a.s a.store)) j.val hi
      exact (oneSpend_uniform_enum _ _ _).trans (PTOP.ComposeCheckZero.checked_cut_mass_zero_clear
        pivot a.g a.base (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower a.ext a.pre a.index a.variant a.terminal
        (fun k => if hk : k < 8 then { a.data k with coins := coinsOf50 pc.2 ⟨k,hk⟩ } else a.data k)
        a.publicInput a.history a.domain a.queryPoint a.foldPoint a.earlyGuard a.traceGuard a.guard4
        a.allocateWeights a.allocateEvaluation witness allocation (a.store := a.store)
        (sigma := fun _ => pc.1 (anchor57 a.s a.store)) (j := j.val))
    exact hz.le.trans hEps
  exact {
    instance_added := h.instance_added
    guard := h.guard
    w26 := h.w26
    hpre := h.hpre
    geometry := h.geometry
    chart := h.chart
    degree := h.degree
    valid := h.valid
    nodes_distinct_added := h.nodes_distinct_added
    helper_balance_added := h.helper_balance_added
    material_degree_added := h.material_degree_added
    material_cube_clear_added := h.material_cube_clear_added
    padding_support_added := h.padding_support_added
    padding_total_added := h.padding_total_added
    weights_total := h.weights_total
    evaluation_total := h.evaluation_total
    hChk := hChk
    hvar := variantS
    c2width := widthCoins
    guard_added := guardS
    precheck_added := precheckS
    c2width_added := widthS }

#print axioms original_to_statement
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
