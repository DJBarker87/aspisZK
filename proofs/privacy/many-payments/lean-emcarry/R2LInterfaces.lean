import SatEpsFinal
import ValidJoin49ay
import Never38m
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

/- The three dependent shape fields are obligations, not globally inhabited constants. -/
structure ModelData (F E : Type) [Field F] [Field E] where
  pivot : Fin 10 → Bool
  g : Public F E (SemanticChallenges22 F) 10 64 22
  base : Subfield F
  words : CanonicalWords18 base
  ext : E5 ≃ₑ E
  tower : TowerBasis base
  pre : Columns F 10
  index : Nat
  variant : R0P.Variant
  terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F
  allocateWeights : OpeningMaterial21 → E5 → Bool
  allocateEvaluation : Vector5 256 → Bool
  data : Nat → AttemptData
  publicInput : AspisRR.Public
  history : AspisRR.History
  domain : Nat → F × F
  queryPoint : Nat → F × F
  foldPoint : Nat → E × E
  earlyGuard : List Q4 → Bool
  traceGuard : PublicChallenges7 → Bool
  guard4 : PublicChallenges7 → Bool
  terminalShape : TraceReadsP.TerminalShape pivot g
  Code : Finset (Fin 10 → Bool)
  hfacts : FamilyInactiveFacts pivot g.inactive Code
  hcode : Code.card = 810
  store : Store
  s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)
  mu : PC50 → ℚ
  nu : CoinCoord50 → State → ℚ

namespace ModelData
variable {F E : Type} [Field F] [Field E]

def instance_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  s = (I52 pivot g base (layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)) words tower ext pre index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)

def guard (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  sourcePublicCheck publicInput = true

def w26 (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ x, g.w 26 x = 0

def hpre (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  pre ∈ typedColumns base

def geometry (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  GeoPoint52 g base queryPoint

def chart (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ChartPoint52 domain queryPoint

def degree (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g (canonicalRep22 base words tower) ext queryPoint foldPoint (withCoins50 s pc.2) store c)
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
        terminalDegree terminal (issued42 g (canonicalRep22 base words tower) ext queryPoint foldPoint (withCoins50 s pc.2) store c)

def valid (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ pc : (↥(AD57 s store) → State) × PC50, PTOP.ComposeFinalW.validCov pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g (canonicalRep22 base words tower) ext queryPoint foldPoint (withCoins50 s pc.2) store)
        (CovPrefix37 (withCoins50 s pc.2) store) (fun tc => ¬ poleTC45 (withCoins50 s pc.2) store (canonicalRep22 base words tower) pre index variant tc)
        (W42 pivot g (canonicalRep22 base words tower) ext pre index variant queryPoint foldPoint (withCoins50 s pc.2) store)

def nodes_distinct_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  Function.Injective g.nodes

def helper_balance_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ lambda chi, helperClear23 pre index variant lambda chi →
      ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0

def material_degree_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ (mat : Material4) alpha,
      Degree27 10 alpha (oracle23 g (canonicalRep22 base words tower) terminal
        (arithmeticColumns23 pivot g base (layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)) words tower (canonicalRep22 base words tower)
          pre index variant (restrictMaterial21 mat)))

def material_cube_clear_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ mat : Material4,
      let z := arithmeticColumns23 pivot g base (layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)) words tower (canonicalRep22 base words tower)
        pre index variant (restrictMaterial21 mat)
      helperClear23 pre index variant (canonicalRep22 base words tower z.2.lambda)
        (canonicalRep22 base words tower z.2.chi) →
      row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
        cube 10 (oracle23 g (canonicalRep22 base words tower) terminal z)

def padding_support_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ (ready : Ready21) i,
      (padding23 pivot g base (layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)) words tower (canonicalRep22 base words tower) ready).active i = true →
      canonicalRep22 base words tower
        ((padding23 pivot g base (layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)) words tower (canonicalRep22 base words tower) ready).values i) = 0

def padding_total_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ ready : Ready21,
      (∑ i, canonicalRep22 base words tower
        ((padding23 pivot g base (layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)) words tower (canonicalRep22 base words tower) ready).values i)) = 0

def weights_total (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ m k, allocateWeights m k = true

def evaluation_total (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  ∀ q, allocateEvaluation q = true

def walletKeys_added (m : ModelData F E) : Prop :=
  let pivot := m.pivot
  let g := m.g
  let base := m.base
  let words := m.words
  let ext := m.ext
  let tower := m.tower
  let pre := m.pre
  let index := m.index
  let variant := m.variant
  let terminal := m.terminal
  let allocateWeights := m.allocateWeights
  let allocateEvaluation := m.allocateEvaluation
  let data := m.data
  let publicInput := m.publicInput
  let history := m.history
  let domain := m.domain
  let queryPoint := m.queryPoint
  let foldPoint := m.foldPoint
  let earlyGuard := m.earlyGuard
  let traceGuard := m.traceGuard
  let guard4 := m.guard4
  let terminalShape := m.terminalShape
  let Code := m.Code
  let hfacts := m.hfacts
  let hcode := m.hcode
  let store := m.store
  let s := m.s
  let mu := m.mu
  let nu := m.nu
  KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu

end ModelData

structure Package2 {F E : Type} [Field F] [Field E] (m : ModelData F E) : Prop where
  instance_added : m.instance_added
  guard : m.guard
  w26 : m.w26
  hpre : m.hpre
  geometry : m.geometry
  chart : m.chart
  nodes_distinct_added : m.nodes_distinct_added

structure Package3 {F E : Type} [Field F] [Field E] (m : ModelData F E) : Prop where
  walletKeys_added : m.walletKeys_added

structure Package4 {F E : Type} [Field F] [Field E] (m : ModelData F E) : Prop where
  helper_balance_added : m.helper_balance_added
  material_cube_clear_added : m.material_cube_clear_added
  padding_support_added : m.padding_support_added
  padding_total_added : m.padding_total_added

structure Package5 {F E : Type} [Field F] [Field E] (m : ModelData F E) : Prop where
  degree : m.degree
  valid : m.valid
  material_degree_added : m.material_degree_added
  weights_total : m.weights_total
  evaluation_total : m.evaluation_total

/-- Exactly the emitted OS entry. It has NO oracle or random tape argument. -/
def sourceEntry (payment : I3.Payment32) (compiled : I1.Compilation)
    (directory : std.path.PathBuf)
    (keys : Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U8 32#usize) 8#usize) :=
  ProverAspis.publication_binding.prove_payment_for_publication_os payment compiled directory keys

/-- The generic emitted retry core permits explicit interpretations of these
interfaces. This data is not evidence of attachment to HostSha256/OsEntropy. -/
structure CoreHarness where
  digest : ProverAspis.aspis_core.digest.Digest32 Hash
  provider : ProverAspis.prover.AttemptSecretsProvider PC50
  nonceStore : ProverAspis.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store

/-- Exact translated core, not a hand transcription of its body. -/
def translatedCore (h : CoreHarness) (payment : I3.Payment32) (compiled : I1.Compilation)
    (coins : PC50) (oracle : Hash) (store : Store) :=
  ProverAspis.prover.prove_masked_retrying_from_timed_with_digest h.digest h.provider h.nonceStore
    ProverAspis.prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
    (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2 oracle store coins ()

abbrev CoreResult := Aeneas.Std.Result
  ((Aeneas.Std.core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) ×
    Store × PC50 × ProverAspis.prover.CoreCheck)

/-- Exact result equation for all coins and oracle answers, including failures.
The encoder is an UNIMPLEMENTED interface owned by package 6, not a serializer axiom.
This result equation alone does not transport an adaptive-oracle game. -/
def CoreRefinement {F E : Type} [Field F] [Field E] (m : ModelData F E)
    (h : CoreHarness) (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → CoreResult) : Prop :=
  ∀ pc oracle store, translatedCore h payment compiled pc oracle store =
    encode pc (eval oracle (honestCallGuarded21 (withCoins50 m.s pc) store)).2

/-- This is the binding actually determined by the compiler return. Full
public serialization, terminal and guards are separate package obligations. -/
def CompileBinding {E : Type} [Field E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (payment : I3.Payment32) (compiled : I1.Compilation) : Prop :=
  m.pre = I3.preOf39 (I3.canonicalEmbedding42 m.base) compiled ∧
  m.index = I3.indexOf47 compiled ∧ m.variant = I3.modelVariantOf48 payment

/-- Full observer-event equality, not inferred from CoreRefinement. Package 6
must construct the source experiment with the same adaptive shared oracle,
reads, refusals, retries and publication encoding before inhabiting this. -/
def ExperimentRefinement {F E : Type} [Field F] [Field E]
    (m : ModelData F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop :=
  ∀ v, sourceGame v = nativeG063 m.s m.store publish0 d v

/-- Successful pure-tape provider binding for the generic core. This is not
an assertion about OsEntropy or filesystem-backed PublicationSecrets. -/
def ProviderBinding (h : CoreHarness)
    (secrets : PC50 → Nat → ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) : Prop :=
  ∀ pc (k : Aeneas.Std.Usize), k.val < 8 →
    h.provider.attempt_secrets pc k = Aeneas.Std.Result.ok
      (Aeneas.Std.core.result.Result.Ok (secrets pc k.val), pc)

abbrev AttemptCoreResult := Aeneas.Std.Result
  ((Aeneas.Std.core.result.Result
    ((Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × ProverAspis.prover.MaskedFixtureAudit)
    ProverAspis.verifier.Error) × Store × ProverAspis.prover.CoreCheck)

/-- Full reached attempt interface. All error outcomes and mutated stores are
retained in the source result. Package 5 must establish the concrete encoder,
not infer this equality from the reached sumcheck self-check lemmas. -/
def AttemptRefinement {F E : Type} [Field F] [Field E] (m : ModelData F E)
    (h : CoreHarness) (payment : I3.Payment32) (compiled : I1.Compilation)
    (secrets : PC50 → Nat → ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (encodeAttempt : Nat → AttemptResult21 → AttemptCoreResult) : Prop :=
  ∀ pc oracle store k, k < 8 →
    ProverAspis.prover.prove_masked_attempt_timed_with_digest h.digest h.nonceStore
      ProverAspis.prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2 oracle
      (secrets pc k) store () =
    encodeAttempt k (eval oracle (attemptCode21 (withCoins50 m.s pc) k store)).2

structure Package6 {F E : Type} [Field F] [Field E]
    (m : ModelData F E) (h : CoreHarness) (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → CoreResult)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop where
  core : CoreRefinement m h payment compiled encode
  experiment : ExperimentRefinement m publish0 d sourceGame

/-- Lead ruling 20:25: an explicit property of the interpretation, never a
standard-library row. This is MODEL callback success; native reached allocation
availability is NativeAllocationSuccess below. Filesystem and durable-store
failures are NOT excluded. -/
def AllocationSuccess {F E : Type} [Field F] [Field E] (m : ModelData F E) : Prop :=
  m.weights_total ∧ m.evaluation_total

/-- Independent wallet/entropy coordinate law of the selected interpretation.
It is not inferred from payment compilation or from an exported fixture. -/
def WalletSamplingLaw {F E : Type} [Field F] [Field E] (m : ModelData F E) : Prop :=
  m.walletKeys_added

/-- Named OS random-oracle/tape attachment at the observer-experiment boundary.
The two arguments must be the native and explicitly interpreted executions of
THE SAME source program, with the same filesystem failures and post-pack checks.
This is an environmental idealization assumption, not the core/model refinement.
Neither experiment is constructed by this definition. In particular a caller
cannot claim source attachment merely by choosing both arguments to be the model.
The current emission has no occurrence-indexed OS state, so the lower-level
occurrence-preserving external-call interpretation remains a package obligation. -/
def OSRandomnessAttachment {Sample : Type}
    (interpretedSource nativeSource : Sample → Bool) : Prop :=
  ∀ v, nativeSource v = interpretedSource v

/-- Failure-inclusive replacement for the success-only ProviderBinding.
An algorithm may return a source error, panic or divergence; the equation keeps
that outer Result. The state here is the normalized tape, not the native
PublicationSecrets.entered/cursor state, whose abstraction remains owed. -/
abbrev ProviderAlgorithm := PC50 → Nat → Aeneas.Std.Result
  (Aeneas.Std.core.result.Result
    ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets ProverAspis.verifier.Error)

def ProviderComputationBinding (h : CoreHarness) (algorithm : ProviderAlgorithm) : Prop :=
  ∀ pc (k : Aeneas.Std.Usize), k.val < 8 →
    h.provider.attempt_secrets pc k = (do
      let result ← algorithm pc k.val
      Aeneas.Std.Result.ok (result, pc))

/-- A timed attempt is reached only after the provider has succeeded. -/
def SuccessfulAttemptRefinement {F E : Type} [Field F] [Field E] (m : ModelData F E)
    (h : CoreHarness) (payment : I3.Payment32) (compiled : I1.Compilation)
    (algorithm : ProviderAlgorithm) (encodeAttempt : Nat → AttemptResult21 → AttemptCoreResult) : Prop :=
  ∀ pc oracle store k secret, k < 8 →
    algorithm pc k = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok secret) →
    ProverAspis.prover.prove_masked_attempt_timed_with_digest h.digest h.nonceStore
      ProverAspis.prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2 oracle secret store () =
    encodeAttempt k (eval oracle (attemptCode21 (withCoins50 m.s pc) k store)).2

/-- Provider errors terminate before hash reads or nonce-store mutation. Several
model terminal tags may encode the same source error; no inverse is asserted. -/
def ProviderFailureRefinement {F E : Type} [Field F] [Field E] (m : ModelData F E)
    (algorithm : ProviderAlgorithm) (fatal : Terminal21 → ProverAspis.verifier.Error) : Prop :=
  ∀ pc oracle store k error, k < 8 →
    algorithm pc k = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err error) →
    ∃ why, fatal why = error ∧
      eval oracle (attemptCode21 (withCoins50 m.s pc) k store) = ([], ⟨store, .terminal why⟩)

/-- Additional source/public/terminal bindings requested by package 4. These
are mathematical binding obligations, never standard-library assumptions. -/
structure MaterialSourceBinding {E : Type} [Field E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (payment : I3.Payment32) (compiled : I1.Compilation) (sp : I3.DigestPublic) : Prop where
  public_eq : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
    (I3.publicOf32 payment compiled) = Aeneas.Std.Result.ok sp
  shift : I3.PublicShiftOn10_45 m.g.shift
  terminal_eq : m.terminal = I3.terminal40
    (I3.terminalTransport42 m.base (I3.canonicalEmbedding42 m.base)) sp

section EffectLibrary
open Aeneas Aeneas.Std Result ProverAspis
abbrev byteZeroize (n : Usize) : zeroize.Zeroize (Array U8 n) :=
  Array.Insts.ZeroizeZeroize n (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)

/-- Explicit library contract for the opaque Zeroizing wrapper, specialized to
byte arrays. No entropy, allocation, filesystem or cryptographic law is hidden
in this row. Used at n=32 and n=64 by the sampler. -/
structure ZeroizingArrayRow (n : Usize)
    (wrap : Array U8 n → zeroize.Zeroizing (Array U8 n)) : Prop where
  new_eq : ∀ a, zeroize.Zeroizing.new (byteZeroize n) a = ok (wrap a)
  deref_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (byteZeroize n)
    (wrap a) = ok a
  deref_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut (byteZeroize n)
    (wrap a) = ok (a,wrap)
  as_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut
    (Array.Insts.CoreConvertAsMutSlice U8 n) (byteZeroize n) (wrap a) =
    ok ((Array.to_slice_mut a).1, fun s => wrap ((Array.to_slice_mut a).2 s))

end EffectLibrary

/-- The native PublicationSecrets state includes an entered counter and entropy
cursor; it is NOT PC50. This additive harness keeps that actual emitted type.
The older CoreHarness is the normalized-provider intermediate used by package 6. -/
structure PublicationHarness (Entropy : Type) where
  digest : ProverAspis.aspis_core.digest.Digest32 Hash
  entropy : ProverAspis.aspis_prover.state_only_entropy.EntropySource Entropy
  nonceStore : ProverAspis.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore Store
  initialEntropy : PC50 → Entropy
  keys : PC50 → Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U8 32#usize) 8#usize

/-- Exact generic retry entry with the ACTUAL emitted publication provider,
initialized as prove_for_publication does. Only digest/entropy/store are interpreted. -/
def translatedPublicationCore {Entropy : Type} (h : PublicationHarness Entropy)
    (payment : I3.Payment32) (compiled : I1.Compilation) (pc : PC50) (oracle : Hash) (store : Store) :=
  ProverAspis.prover.prove_masked_retrying_from_timed_with_digest h.digest
    (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider h.entropy)
    h.nonceStore ProverAspis.prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
    (I3.publicOf32 payment compiled) compiled ProverAspis.transport.Variant.S2 oracle store
    { keys := h.keys pc, entered := 0#usize, entropy := h.initialEntropy pc } ()

abbrev PublicationCoreResult (Entropy : Type) := Aeneas.Std.Result
  ((Aeneas.Std.core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) ×
    Store × ProverAspis.RealR1_client.publication.PublicationSecrets Entropy × ProverAspis.prover.CoreCheck)

/-- Caller-key transport is a source binding, separate from its product law. -/
def CallerKeysBinding {Entropy : Type} (h : PublicationHarness Entropy) : Prop :=
  ∀ pc (k : Fin 8) (i : Fin 32),
    (((h.keys pc).val[k.val]!).val[i.val]!).val = (pc (k, .nonce) i).val

def PublicationCoreRefinement {F E Entropy : Type} [Field F] [Field E]
    (m : ModelData F E) (h : PublicationHarness Entropy)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → PublicationCoreResult Entropy) : Prop :=
  ∀ pc oracle store, translatedPublicationCore h payment compiled pc oracle store =
    encode pc (eval oracle (honestCallGuarded21 (withCoins50 m.s pc) store)).2

/-- Native provider simulation must be supplied before a normalized-provider
core equation can establish this stronger source equation. -/
structure Package6Publication {F E Entropy : Type} [Field F] [Field E]
    (m : ModelData F E) (h : PublicationHarness Entropy)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → PublicationCoreResult Entropy)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop where
  keys : CallerKeysBinding h
  core : PublicationCoreRefinement m h payment compiled encode
  experiment : ExperimentRefinement m publish0 d sourceGame


/-- Lead ruling 21:25: exact predicate disagreement, not an assumed singleton.
The predicates must be attached to the mathematical clearance and actual native
clearance. Failed source callbacks must not be silently identified with success. -/
def Dclear {C : Type} (modelClear nativeClear : C → Prop) (c : C) : Prop :=
  ¬ (modelClear c ↔ nativeClear c)

/-- At most eight reached challenge occurrences; absent attempts are not charged.
Source attachment of the reached-challenge map remains a package obligation. -/
def DclearReached {X C : Type} (modelClear nativeClear : C → Prop)
    (reached : Fin 8 → X → Option C) (x : X) : Prop :=
  ∃ i c, reached i x = some c ∧ Dclear modelClear nativeClear c

/-- Required audit for a family of witnesses. Not supplied by the bound below. -/
def ClearanceWitnessIndependent {W C : Type} (modelClear nativeClear : W → C → Prop) : Prop :=
  ∀ w w' c, Dclear (modelClear w) (nativeClear w) c ↔ Dclear (modelClear w') (nativeClear w') c

def PublicationCoreOutsideClearance {F E Entropy C : Type} [Field F] [Field E]
    (m : ModelData F E) (h : PublicationHarness Entropy)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → PublicationCoreResult Entropy)
    (modelClear nativeClear : C → Prop) (reached : Fin 8 → (PC50 × Hash × Store) → Option C) : Prop :=
  ∀ pc oracle store, ¬ DclearReached modelClear nativeClear reached (pc,oracle,store) →
    translatedPublicationCore h payment compiled pc oracle store =
      encode pc (eval oracle (honestCallGuarded21 (withCoins50 m.s pc) store)).2

def ExperimentOutsideClearance {F E C : Type} [Field F] [Field E]
    (m : ModelData F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool)
    (modelClear nativeClear : C → Prop)
    (reached : Fin 8 → Space ↥(AD57 m.s m.store) State PC50 28423216 → Option C) : Prop :=
  ∀ v, ¬ DclearReached modelClear nativeClear reached v →
    sourceGame v = nativeG063 m.s m.store publish0 d v

/-- Conditional package6 replacement. The actual native/model predicates and
reached maps, all off-event equality, and the charged event bound must be
constructed from source. This supplies neither an event-size estimate nor
witness independence and never declares Dclear to be only (0,0). -/
structure Package6Clearance {F E Entropy C : Type} [Field F] [Field E]
    (m : ModelData F E) (h : PublicationHarness Entropy)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → PublicationCoreResult Entropy)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool)
    (modelClear nativeClear : C → Prop)
    (coreReached : Fin 8 → (PC50 × Hash × Store) → Option C)
    (gameReached : Fin 8 → Space ↥(AD57 m.s m.store) State PC50 28423216 → Option C)
    (epsClear : ℚ) : Prop where
  keys : CallerKeysBinding h
  core : PublicationCoreOutsideClearance m h payment compiled encode modelClear nativeClear coreReached
  experiment : ExperimentOutsideClearance m publish0 d sourceGame modelClear nativeClear gameReached
  call_mass : mass (PTOP.AspisPrivacyCertificate51P.weightK51 (A := ↥(AD57 m.s m.store)) (B := State) (N := 28423216) m.mu)
    (DclearReached modelClear nativeClear gameReached) ≤ epsClear

/- Additive library requests inspected at all eight committed package tips.
These predicates are not asserted, are not source-model discharges, and are
not automatically added to the six-row top theorem. LEAD TO CONFIRM adoption
when an actual source consumer needs them. -/
section PendingLibraryRows
open Aeneas Aeneas.Std Result ProverAspis

/-- Package4b: successful reserve_exact preserves old contents. Availability
is separate, and this direct-return law does not erase effect continuations. -/
def StdTryReserveExactContents : Prop :=
  ∀ (T A : Type) (v out : alloc.vec.Vec T) (n : Usize),
    alloc.vec.Vec.try_reserve_exact A v n = ok (.Ok (), out) → out.val = v.val

/-- Package6: the two used instances are lengths 7 and 8. -/
def StdByteSliceArrayNe (n : Usize) : Prop :=
  ∀ (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      ok (decide (s.val ≠ a.val))

/-- Classifiers for the actual reached opaque allocation calls. Source
attachment of these classifiers is an obligation; choosing them empty does
not establish availability for a real source run. -/
structure NativeAllocationRequirements where
  reserve : (T A : Type) → alloc.vec.Vec T → Usize → Prop
  tryReserveExact : (T A : Type) → alloc.vec.Vec T → Usize → Prop
  intoBoxedSlice : (T A : Type) → alloc.vec.Vec T → Prop

/-- Availability is separate from contents and from MODEL callback totality.
Every Rust error, outer failure or divergence is excluded only at the declared
reached allocation calls. No filesystem, entropy or post-pack failure is excluded. -/
structure NativeAllocationSuccess (required : NativeAllocationRequirements) : Prop where
  reserve : ∀ (T A : Type) (v : alloc.vec.Vec T) (n : Usize), required.reserve T A v n →
    ∃ out, alloc.vec.Vec.reserve A v n = ok out
  tryReserveExact : ∀ (T A : Type) (v : alloc.vec.Vec T) (n : Usize), required.tryReserveExact T A v n →
    ∃ out, alloc.vec.Vec.try_reserve_exact A v n = ok (.Ok (), out)
  intoBoxedSlice : ∀ (T A : Type) (v : alloc.vec.Vec T), required.intoBoxedSlice T A v →
    ∃ out, alloc.vec.Vec.into_boxed_slice A v = ok out

end PendingLibraryRows

end PTOP.R2L
end

#print axioms PTOP.R2L.ModelData
#print axioms PTOP.R2L.ExperimentRefinement
