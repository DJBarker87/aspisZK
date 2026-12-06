import AspisPrivacyCertificate63_69mc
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

structure AspisData (pivot : Fin 10 → Bool) (F E : Type) [Field F] [Field E] where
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

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

structure StatementHypotheses (a : AspisData pivot F E) (epsChk : ℚ) : Prop where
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
  hChk : ∀ pc : (↥(AD57 a.s a.store) → State) × PC50, ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 (withCoins50 a.s pc.2) a.store) (JIndex33 (guarded33 (withCoins50 a.s pc.2) a.store) → State)
        (TRIndex33 (guarded33 (withCoins50 a.s pc.2) a.store) → State) → ℚ) (fun x => CheckedCut45 (withCoins50 a.s pc.2) a.store (fun _ => pc.1 (anchor57 a.s a.store)) j.val x) ≤ epsChk
  hvar : a.s.variant = 2
  c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 a.s pc)).encodeC2 r hs i).length = 128
  guard_added : sourcePublicCheck a.s.publicInput = true
  precheck_added : publicPrecheck21 a.s = true
  c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 a.s).encodeC2 r hs i).length = 128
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

/- Finite candidates are a typing device only. No bound sums over I. -/
variable {I : Type} [Fintype I] [Nonempty I]

@[irreducible] def addressUnion (a : I → AspisData pivot F E) : Finset Bytes :=
  Finset.univ.biUnion fun i => AD57 (a i).s (a i).store

@[irreducible] def observationUnion {Pi : Type} (a : I → AspisData pivot F E)
    (publish0 : Publication → Pi) : Finset (Observation31 (Pi × List (Bytes × State))) :=
  Finset.univ.biUnion fun i => observationSupport62 (a i).s (a i).store publish0

abbrev AU (a : I → AspisData pivot F E) := ↥(addressUnion a)
abbrev OU {Pi : Type} (a : I → AspisData pivot F E) (publish0 : Publication → Pi) :=
  ↥(observationUnion a publish0)

/-- Inclusion is by bytes, never by a statement tag: overlapping addresses coincide. -/
def addressIn (a : I → AspisData pivot F E) (i : I) (b : ↥(AD57 (a i).s (a i).store)) : AU a :=
  ⟨b.val, by unfold addressUnion; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, b.property⟩⟩

def observationIn {Pi : Type} (a : I → AspisData pivot F E) (publish0 : Publication → Pi)
    (i : I) (o : Obs62 (a i).s (a i).store publish0) : OU a publish0 :=
  ⟨o.val, by unfold observationUnion; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, o.property⟩⟩

def restrictTable (a : I → AspisData pivot F E) (i : I) (h : AU a → State) :=
  h ∘ addressIn a i

def shared (a : I → AspisData pivot F E) (i : I) : Finset (AU a) :=
  {addressIn a i (anchor57 (a i).s (a i).store)}

def det {Pi : Type} (a : I → AspisData pivot F E) (publish0 : Publication → Pi)
    (i : I) (o : OU a publish0) (b : AU a) : Option State :=
  det62 (fun x => x = (a i).s.publicInput.pubBytes) o.val b.val

/-- The target's real game is the selected native call on the SAME union table
queried by the first phase. No conditioning on the chosen statement occurs. -/
def nativeAdaptive {Pi R : Type} (a : I → AspisData pivot F E) (publish0 : Publication → Pi)
    {Q1 Q2 : Nat} (sel : R → I) (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (h : AU a → State) (c : PC50) : Bool :=
  let i := PrivacyGame.Chain.Adaptive.stmtOf sel d h
  let s := withCoins50 (a i).s c
  let H : Hash := fun b => restrictTable a i h (enc57 (a i).s (a i).store b)
  let o := nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s (a i).store))
  real (d.after (observationIn a publish0 i (encodeObs62 (a i).s (a i).store publish0 o))
    (real d.before h)) h

/-- Recover the pinned call budget from the existing game tree's type. -/
abbrev slotsOf {A B Z : Type} {n : Nat} (_ : Tree A B Z n) : Nat := n
abbrev callSlots (a : I → AspisData pivot F E) : Nat :=
  slotsOf (gameFinite62 (a (Classical.arbitrary I)).s (a (Classical.arbitrary I)).store
    (fun _ => ()) (fun _ => zero))

def baselineAdaptive {Pi R : Type} [Fintype Pi] (a : I → AspisData pivot F E)
    (publish0 : Publication → Pi) {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (pc : (AU a → State) × PC50) : ℚ :=
  let i := PrivacyGame.Chain.Adaptive.stmtOf sel d pc.1
  let t := a i
  baselineInput62 pivot t.g t.base t.words t.ext t.tower t.pre t.index t.variant t.terminal
    t.allocateWeights t.allocateEvaluation t.data t.publicInput t.history t.domain t.queryPoint
    t.foldPoint t.earlyGuard t.traceGuard t.guard4 t.terminalShape t.Code t.hfacts t.hcode
    t.store t.s (restrictTable a i pc.1, pc.2) publish0
    (fun o => PrivacyGame.Chain.Adaptive.G4A (det a publish0) sel d
      (pc.1, observationIn a publish0 i (encodeObs62 t.s t.store publish0 o)) = true)

/-- Item 4 TARGET STATEMENT. All fixed-statement premises apply to every
candidate the first phase can output; fresh keys have the original product law.
This is a statement only: no adaptive bound is assumed in its antecedent. -/
def AdaptiveAspisOnePaymentBaseline : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → AspisData pivot F E)
    (Pi : Type) [Fintype Pi] (publish0 : Publication → Pi) (R : Type) (Q1 Q2 : Nat)
    (sel : R → I) (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (epsChk : ℚ),
    (∀ h : AU a → State, StatementHypotheses (a (PrivacyGame.Chain.Adaptive.stmtOf sel d h)) epsChk) →
    ∀ (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ),
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu →
    |mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
        (fun x => nativeAdaptive a publish0 sel d x.1 x.2.1 = true) -
      ∑ pc : (AU a → State) × PC50, (uniform pc.1 * mu pc.2) * baselineAdaptive a publish0 sel d pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190

/-- Public-view factorization boundary required by the lead V1 ruling.
The simulator receives no AspisData, witness, callbacks or selector. -/
def PublicSimulator (a : I → AspisData pivot F E) {Pi : Type}
    (publish0 : Publication → Pi) :=
  V1Close.PublicView → PC50 → (AU a → State) → (OU a publish0 → Prop) → ℚ

def statementBaseline {Pi : Type} [Fintype Pi] (a : I → AspisData pivot F E)
    (publish0 : Publication → Pi) (i : I) (h : AU a → State) (c : PC50)
    (test : OU a publish0 → Prop) : ℚ :=
  let t := a i
  baselineInput62 pivot t.g t.base t.words t.ext t.tower t.pre t.index t.variant t.terminal
    t.allocateWeights t.allocateEvaluation t.data t.publicInput t.history t.domain t.queryPoint
    t.foldPoint t.earlyGuard t.traceGuard t.guard4 t.terminalShape t.Code t.hfacts t.hcode
    t.store t.s (restrictTable a i h,c) publish0
    (fun o => test (observationIn a publish0 i (encodeObs62 t.s t.store publish0 o)))

/-- ONE named hypothesis; a law factorization for every test, not only the
current observer. Discharge belongs to v1close's baseline_public theorem. -/
def BaselinePublic {Pi : Type} [Fintype Pi] (a : I → AspisData pivot F E)
    (publish0 : Publication → Pi) (simulator : PublicSimulator a publish0) : Prop :=
  ∀ i h c test, statementBaseline a publish0 i h c test =
    simulator (V1Close.pubView (a i).s (a i).store) c h test

def publicBaselineAdaptive {Pi R : Type} [Fintype Pi] (a : I → AspisData pivot F E)
    (publish0 : Publication → Pi) {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (simulator : PublicSimulator a publish0) (pc : (AU a → State) × PC50) : ℚ :=
  let i := PrivacyGame.Chain.Adaptive.stmtOf sel d pc.1
  simulator (V1Close.pubView (a i).s (a i).store) pc.2 pc.1
    (fun o => PrivacyGame.Chain.Adaptive.G4A (det a publish0) sel d (pc.1,o) = true)

theorem baselineAdaptive_public {Pi R : Type} [Fintype Pi] (a : I → AspisData pivot F E)
    (publish0 : Publication → Pi) {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (simulator : PublicSimulator a publish0) (baseline_public : BaselinePublic a publish0 simulator)
    (pc : (AU a → State) × PC50) :
    baselineAdaptive a publish0 sel d pc = publicBaselineAdaptive a publish0 sel d simulator pc := by
  have core := baseline_public (PrivacyGame.Chain.Adaptive.stmtOf sel d pc.1) pc.1 pc.2
    (fun o => PrivacyGame.Chain.Adaptive.G4A (det a publish0) sel d (pc.1,o) = true)
  unfold statementBaseline at core
  exact core

/-- Item 4 public-simulator target after the V1 lead ruling. The only added
premise is BaselinePublic, explicitly retained pending v1close. -/
def AdaptiveAspisOnePayment : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → AspisData pivot F E)
    (Pi : Type) [Fintype Pi] (publish0 : Publication → Pi) (R : Type) (Q1 Q2 : Nat)
    (sel : R → I) (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (epsChk : ℚ),
    (∀ h : AU a → State, StatementHypotheses (a (PrivacyGame.Chain.Adaptive.stmtOf sel d h)) epsChk) →
    ∀ (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ),
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu →
    ∀ (simulator : PublicSimulator a publish0)
      (baseline_public : BaselinePublic a publish0 simulator),
    |mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
        (fun x => nativeAdaptive a publish0 sel d x.1 x.2.1 = true) -
      ∑ pc : (AU a → State) × PC50, (uniform pc.1 * mu pc.2) * publicBaselineAdaptive a publish0 sel d simulator pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190

#check AdaptiveAspisOnePayment
#print axioms AdaptiveAspisOnePaymentBaseline
#print axioms baselineAdaptive_public
#print axioms AdaptiveAspisOnePayment
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
