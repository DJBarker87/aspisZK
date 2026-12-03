import R2LInterfaces
import R2LEffectsOSContract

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

/-- Original numerical conclusion, with the real-experiment event parameterized
so assembly cannot accidentally conclude only True as the earlier plug check did. -/
def PrivacyBound {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (m : ModelData F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole : ℚ)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop :=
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
  |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28423216) mu)
        (fun v => sourceGame v = true) -
        ∑ pc : (↥(AD57 s store) → State) × PC50,
          (uniform pc.1 * mu pc.2) * ((fun pc : (↥(AD57 s store) → State) × PC50 => baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
          (fun o => PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))) pc| ≤
        ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190

/-- Assembly target schema. All twenty premises are conclusions on the right,
not assumed facts. ModelData carries terminalShape, hfacts and hcode; Package2
through Package5 contain the remaining seventeen. SourceGame is an explicit
unimplemented source-experiment parameter, NOT an opaque translated function.
The literal OS entry has no such parameterization; see R2L-MAP.md. -/
def TopStatement {E : Type} [Field E] [Fintype E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (h : CoreHarness) (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → CoreResult)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole : ℚ) (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop :=
  I1.PlatformWord64 → I2.StdRangeInclusiveContains → I2.StdVecReserveContents →
  I2.StdArrayMapIdentityM31 → I1.StdOptionEqU32 → I3.StdU16TrailingZerosAdopted16Nov →
  I3.CompileReturn32 payment compiled → 0 ≤ epsPole →
  CompileBinding m payment compiled ∧ Package2 m ∧ Package3 m ∧ Package4 m ∧ Package5 m ∧
  CoreRefinement m h payment compiled encode ∧
  ExperimentRefinement m publish0 d sourceGame ∧ PrivacyBound m publish0 d epsPole sourceGame


/-- Updated top schema under the lead's explicit environment ruling. The
ordinary source/model packages remain obligations; the OS attachment compares
native SOURCE with interpreted SOURCE, not either with the privacy model. -/
def InterpretedTopStatement {E : Type} [Field E] [Fintype E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (h : CoreHarness) (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → CoreResult)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole : ℚ)
    (sourceGame nativeSourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop :=
  I1.PlatformWord64 → I2.StdRangeInclusiveContains → I2.StdVecReserveContents →
  I2.StdArrayMapIdentityM31 → I1.StdOptionEqU32 → I3.StdU16TrailingZerosAdopted16Nov →
  I3.CompileReturn32 payment compiled → 0 ≤ epsPole →
  WalletSamplingLaw m → AllocationSuccess m → OSRandomnessAttachment sourceGame nativeSourceGame →
  CompileBinding m payment compiled ∧ Package2 m ∧ Package3 m ∧ Package4 m ∧ Package5 m ∧
  CoreRefinement m h payment compiled encode ∧
  ExperimentRefinement m publish0 d sourceGame ∧ PrivacyBound m publish0 d epsPole nativeSourceGame

/-- Stronger top schema for the actual emitted PublicationSecrets provider state.
The eight-attempt provider simulation is an explicit obligation, not an equality
between that mutable state and PC50. Zeroizing rows are named library contracts;
allocation and OS randomness remain separate environmental assumptions. -/
def PublicationTopStatement {E Entropy : Type} [Field E] [Fintype E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (h : PublicationHarness Entropy) (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → PublicationCoreResult Entropy)
    (wrap32 : Aeneas.Std.Array Aeneas.Std.U8 32#usize → zeroize.Zeroizing (Aeneas.Std.Array Aeneas.Std.U8 32#usize))
    (wrap64 : Aeneas.Std.Array Aeneas.Std.U8 64#usize → zeroize.Zeroizing (Aeneas.Std.Array Aeneas.Std.U8 64#usize))
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole : ℚ)
    (sourceGame nativeSourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop :=
  I1.PlatformWord64 → I2.StdRangeInclusiveContains → I2.StdVecReserveContents →
  I2.StdArrayMapIdentityM31 → I1.StdOptionEqU32 → I3.StdU16TrailingZerosAdopted16Nov →
  ZeroizingArrayRow 32#usize wrap32 → ZeroizingArrayRow 64#usize wrap64 →
  I3.CompileReturn32 payment compiled → 0 ≤ epsPole →
  WalletSamplingLaw m → AllocationSuccess m → OSRandomnessAttachment sourceGame nativeSourceGame →
  CompileBinding m payment compiled ∧ Package2 m ∧ Package3 m ∧ Package4 m ∧ Package5 m ∧
  CallerKeysBinding h ∧ PublicationCoreRefinement m h payment compiled encode ∧
  ExperimentRefinement m publish0 d sourceGame ∧ PrivacyBound m publish0 d epsPole nativeSourceGame


/-- Lead ruling 21:25: original numerical bound plus the explicit CALL-level
clearance difference charge. Its size and witness independence remain open. -/
def PrivacyBoundWithClearance {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (m : ModelData F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole epsClear : ℚ)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool) : Prop :=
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
  |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28423216) mu)
        (fun v => sourceGame v = true) -
        ∑ pc : (↥(AD57 s store) → State) × PC50,
          (uniform pc.1 * mu pc.2) * ((fun pc : (↥(AD57 s store) → State) × PC50 => baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
          (fun o => PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))) pc| ≤
        ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 + epsClear

/-- Intended source target after the clearance finding. The prior exact-equality
schemas remain valid conditional lemmas but no longer describe the planned
source attachment. No published model definition is changed. -/
def ClearanceTopStatement {E Entropy C : Type} [Field E] [Fintype E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (h : PublicationHarness Entropy) (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → PublicationCoreResult Entropy)
    (wrap32 : Aeneas.Std.Array Aeneas.Std.U8 32#usize → zeroize.Zeroizing (Aeneas.Std.Array Aeneas.Std.U8 32#usize))
    (wrap64 : Aeneas.Std.Array Aeneas.Std.U8 64#usize → zeroize.Zeroizing (Aeneas.Std.Array Aeneas.Std.U8 64#usize))
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole epsClear : ℚ)
    (sourceGame nativeSourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool)
    (modelClear nativeClear : C → Prop)
    (coreReached : Fin 8 → (PC50 × Hash × Store) → Option C)
    (gameReached : Fin 8 → Space ↥(AD57 m.s m.store) State PC50 28423216 → Option C) : Prop :=
  I1.PlatformWord64 → I2.StdRangeInclusiveContains → I2.StdVecReserveContents →
  I2.StdArrayMapIdentityM31 → I1.StdOptionEqU32 → I3.StdU16TrailingZerosAdopted16Nov →
  ZeroizingArrayRow 32#usize wrap32 → ZeroizingArrayRow 64#usize wrap64 →
  I3.CompileReturn32 payment compiled → 0 ≤ epsPole →
  WalletSamplingLaw m → AllocationSuccess m → OSRandomnessAttachment sourceGame nativeSourceGame →
  CompileBinding m payment compiled ∧ Package2 m ∧ Package3 m ∧ Package4 m ∧ Package5 m ∧
  Package6Clearance m h payment compiled encode publish0 d sourceGame
    modelClear nativeClear coreReached gameReached epsClear ∧
  PrivacyBoundWithClearance m publish0 d epsPole epsClear nativeSourceGame

/-- Detailed environment version: complete coordinate law, joint oracle/witness
independence, interpreted HostSha256 and OS fill, initial cursor and caller keys,
plus native reached-allocation availability separately from model callbacks.
The required predicate and both source experiments still need source attachment.
No filesystem or post-pack failure is excluded. -/
def DetailedClearanceTopStatement {E C W : Type} [Field E] [Fintype E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (h : PublicationHarness CallEntropyState) (payment : I3.Payment32) (compiled : I1.Compilation)
    (encode : PC50 → CallResult21 → PublicationCoreResult CallEntropyState)
    (wrap32 : Aeneas.Std.Array Aeneas.Std.U8 32#usize → zeroize.Zeroizing (Aeneas.Std.Array Aeneas.Std.U8 32#usize))
    (wrap64 : Aeneas.Std.Array Aeneas.Std.U8 64#usize → zeroize.Zeroizing (Aeneas.Std.Array Aeneas.Std.U8 64#usize))
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole epsClear : ℚ)
    (sourceGame nativeSourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool)
    (modelClear nativeClear : C → Prop)
    (coreReached : Fin 8 → (PC50 × Hash × Store) → Option C)
    (gameReached : Fin 8 → Space ↥(AD57 m.s m.store) State PC50 28423216 → Option C)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (joint : W → (↥(AD57 m.s m.store) → State) → PC50 → ℚ)
    (required : NativeAllocationRequirements) : Prop :=
  I1.PlatformWord64 → I2.StdRangeInclusiveContains → I2.StdVecReserveContents →
  I2.StdArrayMapIdentityM31 → I1.StdOptionEqU32 → I3.StdU16TrailingZerosAdopted16Nov →
  ZeroizingArrayRow 32#usize wrap32 → ZeroizingArrayRow 64#usize wrap64 →
  I3.CompileReturn32 payment compiled → 0 ≤ epsPole →
  NativeAllocationSuccess required → AllocationSuccess m →
  OSAttachment264 m h available failure joint sourceGame nativeSourceGame →
  CompileBinding m payment compiled ∧ Package2 m ∧ Package3 m ∧ Package4 m ∧ Package5 m ∧
  Package6Clearance m h payment compiled encode publish0 d sourceGame
    modelClear nativeClear coreReached gameReached epsClear ∧
  PrivacyBoundWithClearance m publish0 d epsPole epsClear nativeSourceGame

end PTOP.R2L
end
