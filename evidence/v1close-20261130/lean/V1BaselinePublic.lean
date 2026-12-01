import V1InstalledCall
import V1SimulatorTerminal

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ComposeReplayX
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
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
attribute [local irreducible] I52 layout25 withCoins50
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ callExpectation


set_option hygiene false in
local notation "L52e" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin
  (countShape_of_family pivot g hfacts hcode)
set_option hygiene false in
local notation "T52e" => I52 pivot g base L52e words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

/-- Scalar baseline factorization at the public anchor, with all original
call bindings explicit. Common-carrier observer transport remains separate. -/
theorem baseline_public_at_anchor {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52e is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10))
    (pc : (↥(AD57 s store) → State) × PC50)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    (observe : Observation31 (Pi × List (Bytes × State)) → Prop)
    (instance_added : s = T52e)
    (guard : sourcePublicCheck publicInput = true)
    (facts : witnessValidClear_added pivot g base L52e words tower pre index variant terminal)
    (weights_total : ∀ m k, allocateWeights m k = true)
    (evaluation_total : ∀ v, allocateEvaluation v = true) :
    baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code
      hfacts hcode store s pc publish0 observe =
    simLaw pivot g base words L52e tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      (pubView s store) pc.2 (pc.1 (anchor57 s store)) publish0 observe := by
  by_cases entry : publicEntry (pubView s store) pc.2
  · subst s
    have h := installed_call_public pivot g base L52e words tower ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
      pc.2 store guard ((entry_public T52e store pc.2).mpr entry) hfacts.pv_notin facts
      weights_total evaluation_total publish0 (pc.1 (anchor57 T52e store)) observe
    unfold baselineInput62
    simp only [dig38]
    convert h using 1 <;> congr!
  · rw [baseline_public_terminal pivot g base words ext tower pre index variant terminal allocateWeights
      allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      terminalShape Code hfacts hcode store s pc publish0 observe entry]
    exact (simLaw_terminal pivot g base words L52e tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (pubView s store) pc.2 (pc.1 (anchor57 s store)) publish0 observe entry).symm

#print axioms baseline_public_at_anchor
end V1Close
end
