import V1BaselinePublic
import V1AnchorTransport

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
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
attribute [local irreducible] I52 layout25 withCoins50
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ callExpectation


set_option hygiene false in
local notation "L52e" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin
  (countShape_of_family pivot g hfacts hcode)
set_option hygiene false in
local notation "T52e" => I52 pivot g base L52e words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

set_option hygiene false in
local notation "Source" => I52 pivot g base L52e words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 (fun _ _ => true) (fun _ => true)
set_option hygiene false in
local notation "Common" => InstalledAddress pivot g base L52e words tower ext index variant terminal domain
  queryPoint foldPoint earlyGuard traceGuard guard4 (pubView Source store)
set_option hygiene false in
local notation "ToCommon" => originalAddressIn pivot g base L52e words tower ext index variant terminal domain
  queryPoint foldPoint earlyGuard traceGuard guard4 pre data publicInput history store

/-- Baseline equality on a witness-independent oracle carrier. Allocation
callbacks are the fixed total protocol callbacks; the original totality premises
identify them extensionally. The event may use the ENTIRE common oracle. -/
theorem baseline_public {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (ext : E5 ≃ₑ E)
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of g (linking lane): the actual L52e is built from these
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts pivot g.inactive Code) (hcode : Code.card = 810)
    (store : Store) (H : Common → State) (pc : PC50)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    (observe : (Common → State) → Observation31 (Pi × List (Bytes × State)) → Prop)
    (guard : sourcePublicCheck publicInput = true)
    (facts : witnessValidClear_added pivot g base L52e words tower pre index variant terminal) :
    baselineInput62 pivot g base words ext tower pre index variant terminal (fun _ _ => true) (fun _ => true)
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code
      hfacts hcode store Source (H ∘ ToCommon,pc) publish0 (observe H) =
    simLawOnPublicOracle pivot g base words L52e tower ext terminal queryPoint foldPoint earlyGuard traceGuard guard4
      index variant domain (pubView Source store) H pc publish0 observe := by
  have law := baseline_public_at_anchor pivot g base words ext tower pre index variant terminal
    (fun _ _ => true) (fun _ => true) data publicInput history domain queryPoint foldPoint
    earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store Source (H ∘ ToCommon,pc)
    publish0 (observe H) rfl guard facts (by intros; rfl) (by intros; rfl)
  unfold simLawOnPublicOracle
  simpa only [Function.comp_apply,Prod.fst,Prod.snd,original_anchor_public] using law

#print axioms baseline_public
end V1Close
end
