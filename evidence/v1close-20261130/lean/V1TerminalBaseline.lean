import AspisPrivacyCertificate62w20
import V1PublicJoint
import V1TerminalLaw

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
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ
attribute [-instance] Subtype.instDecidableEq


/-- The public simulator on the initial entropy/reservation-failure branch.
The none case is unused by baseline_public_terminal. -/
def terminalSimLaw {Pi : Type} (v : PublicView) (pc : PC50)
    (observe : Observation31 Pi → Prop) : ℚ :=
  match environment31 (publicCoins pc 0) (v.walletLocal.available 0) v.walletLocal.store with
  | none => 0
  | some tag => indicator (observe (Sum.inl tag))

theorem baseline_public_terminal {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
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
    (hfailure : ¬ publicEntry (pubView s store) pc.2) :
    baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code
      hfacts hcode store s pc publish0 observe = terminalSimLaw (pubView s store) pc.2 observe := by
  cases he : environment31 (publicCoins pc.2 0) ((pubView s store).walletLocal.available 0)
      (pubView s store).walletLocal.store with
  | none => exact False.elim (hfailure he)
  | some tag =>
    have henv : (env42 (withCoins50 s pc.2) store (fun _ => pc.1 (anchor57 s store)) 0).prelude () =
        some tag := by
      rw [PTOP.ComposeReadback50P.env0_50, withCoins_publicCoins s pc.2 0 (by omega), withCoins_available]
      exact he
    simp only [terminalSimLaw, he]
    unfold baselineInput62
    refine callLaw_first_point _ retry31 7 0 (Sum.inl tag) ?_ ?_ _
    · exact PTOP.ComposeEnvLawW.attemptLaw_envW _ _ _ _ _ _ _ _ _ _ _ _ _ tag henv
    · simp only [retry31]
      trivial

#print axioms baseline_public_terminal
end V1Close
end
