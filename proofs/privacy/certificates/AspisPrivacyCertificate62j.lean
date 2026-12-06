import AspisPrivacyCertificate62j0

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

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV
set_option hygiene false in
local notation "S52e" => I52 pivot g base layout words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "R52e" => canonicalRep22 base words tower
set_option hygiene false in
local notation "L52e" => layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode)
set_option hygiene false in
local notation "T52e" => I52 pivot g base L52e words tower ext pre index variant terminal data publicInput history domain
  queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation



open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

theorem extended_approxW62 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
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
    (store : Store)
    (pc : (↥(AD57 T52e store) → State) × PC50)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    -- (I) input validity of the public input
    (guard : sourcePublicCheck publicInput = true)
    -- (X) public-record transcriptions of g
    (w26 : ∀ x, g.w 26 x = 0)
    -- (X) the base-valued trace (witness) columns
    (hpre : pre ∈ typedColumns base)
    -- (X) fixed-domain statements (linking lane), stage-free
    (geometry : GeoPoint52 g base queryPoint) (chart : ChartPoint52 domain queryPoint)
    -- (X) prover-correctness statements
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 T52e pc.2) store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52e ext queryPoint foldPoint (withCoins50 T52e pc.2) store c))
    (valid : PTOP.ComposeFinalW.validCov pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 T52e pc.2) store)
      (CovPrefix37 (withCoins50 T52e pc.2) store) (fun tc => ¬ poleTC45 (withCoins50 T52e pc.2) store R52e pre index variant tc)
      (W42 pivot g R52e ext pre index variant queryPoint foldPoint (withCoins50 T52e pc.2) store))
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 (withCoins50 T52e pc.2) store) (JIndex33 (guarded33 (withCoins50 T52e pc.2) store) → State)
        (TRIndex33 (guarded33 (withCoins50 T52e pc.2) store) → State) → ℚ) (fun x => CheckedCut45 (withCoins50 T52e pc.2) store (fun _ => pc.1 (anchor57 T52e store)) j.val x) ≤ epsChk)
    (observe : Observation31 (Pi × List (Bytes × State)) → Prop) :
    let v := fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g R52e ext queryPoint foldPoint ((withCoins50 T52e pc.2)) store) id (joint42 pivot g base words L52e tower ((withCoins50 T52e pc.2)) store)
        (finitePublishX g R52e ext ((withCoins50 T52e pc.2)) store publish0 (dig38 (withCoins50 T52e pc.2) store (fun _ => pc.1 (anchor57 T52e store))) j) (env42 ((withCoins50 T52e pc.2)) store (fun _ => pc.1 (anchor57 T52e store)) j) (gates42 ((withCoins50 T52e pc.2)) store) ()
    let baseline := mass (callLaw31 v retry31 8 0) (fun z => observe (mapObservationX Subtype.val (modelOutput31 z)))
    mass (v58 T52e store pc) (fun y => observe (gm62 T52e store publish0 pc y) ∧
      ¬badI58 T52e store pc y) ≤ baseline + CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) ∧
    baseline ≤ mass (v58 T52e store pc) (fun y => observe (gm62 T52e store publish0 pc y) ∧
      ¬badI58 T52e store pc y) + mass (v58 T52e store pc) (badI58 T52e store pc) +
        CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) := by
  let dataCoins := fun k => if hk : k < 8 then { data k with coins := coinsOf50 pc.2 ⟨k,hk⟩ } else data k
  have hi := instance_withCoins62 pivot g base L52e words tower ext pre index variant terminal data publicInput history
    domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation pc.2
  let sigma : ↥(sourceShared35 (withCoins50 T52e pc.2) store) → State :=
    fun _ => pc.1 (anchor57 T52e store)
  rw [extended_model_mass62, extended_bad_mass62]
  exact approxW_at_input62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation
    dataCoins publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode
    store (withCoins50 T52e pc.2) hi sigma publish0 guard w26 hpre geometry chart degree valid epsChk hChk observe

#print axioms extended_approxW62
end PTOP.AspisPrivacyCertificate62
end
