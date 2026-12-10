import AspisPrivacyCertificate63_69x
import HvzkNoPole46
import HvzkNoPoleWr
import HvzkNoPole_62w23
import HvzkNoPole_62x1
import HvzkNoPole_62v5
import HvzkNoPole_62v6
import HvzkNoPole_62w22
import HvzkNoPole_62w24
import HvzkNoPole_63_65i
import HvzkNoPole_63_65o
import HvzkNoPole_63_65q
import HvzkNoPole_63g21
import HvzkNoPole_63_65r
import HvzkNoPole_63n
import HvzkNoPole_63n1
import HvzkNoPole_63w
import HvzkNoPole_63w1
import HvzkNoPole_63w2
import HvzkNoPole_63w3
import HvzkNoPole_63_67v
import HvzkNoPole_63_69aa
import HvzkNoPole_63_69ae
import HvzkNoPole_63_69e
import HvzkNoPole_63_69f
import HvzkNoPole_63_69af
import HvzkNoPole_63_69mb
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

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
/-- Real-wallet charged bound for the exact native experiment and concrete baseline.
The only OPEN construction premise is interface_added; the conditioned bound
and signed-test boundedness are discharged internally. -/
theorem privacy_native_wallet69_charged_conditional_np {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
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
    (instance_added : s = T52e)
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
    (degree : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store c))
    (valid : ∀ pc : (↥(AD57 s store) → State) × PC50, PTOP.ComposeFinalW.validCov pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g R52e ext queryPoint foldPoint (withCoins50 s pc.2) store)
      (CovPrefix37 (withCoins50 s pc.2) store) (fun tc => ¬ poleTC45 (withCoins50 s pc.2) store R52e pre index variant tc)
      (W42 pivot g R52e ext pre index variant queryPoint foldPoint (withCoins50 s pc.2) store))
    (epsChk : ℚ)
    (hChk : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 (withCoins50 s pc.2) store) (JIndex33 (guarded33 (withCoins50 s pc.2) store) → State)
        (TRIndex33 (guarded33 (withCoins50 s pc.2) store) → State) → ℚ) (fun x => CheckedCut45 (withCoins50 s pc.2) store (fun _ => pc.1 (anchor57 s store)) j.val x) ≤ epsChk)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)

    -- ADDED wallet key-generation premise, retained explicitly.
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    -- Input-coordinate classification, retained explicitly.
    (NK NR : Finset CoinCoord50) (hNK : ∀ cn ∈ NK, ¬nonceKey63 cn) (hNR : ∀ cn ∈ NR, nonceKey63 cn)
    (hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR)
    (hvar : s.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s pc)).encodeC2 r hs i).length = 128)
    -- ADDED named input-coordinate counts and OPEN code-construction obligations.
    (actual : (↥(AD57 s store) → State) → (J57 → State) → Finset J57)
    (extSel : (↥(AD57 s store) → State) → GuardedClass21 s → (J57 → State) → Finset J57)
    (interface_added : HitInterface68 s store publish0 Dc67 actual extSel) :
    NativeWalletConclusion69_np s store publish0 d mu epsChk (fun pc : (↥(AD57 s store) → State) × PC50 => baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
        (fun o => PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true)) := by
  let baseline := (fun pc : (↥(AD57 s store) → State) × PC50 => baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
        (fun o => PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))
  obtain ⟨nk_added,nr_added⟩ := nonce_partition_counts69 NK NR hNK hNR
  have conclusion_added := privacy_native_nonce69_distinct_conditional_np pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s instance_added publish0 guard w26 hpre geometry chart degree valid epsChk hChk d mu nu walletKeys_added NK NR hNK hNR hall hvar c2width actual extSel interface_added
  have eps_nonnegative_added : 0 ≤ epsChk := by
    have checked_added := hChk ((fun _ => zero),(fun _ => zero)) 0
    exact checked_error_nonnegative69 _ epsChk checked_added
  apply native_wallet_conclusion69_np s store publish0 d mu nu walletKeys_added NK NR epsChk
    eps_nonnegative_added baseline _ nk_added nr_added conclusion_added
  intro pc
  exact baselineInput_unit69 pivot g base words ext tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    terminalShape Code hfacts hcode store s pc publish0 _

#print axioms privacy_native_wallet69_charged_conditional_np
end PTOP.AspisPrivacyCertificate62
end
