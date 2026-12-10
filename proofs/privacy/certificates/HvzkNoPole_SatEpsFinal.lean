import SatEpsFinal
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
import HvzkNoPole_63_69x
import HvzkNoPole_63_69mc
import HvzkNoPole_OneSpendFinal
import HvzkNoPole_V1RawApprox
import HvzkNoPole_AdaptiveBaselineFacts
import HvzkNoPole_UnionApprox
import HvzkNoPole_AdaptiveNumeric
import HvzkNoPole_AdaptiveConditioned
import HvzkNoPole_AdaptiveWalletTransport
import HvzkNoPole_V1RawUnion
import HvzkNoPole_V1RawConditioned
import HvzkNoPole_V1RawPrivacy
import HvzkNoPole_SatEpsBound
import HvzkNoPole_V1TwoWitnessCore
import HvzkNoPole_V1PublicFamilyPrivacy
import HvzkNoPole_V1DataPrivacy
import HvzkNoPole_V1PrivacyHeadlines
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
theorem privacy_one_spend_final_eps_np {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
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
    (nodes_distinct_added : Function.Injective g.nodes)
    (helper_balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi →
    ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0)
    (material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 g (canonicalRep22 base words tower) terminal
      (arithmeticColumns23 pivot g base L52e words tower (canonicalRep22 base words tower)
        pre index variant (restrictMaterial21 mat))))
    (material_cube_clear_added : ∀ mat : Material4,
    let z := arithmeticColumns23 pivot g base L52e words tower (canonicalRep22 base words tower)
      pre index variant (restrictMaterial21 mat)
    helperClear23 pre index variant (canonicalRep22 base words tower z.2.lambda)
      (canonicalRep22 base words tower z.2.chi) →
    row14 g.w (LateRowsPivot.extraCoefficients g.order g.first) z.1 =
      cube 10 (oracle23 g (canonicalRep22 base words tower) terminal z))
    (padding_support_added : ∀ (ready : Ready21) i,
    (padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).active i = true →
    canonicalRep22 base words tower
      ((padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).values i) = 0)
    (padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 base words tower
      ((padding23 pivot g base L52e words tower (canonicalRep22 base words tower) ready).values i)) = 0)
    (weights_total : ∀ m k, allocateWeights m k = true)
    (evaluation_total : ∀ q, allocateEvaluation q = true)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)

    -- ADDED wallet key-generation premise, retained explicitly.
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    -- ADDED pole charge, any nonnegative rational; the checked-cut mass is proved zero below
    (epsPole : ℚ) (hEps : 0 ≤ epsPole)
 :
    |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28423216) mu)
      (fun v => nativeG063 s store publish0 d v = true) -
      ∑ pc : (↥(AD57 s store) → State) × PC50,
        (uniform pc.1 * mu pc.2) * ((fun pc : (↥(AD57 s store) → State) × PC50 => baselineInput62 pivot g base words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
        (fun o => PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))) pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 := by
  have guardS : sourcePublicCheck s.publicInput = true := by
    rw [instance_added]
    exact guard
  have precheckS : publicPrecheck21 s = true := by
    rw [instance_added]
    exact precheck52 pivot g base L52e words tower R52e ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation guard
  have widthS : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s).encodeC2 r hs i).length = 128 := by
    rw [instance_added]
    exact c2width52 pivot g base L52e words tower R52e ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation
  have widthCoins : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s pc)).encodeC2 r hs i).length = 128 := by
    intro pc r hs i
    exact widthS r hs i
  have variantS : s.variant = 2 := by rw [instance_added]; rfl
  have witness : PTOP.ComposeCheckZero.witnessValidClear_added pivot g base L52e words tower pre index variant terminal :=
    ⟨nodes_distinct_added, helper_balance_added, material_degree_added, material_cube_clear_added,
      padding_support_added, padding_total_added⟩
  have allocation : PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation :=
    ⟨weights_total, evaluation_total⟩
  have hChk : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ j : Fin 8,
      mass (uniform : Slice38 (withCoins50 s pc.2) store → ℚ)
        (fun x => CheckedCut45 (withCoins50 s pc.2) store
          (fun _ => pc.1 (anchor57 s store)) j.val x) ≤ epsPole := by
    intro pc j
    have hi : withCoins50 s pc.2 = I52 pivot g base L52e words tower ext pre index variant terminal
        (fun k => if hk : k < 8 then { data k with coins := coinsOf50 pc.2 ⟨k,hk⟩ } else data k)
        publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation := by
      exact (congrArg (fun t => withCoins50 t pc.2) instance_added).trans
        (instance_withCoins62 pivot g base L52e words tower ext pre index variant terminal
        data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
        allocateWeights allocateEvaluation pc.2)
    have hz : mass (uniform : Slice38 (withCoins50 s pc.2) store → ℚ)
        (fun x => CheckedCut45 (withCoins50 s pc.2) store
          (fun _ => pc.1 (anchor57 s store)) j.val x) = 0 := by
      apply oneSpend_cut_transport (withCoins50 s pc.2) _ store (pc.1 (anchor57 s store)) j.val hi
      exact (oneSpend_uniform_enum _ _ _).trans (PTOP.ComposeCheckZero.checked_cut_mass_zero_clear
        pivot g base L52e words tower ext pre index variant terminal
        (fun k => if hk : k < 8 then { data k with coins := coinsOf50 pc.2 ⟨k,hk⟩ } else data k)
        publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
        allocateWeights allocateEvaluation witness allocation (store := store)
        (sigma := fun _ => pc.1 (anchor57 s store)) (j := j.val))
    exact hz.le.trans hEps
  simpa only [NativeWalletConclusion69_np] using
    privacy_native_wallet69_charged_np pivot g base words ext tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    terminalShape Code hfacts hcode store s instance_added publish0 guard w26 hpre geometry chart degree valid epsPole hChk
    d mu nu walletKeys_added oneSpendNK oneSpendNR oneSpend_hNK oneSpend_hNR oneSpend_hall variantS widthCoins
    guardS precheckS widthS

#print axioms privacy_one_spend_final_eps_np
end PTOP.AspisPrivacyCertificate62
end
