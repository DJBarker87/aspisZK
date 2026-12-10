import QPCClearCorollary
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
import HvzkNoPole_SatEpsFinal
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq

open FieldInstance54
open PTOP.GuardModel (qmBase)

/-! Clear-restricted one-spend conclusion for the quick model.
The guard-sufficiency and native-equality chain has no cube premise. The only
use of material_cube_clear_added is the final SatEpsFinal application; its
checked-cut proof supplies the pole treatment and the bound includes 8*epsPole.

Port of QPCCorollary at bfc6b731447, with the same 26 proof arguments except
for the clear antecedent, and with the extra scalar epsPole and proof hEps.
The new module does not modify or replace a module with a passing receipt. The fields, pivot, base and
installed source layout are the specialization determined by GuardModelInstance.
LEAD TO CONFIRM: this explicit specialization is the intended model binding. -/
theorem privacy_one_spend_final_quick_eps_np
    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (words : CanonicalWords18 qmBase) (ext : E5 ≃ₑ WideE)
    (tower : TowerBasis qmBase) (pre : Columns QM31 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → QM31) → List QM31 → SemanticChallenges22 QM31 → QM31)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    -- (X) public-record shape of (PTOP.GuardModel.installSourceLayout g) (linking lane): the actual (layout25 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) hfacts hcode)) is built from these
    (terminalShape : TraceReadsP.TerminalShape (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g))
    (Code : Finset (Fin 10 → Bool)) (hfacts : FamilyInactiveFacts (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g).inactive Code) (hcode : Code.card = 810)
    (store : Store) (s : CallInputs21 (ArithmeticColumns23 QM31) (Columns QM31 10))
    (instance_added : s = (I52 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (layout25 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) hfacts hcode)) words tower ext pre index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation))
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    -- (I) input validity of the public input
    (guard : sourcePublicCheck publicInput = true)
    -- (X) public-record transcriptions of (PTOP.GuardModel.installSourceLayout g)
    (w26 : ∀ x, (PTOP.GuardModel.installSourceLayout g).w 26 x = 0)
    -- (X) the qmBase-valued trace (witness) columns
    (hpre : pre ∈ typedColumns qmBase)
    -- (X) fixed-domain statements (linking lane), stage-free
    (geometry : GeoPoint52 (PTOP.GuardModel.installSourceLayout g) qmBase queryPoint) (chart : ChartPoint52 domain queryPoint)
    -- (X) prover-correctness statements
    (degree : ∀ pc : (↥(AD57 s store) → State) × PC50, ∀ c, specPassT (PTOP.GuardModel.physicalRow 0) qmBase (ConcreteSources.aSource qmBase 10)
      (ConcreteSources2Pivot.bSource2 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (TraceModelP.elig (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g)) (TraceModelP.depR (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g)))
      (issued42 (PTOP.GuardModel.installSourceLayout g) (canonicalRep22 qmBase words tower) ext queryPoint foldPoint (withCoins50 s pc.2) store c)
      (ConcreteSources2Pivot.bTyped (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (TraceModelP.elig (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g)) (TraceModelP.depR (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g))) →
      terminalDegree terminal (issued42 (PTOP.GuardModel.installSourceLayout g) (canonicalRep22 qmBase words tower) ext queryPoint foldPoint (withCoins50 s pc.2) store c))
    (valid : ∀ pc : (↥(AD57 s store) → State) × PC50, PTOP.ComposeFinalW.validCov (PTOP.GuardModel.physicalRow 0) qmBase (ConcreteSources.aSource qmBase 10)
      (ConcreteSources2Pivot.bSource2 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (TraceModelP.elig (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g)) (TraceModelP.depR (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g))) terminal
      (ConcreteSources2Pivot.bTyped (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (TraceModelP.elig (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g)) (TraceModelP.depR (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g)))
      (issued42 (PTOP.GuardModel.installSourceLayout g) (canonicalRep22 qmBase words tower) ext queryPoint foldPoint (withCoins50 s pc.2) store)
      (CovPrefix37 (withCoins50 s pc.2) store) (fun tc => ¬ poleTC45 (withCoins50 s pc.2) store (canonicalRep22 qmBase words tower) pre index variant tc)
      (W42 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) (canonicalRep22 qmBase words tower) ext pre index variant queryPoint foldPoint (withCoins50 s pc.2) store))
    (nodes_distinct_added : Function.Injective (PTOP.GuardModel.installSourceLayout g).nodes)
    (helper_balance_added : ∀ lambda chi, helperClear23 pre index variant lambda chi →
    ∑ r, TraceValidityP.helperR pre index variant lambda chi r = 0)
    (material_degree_added : ∀ (mat : Material4) alpha,
    Degree27 10 alpha (oracle23 (PTOP.GuardModel.installSourceLayout g) (canonicalRep22 qmBase words tower) terminal
      (arithmeticColumns23 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (layout25 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) hfacts hcode)) words tower (canonicalRep22 qmBase words tower)
        pre index variant (restrictMaterial21 mat))))
    (material_cube_clear_added : ∀ mat : Material4,
    let z := arithmeticColumns23 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (layout25 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) hfacts hcode)) words tower (canonicalRep22 qmBase words tower)
      pre index variant (restrictMaterial21 mat)
    helperClear23 pre index variant (canonicalRep22 qmBase words tower z.2.lambda)
      (canonicalRep22 qmBase words tower z.2.chi) →
    row14 (PTOP.GuardModel.installSourceLayout g).w (LateRowsPivot.extraCoefficients (PTOP.GuardModel.installSourceLayout g).order (PTOP.GuardModel.installSourceLayout g).first) z.1 =
      cube 10 (oracle23 (PTOP.GuardModel.installSourceLayout g) (canonicalRep22 qmBase words tower) terminal z))
    (padding_support_added : ∀ (ready : Ready21) i,
    (padding23 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (layout25 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) hfacts hcode)) words tower (canonicalRep22 qmBase words tower) ready).active i = true →
    canonicalRep22 qmBase words tower
      ((padding23 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (layout25 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) hfacts hcode)) words tower (canonicalRep22 qmBase words tower) ready).values i) = 0)
    (padding_total_added : ∀ ready : Ready21,
    (∑ i, canonicalRep22 qmBase words tower
      ((padding23 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase (layout25 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) hfacts hcode)) words tower (canonicalRep22 qmBase words tower) ready).values i)) = 0)
    (weights_total : ∀ m k, allocateWeights m k = true)
    (evaluation_total : ∀ q, allocateEvaluation q = true)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)

    -- ADDED wallet key-generation premise, retained explicitly.
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole)
    -- MODEL BINDING: mathematical callbacks; Rust computation is a later link.
    (model_binding : PTOP.QPC.ModelBinding g (canonicalRep22 qmBase words tower) ext queryPoint foldPoint s)
    (lineNode : Nat → M31)
    (NodeEmbedding : ∀ ch, PTOP.QPC.CheckReached s ch → ∀ n,
      (PTOP.GuardModel.sourceIssued g (canonicalRep22 qmBase words tower) ext queryPoint foldPoint ch).node n =
        algebraMap M31 WideE (lineNode n))
    (Geometry : ∀ ch, PTOP.QPC.CheckReached s ch → PTOP.SpecAttemptPivot.geo
      (PTOP.GuardModel.physicalRow 0)
      (PTOP.GuardModel.sourceIssued g (canonicalRep22 qmBase words tower) ext queryPoint foldPoint ch))
    (GeometryBase : ∀ ch, PTOP.QPC.CheckReached s ch → PTOP.TypedSpecPivot.geoBase qmBase
      (PTOP.GuardModel.sourceIssued g (canonicalRep22 qmBase words tower) ext queryPoint foldPoint ch))
    (Embedding : g.embedding = algebraMap QM31 WideE)
    (LastInactive : ∀ ch, PTOP.QPC.CheckReached s ch → PTOP.GuardModel.inactive
      (PTOP.GuardModel.sourceIssued g (canonicalRep22 qmBase words tower) ext queryPoint foldPoint ch) 1023)

 :
    |mass (weightK51 (A := ↥(AD57 s store)) (B := State) (N := 28423216) mu)
      (fun v => PTOP.QPC.quickNativeG063 s store publish0 d v = true) -
      ∑ pc : (↥(AD57 s store) → State) × PC50,
        (uniform pc.1 * mu pc.2) * ((fun pc : (↥(AD57 s store) → State) × PC50 => baselineInput62 (PTOP.GuardModel.physicalRow 0) (PTOP.GuardModel.installSourceLayout g) qmBase words ext tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 terminalShape Code hfacts hcode store s pc publish0
        (fun o => PrivacyGame.Chain.G4 (detFinite62 s store publish0) d (pc.1, encodeObs62 s store publish0 o) = true))) pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 := by
  have installed_check : ∀ ch, s.publicCheck ch =
      decide (PTOP.QPC.IssuedSpec g (canonicalRep22 qmBase words tower) ext queryPoint foldPoint ch) := by
    intro ch
    rw [instance_added]
    rfl
  have sufficient := PTOP.QPC.bound_sufficient g (canonicalRep22 qmBase words tower) ext queryPoint foldPoint s
    model_binding installed_check lineNode NodeEmbedding Geometry GeometryBase Embedding LastInactive
  rw [PTOP.QPC.quick_native_eq s store publish0 sufficient d]
  exact privacy_one_spend_final_eps_np (PTOP.GuardModel.physicalRow 0)
    (PTOP.GuardModel.installSourceLayout g) qmBase words ext tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    terminalShape Code hfacts hcode store s instance_added publish0 guard w26 hpre geometry chart degree valid
    nodes_distinct_added helper_balance_added material_degree_added material_cube_clear_added
    padding_support_added padding_total_added weights_total evaluation_total d mu nu walletKeys_added epsPole hEps

#check privacy_one_spend_final_quick_eps_np
#print axioms privacy_one_spend_final_quick_eps_np
end PTOP.AspisPrivacyCertificate62
end
