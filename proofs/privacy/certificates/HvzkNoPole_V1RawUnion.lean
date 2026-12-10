import V1RawUnion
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


open PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


open PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate58eP

#check raw_model_g4
theorem approx_raw_union_np {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) epsChk)
    (pc : (AU a → State) × PC50) :
    let i := stmtOf sel d pc.1
    let t := a i
    let localPC := (restrictTable a i pc.1,pc.2)
    let event := fun y => G4A (det a publish0) sel (observeRaw a publish0 d)
      (pc.1,observationIn a publish0 i (gmFinite62 t.s t.store publish0 localPC y)) = true ∧
        ¬badI58 t.s t.store localPC y
    let eps := epsChk
    mass (v58 t.s t.store localPC) event ≤ rawBaseline a publish0 sel d pc + CallLawPivot.K * eps ∧
    rawBaseline a publish0 sel d pc ≤ mass (v58 t.s t.store localPC) event +
      mass (v58 t.s t.store localPC) (badI58 t.s t.store localPC) + CallLawPivot.K * eps := by
  let i := stmtOf sel d pc.1
  let t := a i
  have hs := hyp pc.1
  have core := approxInputRawV1_np pivot t.g t.base t.words t.ext t.tower t.pre t.index t.variant t.terminal
    t.allocateWeights t.allocateEvaluation t.data t.publicInput t.history t.domain t.queryPoint
    t.foldPoint t.earlyGuard t.traceGuard t.guard4 t.terminalShape t.Code t.hfacts t.hcode
    t.store t.s hs.instance_added (restrictTable a i pc.1,pc.2) publish0 hs.guard hs.w26 hs.hpre
    hs.geometry hs.chart (hs.degree _) (hs.valid _) epsChk (fun j => by
      convert hs.hChk (restrictTable a i pc.1,pc.2) j using 1
      all_goals exact mass_uniform_fintype_congr62 _ _ _)
    (fun o => G4 (rawDet a i) d (pc.1,o) = true)
  dsimp only
  simp only [raw_model_g4]
  constructor
  · convert core.1 using 1
    all_goals first | exact mass_fintype_congr62 _ _ _ _ | (unfold rawBaseline; rfl)
  · convert core.2 using 1
    all_goals first | exact mass_pair_plus_enum62 _ _ _ _ _ _ | (unfold rawBaseline; rfl)

#print axioms approx_raw_union_np
theorem rawBaseline_unit_np {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2)
    (pc : (AU a → State) × PC50) :
    0 ≤ rawBaseline a publish0 sel d pc ∧ rawBaseline a publish0 sel d pc ≤ 1 := by
  let i := stmtOf sel d pc.1
  let t := a i
  exact baselineInput_unit69 pivot t.g t.base t.words t.ext t.tower t.pre t.index t.variant t.terminal
    t.allocateWeights t.allocateEvaluation t.data t.publicInput t.history t.domain t.queryPoint
    t.foldPoint t.earlyGuard t.traceGuard t.guard4 t.terminalShape t.Code t.hfacts t.hcode
    t.store t.s (restrictTable a i pc.1,pc.2) publish0
    (fun o => G4 (rawDet a i) d (pc.1,o) = true)

#print axioms raw_model_g4
#print axioms approx_raw_union_np
#print axioms rawBaseline_unit_np
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
