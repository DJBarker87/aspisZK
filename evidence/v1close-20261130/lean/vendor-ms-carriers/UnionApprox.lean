import AdaptiveAspisCarriers
import CarrierIdealTransport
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


open PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


open PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate58eP

def idealObserver {R : Type} {Q1 Q2 : Nat} (i : I) (h : AU a → State)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2) :
    TwoPhase ↥(AD57 (a i).s (a i).store) State (Obs62 (a i).s (a i).store publish0) R Q1 Q2 :=
  Carrier.fixedObserver (addressIn a i) (observationIn a publish0 i)
    (anchor57 (a i).s (a i).store) h
    (fun o => programmed (det a publish0 i) (observationIn a publish0 i o) h) d

theorem g4_union {R : Type} {Q1 Q2 : Nat} (i : I) (h : AU a → State)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)
    (o : Obs62 (a i).s (a i).store publish0) :
    G4 (detFinite62 (a i).s (a i).store publish0) (idealObserver a publish0 i h d)
      (restrictTable a i h,o) = G4 (det a publish0 i) d (h,observationIn a publish0 i o) :=
  Carrier.g4_lift (addressIn a i) (address_injective a i) (observationIn a publish0 i)
    (anchor57 (a i).s (a i).store) (detFinite62 (a i).s (a i).store publish0)
    (det a publish0 i) (det_local a publish0 i) d h o

theorem approx_union {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) epsChk)
    (pc : (AU a → State) × PC50) :
    let i := stmtOf sel d pc.1
    let t := a i
    let localPC := (restrictTable a i pc.1,pc.2)
    let event := fun y => G4A (det a publish0) sel d
      (pc.1,observationIn a publish0 i (gmFinite62 t.s t.store publish0 localPC y)) = true ∧
        ¬badI58 t.s t.store localPC y
    let eps := (((4096 * PTOP.ComposeStop45P.fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk)
    mass (v58 t.s t.store localPC) event ≤ baselineAdaptive a publish0 sel d pc + CallLawPivot.K * eps ∧
    baselineAdaptive a publish0 sel d pc ≤ mass (v58 t.s t.store localPC) event +
      mass (v58 t.s t.store localPC) (badI58 t.s t.store localPC) + CallLawPivot.K * eps := by
  let i := stmtOf sel d pc.1
  let t := a i
  have hs := hyp pc.1
  have core := approxFamilyW62 pivot t.g t.base t.words t.ext t.tower t.pre t.index t.variant t.terminal
    t.allocateWeights t.allocateEvaluation t.data t.publicInput t.history t.domain t.queryPoint
    t.foldPoint t.earlyGuard t.traceGuard t.guard4 t.terminalShape t.Code t.hfacts t.hcode
    t.store t.s hs.instance_added publish0 hs.guard hs.w26 hs.hpre hs.geometry hs.chart hs.degree hs.valid
    epsChk (fun pc j => by
      convert hs.hChk pc j using 1
      all_goals exact mass_uniform_fintype_congr62 _ _ _) (idealObserver a publish0 i pc.1 d) (restrictTable a i pc.1,pc.2)
  have tests (o : Obs62 t.s t.store publish0) :
      G4 (detFinite62 t.s t.store publish0) (idealObserver a publish0 i pc.1 d)
        (restrictTable a i pc.1,o) =
      G4A (det a publish0) sel d (pc.1,observationIn a publish0 i o) :=
    g4_union a publish0 i pc.1 d o
  simp only [tests] at core
  constructor
  · convert core.1 using 1
    all_goals first | exact mass_fintype_congr62 _ _ _ _ | (unfold baselineAdaptive; rfl)
  · convert core.2 using 1
    all_goals first | exact mass_pair_plus_enum62 _ _ _ _ _ _ | (unfold baselineAdaptive; rfl)

#print axioms g4_union
#print axioms approx_union
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
