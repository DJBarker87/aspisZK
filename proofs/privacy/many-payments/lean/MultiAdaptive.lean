import AspisAdaptivePublicSimulator

noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.MultiAdaptive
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
attribute [local irreducible] layout25 withCoins50
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ


open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate51P
open V1Close ManySpend.AdaptivePublic PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.PrivacyGame.Chain.Adaptive
open ManySpend.FiniteTree
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

variable {I : Type} [Fintype I] [Nonempty I]
variable (P : I → PublicProtocol pivot F E)
    (aw : I → OpeningMaterial21 → E5 → Bool) (ae : I → Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore)

set_option hygiene false in
local notation "a" => fun i => ManySpend.AdaptivePublic.candidateData (P i) (aw i) (ae i) (w i) (x i) (st i)

/-- Heterogeneous RAW comparator transport: there is no witness-dependent observation
encoding in the kernel's test. The selected statement remains adaptive. -/
theorem rawBaseline_public {Pi R : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) epsChk)
    (pc : (AU a → State) × PC50) :
    rawBaseline a publish0 sel d pc =
      let i := stmtOf sel d pc.1
      ManySpend.AdaptivePublic.publicKernel (P i) publish0 (pubView (a i).s (a i).store) pc.2
        (pc.1 (addressIn a i (anchor57 (a i).s (a i).store)))
        (fun o => G4 (rawDet a i) d (pc.1,o) = true) := by
  dsimp only
  unfold rawBaseline
  let i := stmtOf sel d pc.1
  have h := hyp pc.1
  exact baseline_public_at_anchor pivot (P i).g (P i).base (P i).words (P i).ext (P i).tower
    (w i).pre (w i).index (w i).variant (P i).terminal (aw i) (ae i) (w i).data (x i) (st i).history
    (P i).domain (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).terminalShape (P i).Code (P i).hfacts (P i).hcode
    (st i).nonces (a i).s (restrictTable a i pc.1,pc.2) publish0
    (fun o => G4 (rawDet a i) d (pc.1,o) = true)
    h.instance_added h.guard
    ⟨h.nodes_distinct_added,h.helper_balance_added,h.material_degree_added,
      h.material_cube_clear_added,h.padding_support_added,h.padding_total_added⟩
    h.weights_total h.evaluation_total

/-- Adaptive one-payment comparison with the statement-selected public-only simLaw kernel.
All original selected-statement premises and the wallet product law remain.
This is the theorem to instantiate with the finite campaign prefix observer. -/
theorem privacy_public {Pi R : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
    {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) epsChk)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    |mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
        (fun z => nativeRaw a publish0 sel d z.1 z.2.1 = true) -
      ∑ pc : (AU a → State) × PC50, (uniform pc.1 * mu pc.2) *
        (let i := stmtOf sel d pc.1
         ManySpend.AdaptivePublic.publicKernel (P i) publish0 (pubView (a i).s (a i).store) pc.2
           (pc.1 (addressIn a i (anchor57 (a i).s (a i).store)))
           (fun o => G4 (rawDet a i) d (pc.1,o) = true))| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) +
        56/(2 : ℚ)^190 := by
  have core := privacy_raw_union a publish0 sel d epsChk hyp mu nu walletKeys
  simpa only [rawBaseline_public P aw ae w x st publish0 sel d epsChk hyp] using core

end ManySpend.MultiAdaptive
end
#print axioms ManySpend.MultiAdaptive.rawBaseline_public
#print axioms ManySpend.MultiAdaptive.privacy_public
