import V1OriginalHypotheses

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

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-! PROVENANCE: archive/wip/privacy/pv-ms-embed,
43546c5b8b73472db28e59abb53a6926c9f20241,
evidence/ms-embed-20261130/lean/AspisStoreUniform.lean,
sha256 84482596031adaff75cb4a8ce699b9cd4b6ec95458f33a04c1cf11705cc0ee25.
Explicitly requested port. The same two lemmas are stated directly over AspisData
at this pin, and generalized to independent arbitrary history/store parameters.
Only degree and valid mention store; instance_added rebinds the history. -/
/-- Rebind just the wallet nonce store and history. The call is rebuilt from
that history; witness, attempt data, public input and all protocol fields remain. -/
def atWalletState (a : AspisData pivot F E) (history : AspisRR.History)
    (store : PVSim.Prelude.Store) : AspisData pivot F E :=
  { a with
    history := history
    store := store
    s := I52 pivot a.g a.base
      (layout25 pivot a.g a.terminalShape.toSelectedShape.toPublicShape a.hfacts.pv_notin
        (countShape_of_family pivot a.g a.hfacts a.hcode)) a.words a.tower a.ext
      a.pre a.index a.variant a.terminal a.data a.publicInput history a.domain a.queryPoint
      a.foldPoint a.earlyGuard a.traceGuard a.guard4 a.allocateWeights a.allocateEvaluation }

theorem original_any_store (a : AspisData pivot F E)
    (h0 : OriginalHypotheses a) (history : AspisRR.History) (store : PVSim.Prelude.Store)
    (deg : ∀ {C D : Type} (s : CallInputs21 C D) (store : PVSim.Prelude.Store) (c : TCs42 s store),
      terminalDegree a.terminal (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext
        a.queryPoint a.foldPoint s store c))
    (val : ∀ {C D : Type} (s : CallInputs21 C D) (store : PVSim.Prelude.Store),
      PTOP.ComposeFinalW.validCov pivot a.base (ConcreteSources.aSource a.base 10)
        (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
        a.terminal
        (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
        (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint s store)
        (CovPrefix37 s store)
        (fun tc => ¬ poleTC45 s store (canonicalRep22 a.base a.words a.tower) a.pre a.index a.variant tc)
        (W42 pivot a.g (canonicalRep22 a.base a.words a.tower) a.ext a.pre a.index a.variant
          a.queryPoint a.foldPoint s store)) :
    OriginalHypotheses (atWalletState a history store) :=
  { h0 with
    instance_added := rfl
    degree := fun pc c _ => deg _ _ c
    valid := fun pc => val _ _ }

theorem statement_any_store (a : AspisData pivot F E)
    (h0 : OriginalHypotheses a)
    (deg : ∀ {C D : Type} (s : CallInputs21 C D) (store : PVSim.Prelude.Store) (c : TCs42 s store),
      terminalDegree a.terminal (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext
        a.queryPoint a.foldPoint s store c))
    (val : ∀ {C D : Type} (s : CallInputs21 C D) (store : PVSim.Prelude.Store),
      PTOP.ComposeFinalW.validCov pivot a.base (ConcreteSources.aSource a.base 10)
        (ConcreteSources2Pivot.bSource2 pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
        a.terminal
        (ConcreteSources2Pivot.bTyped pivot a.g a.base (TraceModelP.elig pivot a.g) (TraceModelP.depR pivot a.g))
        (issued42 a.g (canonicalRep22 a.base a.words a.tower) a.ext a.queryPoint a.foldPoint s store)
        (CovPrefix37 s store)
        (fun tc => ¬ poleTC45 s store (canonicalRep22 a.base a.words a.tower) a.pre a.index a.variant tc)
        (W42 pivot a.g (canonicalRep22 a.base a.words a.tower) a.ext a.pre a.index a.variant
          a.queryPoint a.foldPoint s store))
    (epsChk : ℚ) (hEps : 0 ≤ epsChk) :
    ∀ history store, StatementHypotheses (atWalletState a history store) epsChk := fun history store =>
  original_to_statement _ (original_any_store a h0 history store deg val) epsChk hEps

end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
#print axioms PTOP.AspisPrivacyCertificate62.AdaptiveAspis.atWalletState
#print axioms PTOP.AspisPrivacyCertificate62.AdaptiveAspis.original_any_store
#print axioms PTOP.AspisPrivacyCertificate62.AdaptiveAspis.statement_any_store
