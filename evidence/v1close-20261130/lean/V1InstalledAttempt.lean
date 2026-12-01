import V1InstalledTR
import V1AttemptPublic
import V1Simulator

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeReplayX PTOP.ComposeInstance42P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.T1AssemblyPivot
open PTOP.ComposeChallenge40P PTOP.ComposeSeparation36sP
open PTOP PTOP.ComposeCheckZero PTOP.ComposeInstance44P PTOP.ComposeFactor33P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic18P
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

attribute [local irreducible] publicTRPositions finiteReader publicTCReader Finset.univ

section Installed
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (early : List Q4 → Bool) (trace guard : PublicChallenges7 → Bool)
    (weights : OpeningMaterial21 → E5 → Bool) (evaluation : Vector5 256 → Bool)

set_option hygiene false in
local notation "S" => I52 pivot g base layout words tower ext pre index variant terminal data
  publicInput history domain queryPoint foldPoint early trace guard weights evaluation

/-- Fresh coins change no component of the separately named public view. -/
theorem pubView_withCoins {C D : Type} (s : CallInputs21 C D) (st : Store) (pc : PC50) :
    pubView (withCoins50 s pc) st = pubView s st := by
  change PublicView.mk s.publicInput s.variant
    ⟨fun k => ((withCoins50 s pc).data k).available,st,s.history⟩ = pubView s st
  simp only [withCoins_available]
  rfl

/-- Complete installed attempt equality in the passing-early-guard branch.
There is no coverage or successful-opening assumption in this statement. -/
theorem installed_attempt_public_passing (pc : PC50) (store : Store)
    (hguard : sourcePublicCheck publicInput = true)
    (entry : EntersMaterial44 (withCoins50 S pc) store)
    (hpivot : pivot ∉ g.inactive)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal)
    (hw : ∀ m k, weights m k = true) (he : ∀ v, evaluation v = true)
    (alpha : List Q4) (length : alpha.length = 10) (pass : early alpha = true)
    {Pi : Type} (publish0 : Publication → Pi) (pv : State)
    (k : Nat) (hk : k < 8) (test : Outcome31 (Pi × List (Bytes × State)) → ℚ) :
    expect (attemptLaw32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      terminal (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g (canonicalRep22 base words tower) ext queryPoint foldPoint (withCoins50 S pc) store) id
      (joint42 pivot g base words layout tower (withCoins50 S pc) store)
      (finitePublishX g (canonicalRep22 base words tower) ext (withCoins50 S pc) store publish0 pv k)
      (env42 (withCoins50 S pc) store (fun _ => pv) k) (gates42 (withCoins50 S pc) store) ())
      (test ∘ mapOutcomeX Subtype.val) =
    simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint early trace guard
      (pubView S store) pc pv publish0 k test := by
  have hTC := installed_replayTC_coverage pivot g base layout words tower ext pre index variant terminal
    data publicInput history domain queryPoint foldPoint early trace guard weights evaluation
    pc store hguard entry hpivot facts hw he alpha length pass
  have hTR := installed_TR_coverage pivot g base layout words tower ext pre index variant terminal
    data publicInput history domain queryPoint foldPoint early trace guard weights evaluation
    pc store hguard entry hpivot facts hw he alpha length pass
  have law := finite_attempt_public pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    terminal (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    g (canonicalRep22 base words tower) ext queryPoint foldPoint (withCoins50 S pc) store publish0 pv
    (joint42 pivot g base words layout tower (withCoins50 S pc) store)
    (env42 (withCoins50 S pc) store (fun _ => pv) k) k hk hTC hTR test
  have hpre : publicPrecheck (pubView S store) = true := by
    rw [← precheck_public S store pc]
    exact precheck52 pivot g base layout words tower (canonicalRep22 base words tower) ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint early trace guard weights evaluation hguard
  have joint := joint42_failure_public pivot g base words layout tower S store pc hpre
    ((entry_public S store pc).mp entry)
  refine law.trans ?_
  dsimp only
  erw [joint]
  simp only [environment_public S store pc pv ⟨k,hk⟩,withCoins_publicCoins S pc k hk,
    pubView_withCoins S store pc]
  rfl
end Installed
#print axioms pubView_withCoins
#print axioms installed_attempt_public_passing
end V1Close
