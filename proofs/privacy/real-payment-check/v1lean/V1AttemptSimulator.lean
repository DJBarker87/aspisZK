import V1FiniteEnumeration
import V1AttemptPublic
import V1Simulator

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeReplayX PTOP.ComposeInstance42P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.T1AssemblyPivot
open PTOP.ComposeChallenge40P PTOP.ComposeSeparation36sP
open PTOP PTOP.ComposeInstance44P PTOP.ComposeFactor33P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic18P
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

attribute [local irreducible] publicTRPositions finiteReader publicTCReader Finset.univ

/-- Fresh coins change no component of the separately named public view. -/
theorem pubView_withCoins {C D : Type} (s : CallInputs21 C D) (st : Store) (pc : PC50) :
    pubView (withCoins50 s pc) st = pubView s st := by
  change PublicView.mk s.publicInput s.variant
    ⟨fun k => ((withCoins50 s pc).data k).available,st,s.history⟩ = pubView s st
  simp only [withCoins_available]
  rfl

section Generic
variable {F E C D : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (early : List Q4 → Bool) (trace guard : PublicChallenges7 → Bool)

/-- Pure attempt-to-simulator normalization, isolated from the large installed
I52 record. Coverage has its separate installed discharge. -/
theorem covered_attempt_simulator (s : CallInputs21 C D) (pc : PC50) (store : Store)
    (hpre : publicPrecheck (pubView s store) = true)
    (entry : publicEntry (pubView s store) pc)
    (hearly : s.arith4.extraMaskOk = early) (htrace : s.traceGuard = trace) (hguard4 : s.guard4 = guard)
    (hTC : CoversReplayTC (guarded33 (withCoins50 s pc) store))
    (hTR : ∀ tc, CoversTR (guarded33 (withCoins50 s pc) store) (publicTRPositions (decodePublic40 tc).queries))
    {Pi : Type} (publish0 : Publication → Pi) (pv : State)
    (k : Nat) (hk : k < 8) (test : Outcome31 (Pi × List (Bytes × State)) → ℚ) :
    expect (attemptLaw32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      terminal (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g (canonicalRep22 base words tower) ext queryPoint foldPoint (withCoins50 s pc) store) id
      (joint42 pivot g base words layout tower (withCoins50 s pc) store)
      (finitePublishX g (canonicalRep22 base words tower) ext (withCoins50 s pc) store publish0 pv k)
      (env42 (withCoins50 s pc) store (fun _ => pv) k) (gates42 (withCoins50 s pc) store) ())
      (test ∘ mapOutcomeX Subtype.val) =
    simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint early trace guard
      (pubView s store) pc pv publish0 k test := by
  have law := finite_attempt_public pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    terminal (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    g (canonicalRep22 base words tower) ext queryPoint foldPoint (withCoins50 s pc) store publish0 pv
    (joint42 pivot g base words layout tower (withCoins50 s pc) store)
    (env42 (withCoins50 s pc) store (fun _ => pv) k) k hk hTC hTR test
  have joint := joint42_failure_public pivot g base words layout tower s store pc hpre
    entry
  have scalar : push uniform (joint42 pivot g base words layout tower (withCoins50 s pc) store) none =
      push uniform (publicJoint pivot g base words layout tower) none :=
    (congrFun (push_uniform_enumeration (inferInstance) _
      (joint42 pivot g base words layout tower (withCoins50 s pc) store)) none).trans
      (joint.trans (congrFun (push_uniform_enumeration _ (inferInstance)
        (publicJoint pivot g base words layout tower)) none))
  rw [law]
  dsimp only
  rw [scalar]
  simp only [environment_public s store pc pv ⟨k,hk⟩,withCoins_publicCoins s pc k hk,
    pubView_withCoins s store pc]
  have ha : (withCoins50 s pc).arith4.extraMaskOk = early := hearly
  have ht : (withCoins50 s pc).traceGuard = trace := htrace
  have hg : (withCoins50 s pc).guard4 = guard := hguard4
  simp only [ha,ht,hg]
  unfold simAttemptExpect
  congr!
  all_goals exact Subsingleton.elim _ _
end Generic
#print axioms pubView_withCoins
#print axioms covered_attempt_simulator
end V1Close
