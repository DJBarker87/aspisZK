import PublicSamplerCore
import PublicSeedCore
import PublicAverageCongr
import V1Simulator

noncomputable section
open Classical
namespace ManySpend.PublicSampler
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] Finset.univ Fintype.card supportT publicJoint publicTCReader publicIssued

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)


/-- Public support for field sampling, indexed only by received public challenges. -/
abbrev FieldSeed (t : ReplayTC → State) :=
  ↥(supportT pivot base terminal
    (publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint (publicTCReader t)))

/-- Recover the seed domain from the selected sampler's type, without copying
its layout numerals into the embedding. -/
abbrev DomainOf {X Y : Type} (_ : X → Y) := X
abbrev JointSeed := DomainOf (publicJoint pivot g base words layout tower)

/-- One concrete public draw. No source cover, witness, or private columns enter
this seed type. The dependent components are sampled in seedExpect's order. -/
abbrev AttemptSeed := DependentSeed (ReplayTC → State) (JointSeed pivot g base words layout tower)
  (fun t => PublicTR (decodePublic40 (publicTCReader t)).queries → State)
  (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint)

#check AttemptSeed

/-- Ordered finite sampling law, rather than uniformity of the dependent sigma. -/
def seedExpect
    (test : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint → ℚ) : ℚ :=
  dependentExpect test

#check seedExpect

/-- Every public draw is normalized, including failed field checks. -/
theorem seedExpect_const (q : ℚ) :
    seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint (fun _ => q) = q := by
  letI (t : ReplayTC → State) : Nonempty (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t) :=
    (PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal
      (fun _ : Unit => publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
        (publicTCReader t)) ()).to_subtype
  exact dependentExpect_const q

#print axioms seedExpect_const

/-- The sampler-failure decision uses classical equality on an abstract draw;
no concrete field-vector equality decision is normalized. -/
def attemptSample (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    Option (Option (URecord F 22 × V F E 10 64 22)) :=
  if publicJoint pivot g base words layout tower seed.joint = none then none else
    some (fieldDraw pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      terminal (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint (publicTCReader seed.tc)) seed.fields)

#check attemptSample

/-- Deterministic outcome from the public draw, preserving the full publisher. -/
def attemptDraw {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    Outcome31 (Pi × List (Bytes × State)) :=
  let tc := publicTCReader seed.tc
  let emit := fun fields (_ : Unit) => publicPublication g (canonicalRep22 base words tower) ext
    v publish0 pv (publicCoins pc k).1 tc fields seed.tr
  render32 (publicEnvironment v pc pv k) (gatesAt (publicChallengeGates earlyGuard traceGuard guard4) tc)
    emit () () () (attemptSample pivot g base words layout tower ext terminal queryPoint foldPoint seed)

#check attemptDraw

/-- Exact full-outcome law of the deterministic draw, for every rational test.
No baseline-public or operational-law premise is assumed. -/
theorem attemptDraw_law {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (k : Nat)
    (test : Outcome31 (Pi × List (Bytes × State)) → ℚ) :
    seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      (fun seed => test (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc pv publish0 k seed)) =
    simAttemptExpect pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k test := by
  unfold seedExpect dependentExpect simAttemptExpect
  apply average_congr_enum
  intro t
  dsimp only
  apply average_congr_enum
  intro tr
  let tc := publicTCReader t
  let issued := publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc
  have hn := PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal (fun _ : Unit => issued) ()
  letI : Nonempty (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t) := hn.to_subtype
  let render := fun sampled => render32 (publicEnvironment v pc pv k)
    (gatesAt (publicChallengeGates earlyGuard traceGuard guard4) tc)
    (fun fields (_ : Unit) => publicPublication g (canonicalRep22 base words tower) ext
      v publish0 pv (publicCoins pc k).1 tc fields tr) () () () sampled
  have inner (j : JointSeed pivot g base words layout tower) :
      average (fun f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t =>
        test (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc pv publish0 k ⟨t,tr,j,f⟩)) =
      if publicJoint pivot g base words layout tower j = none then test (render none) else
        publicFieldExpect pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          terminal (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          issued (fun y => test (render (some y))) := by
    by_cases h : publicJoint pivot g base words layout tower j = none
    · simp only [attemptDraw,attemptSample,h,ite_true,average_const]
      rfl
    · simp only [attemptDraw,attemptSample,h,ite_false]
      exact fieldDraw_law pivot base _ _ terminal _ issued (fun y => test (render (some y)))
  simp_rw [inner]
  exact failure_choice (publicJoint pivot g base words layout tower) _ _

end Simulator
end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.attemptDraw_law
#print axioms ManySpend.PublicSampler.seedExpect_const
