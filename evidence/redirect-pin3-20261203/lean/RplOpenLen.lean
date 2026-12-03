import RplB2cSampled

/-! Opening length (`hOpenLen`) for published calls of `ManySpend.PublicSampler.callDraw`:
every published call has `pub.openings.length = 22` (hence `≤ 22`). -/

noncomputable section
open Classical
namespace ManySpend.Rpl.Openings
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl.B2c
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw

section OpenLen
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

theorem callDraw_published_pubOf50 (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    ∃ fields : URecord F 22 × V F E 10 64 22,
      pub = pubOf50 g (canonicalRep22 base words tower) ext
        (decodePublic40 (publicTCReader (tape j).tc)).queries
        (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr)
        (injectU fields.1 + fields.2.2) := by
  have ha := callDraw_selected_attempt pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h
  unfold attemptDraw at ha
  obtain ⟨fields, _, hp⟩ := render_published_sample _ _ _ _ _ _ _ (pub, replay) ha
  exact ⟨fields, congrArg Prod.fst hp⟩

theorem callDraw_openings_length_eq_22 (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    pub.openings.length = 22 := by
  obtain ⟨fields, rfl⟩ := callDraw_published_pubOf50 pivot g base words layout tower ext terminal
    queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig tape j pub replay h
  simp [pubOf50, openingsOf50]

theorem callDraw_openings_length_le_22 (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    pub.openings.length ≤ 22 :=
  le_of_eq (callDraw_openings_length_eq_22 pivot g base words layout tower ext terminal
    queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig tape j pub replay h)

/-- Umbrella theorem for `hOpenLen` at `ManySpend.Rpl.provider`'s own `callDraw`. -/
theorem rpl_provider_hOpenLen :
    ∀ v pc dig tape j pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) →
      pub.openings.length ≤ 22 :=
  fun v pc dig tape j pub replay h =>
    callDraw_openings_length_le_22 pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig tape j pub replay h

end OpenLen
end ManySpend.Rpl.Openings
end
#print axioms ManySpend.Rpl.Openings.callDraw_published_pubOf50
#print axioms ManySpend.Rpl.Openings.callDraw_openings_length_eq_22
#print axioms ManySpend.Rpl.Openings.callDraw_openings_length_le_22
#print axioms ManySpend.Rpl.Openings.rpl_provider_hOpenLen
