import RplPremFixBPredCore

/-! Extracts `accepted40 tc = true` and `∀ rec ∈ pub.records, 32 ≤ rec.payload.length`
from a publishing `callDraw` outcome. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.FixB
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
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisR1
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl
open ManySpend.RplPrem ManySpend.RplPrem.B2a ManySpend.RplPrem.Grammar ManySpend.RplPrem.Labels
open PTOP.AspisPrivacyCertificate62
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

section DrawPred
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions finiteReader publicTCReader

theorem attemptDraw_records_and_accepted (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some (pub, replay))) :
    accepted40 (publicTCReader seed.tc) = true ∧
    ∀ rec ∈ pub.records, 32 ≤ rec.payload.length := by
  unfold attemptDraw at h
  obtain ⟨hacc, fields, he⟩ := SimFresh.render_published _ _ _ _ _ _ _ (pub, replay) h
  refine ⟨hacc, ?_⟩
  have hp := congrArg Prod.fst he
  dsimp only at hp
  intro rec hrec
  rw [hp] at hrec
  simp only [publicPublication, publicPublish, pubOf50] at hrec
  exact recordsOf50_len_ge32 g (canonicalRep22 base words tower) ext _ _ rec hrec

theorem callDraw_records_and_accepted (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    accepted40 (publicTCReader (tape j).tc) = true ∧
    ∀ rec ∈ pub.records, 32 ≤ rec.payload.length := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some r =>
    obtain ⟨i, out⟩ := r
    rw [ho] at h
    have hstep := SimFresh.runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hstep
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr op =>
      cases op with
      | none => simp [modelOutput31] at h
      | some o =>
        obtain ⟨p, log⟩ := o
        simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hij, hpub, _⟩ := h
        subst j pub
        exact attemptDraw_records_and_accepted pivot g base words layout tower ext terminal
          queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig i.val (tape i) p log hstep

end DrawPred
end ManySpend.RplPrem.FixB
end
#print axioms ManySpend.RplPrem.FixB.callDraw_records_and_accepted
