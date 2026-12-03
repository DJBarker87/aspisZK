import RplPublicationCoherence

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeArithmetic27P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Fields
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

theorem attemptSample_fields
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (fields : URecord F 22 × V F E 10 64 22)
    (h : attemptSample pivot g base words layout tower ext terminal queryPoint foldPoint seed =
      some (some fields)) : fields = (seed.fields.val.1.val, seed.fields.val.2) := by
  unfold attemptSample at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    unfold fieldDraw at h
    split at h
    · exact (Option.some.inj h).symm
    · simp at h

theorem attemptDraw_leaves_coherent (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some (pub,replay))) :
    OpeningLeavesCoherent pub := by
  unfold attemptDraw at h
  obtain ⟨fields, hs, he⟩ := render_published_sampled _ _ _ _ _ _ _ (pub,replay) h
  have hf := attemptSample_fields pivot g base words layout tower ext terminal queryPoint foldPoint
    seed fields hs
  rw [hf] at he
  have hp := congrArg Prod.fst he
  dsimp only at hp
  rw [hp]
  exact sampled_pub_leaves_coherent pivot g base words tower ext terminal queryPoint foldPoint
    (publicTCReader seed.tc) _ seed.fields

theorem callDraw_leaves_coherent (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay))) :
    OpeningLeavesCoherent pub := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some r =>
    obtain ⟨i,out⟩ := r
    rw [ho] at h
    have hstep := SimFresh.runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hstep
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr op =>
      cases op with
      | none => simp [modelOutput31] at h
      | some o =>
        obtain ⟨p,log⟩ := o
        simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hij,hpub,hlog⟩ := h
        subst j pub replay
        exact attemptDraw_leaves_coherent pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig i.val (tape i) p log hstep

theorem callDraw_targetCoherent (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay))) :
    TargetCoherent (treeTasks pub) :=
  treeTasks_targetCoherent pub
    (callDraw_positions_bounded pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape j pub replay h)
    (callDraw_leaves_coherent pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape j pub replay h)

end Fields
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.attemptSample_fields
#print axioms ManySpend.Rpl.attemptDraw_leaves_coherent
#print axioms ManySpend.Rpl.callDraw_leaves_coherent
#print axioms ManySpend.Rpl.callDraw_targetCoherent
