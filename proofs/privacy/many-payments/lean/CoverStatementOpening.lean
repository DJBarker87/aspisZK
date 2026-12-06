import CoverOpeningPrefix
import CoverPublishedSample
import V1GuardRefusal

/-! Original statement premises discharge the clear arithmetic contracts.
A published public draw supplies the remaining public early-guard input. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close ManySpend.PublicSampler PTOP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeStaged32P
open PTOP.ComposeFactor33P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- Existing clear cube, degree and padding fields discharge both native
arithmetic contracts; no validity at poles is used. -/
theorem statement_clear_arithmetic (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) :
    ClearBoundaries (withCoins50 a.s pc) ∧ ClearTerminal (withCoins50 a.s pc) := by
  rw [h.instance_added]
  constructor
  · apply installed_clear_boundaries
    exact ⟨h.nodes_distinct_added,h.helper_balance_added,h.material_degree_added,
      h.material_cube_clear_added,h.padding_support_added,h.padding_total_added⟩
  · apply installed_clear_terminal
    exact ⟨h.nodes_distinct_added,h.helper_balance_added,h.material_degree_added,
      h.material_cube_clear_added,h.padding_support_added,h.padding_total_added⟩

/-- Opening start needs only one passing public early-guard input. -/
theorem statement_opening_start (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) (entry : publicEntry (pubView a.s a.store) pc)
    (alpha : List Q4) (length : alpha.length = 10) (pass : a.earlyGuard alpha = true)
    (state : State) : (OpeningFrame5.start 2 state).address ∈ AD57 a.s a.store := by
  obtain ⟨boundaries,terminal⟩ := statement_clear_arithmetic a epsChk h pc
  apply opening_start_addresses_of_entry a.s a.store h.precheck_added h.guard_added pc entry
    (statement_helper_reachable a epsChk h pc) boundaries terminal (h.c2width pc) alpha length _ state
  rw [h.instance_added]
  exact pass

/-- A successful public attempt supplies a passing length-ten input, so the
opening-start premise is not a new payment-side restriction. -/
theorem published_early_pass (P : PublicProtocol pivot F E) {Pi : Type}
    (v : PublicView) (pc : PC50) (pv : State) (publish0 : Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint) (out : Pi × List (Bytes × State))
    (h : attemptDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv publish0 k seed = .inr (some out)) :
    ∃ alpha : List Q4, alpha.length = 10 ∧ P.earlyGuard alpha = true := by
  unfold attemptDraw at h
  obtain ⟨_,control,_⟩ := render_sample _ _ _ _ _ _ _ _ h
  have pass := (lateControl_clear _ _ _ _ control).1
  refine ⟨(ComposeArithmetic27P.unpack_public27
    (ComposeChallenge40P.decodeControl40 (publicTCReader seed.tc)).1).alpha,
    received_alpha_length _,?_⟩
  exact pass

/-- Transcript residual after all start/challenge/advance and simple semantic
rows are discharged. Only field-bearing and opening payloads remain. -/
theorem statement_transcript_of_field_opening (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) (entry : publicEntry (pubView a.s a.store) pc)
    (alpha : List Q4) (length : alpha.length = 10) (pass : a.earlyGuard alpha = true)
    (g : GamePublication)
    (sem : ∀ r, 14 ≤ r → r < 27 →
      frameAddress a.s.publicInput (.semantic (g.answer10 (3*r)) r
        (semanticPayload10 g r).1 (semanticPayload10 g r).2) ∈ AD57 a.s a.store)
    (opening : ∀ r, 27 ≤ r → r < 31 →
      (OpeningFrame5.absorb (openingRow10 g r).before r (g.payload10 r)).address ∈ AD57 a.s a.store)
    (scanner : (OpeningFrame5.absorb (scanner10 g).before 31 (scanner10 g).payload).address ∈ AD57 a.s a.store)
    (rho : (OpeningFrame5.absorb (rhoRow10 g).before 32 []).address ∈ AD57 a.s a.store) :
    ∀ z ∈ transcriptReads10 a.s.publicInput g, z.1 ∈ AD57 a.s a.store := by
  exact statement_transcript_of_payloads a epsChk h pc entry g sem
    (statement_opening_start a epsChk h pc entry alpha length pass _) opening scanner rho

end ManySpend.Cover
end
#print axioms ManySpend.Cover.statement_clear_arithmetic
#print axioms ManySpend.Cover.statement_opening_start
#print axioms ManySpend.Cover.published_early_pass
#print axioms ManySpend.Cover.statement_transcript_of_field_opening
