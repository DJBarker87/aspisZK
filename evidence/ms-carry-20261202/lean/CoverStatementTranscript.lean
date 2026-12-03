import CoverSemanticRows
import AdaptiveAspisStatement

/-! Bind helper existence to the original statement premises, then retain
only field-bearing semantic payloads and opening payloads as residuals. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] withCoins50
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- This is discharged by the existing helper-balance field, not added as a
new payment-side premise. It constructs some clear pair, not every pair. -/
theorem statement_helper_reachable (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) :
    HelperReachable (withCoins50 a.s pc) := by
  rw [h.instance_added]
  apply installed_helperReachable
  · exact a.hfacts.pv_notin
  · exact h.helper_balance_added

/-- All semantic rows before the first field-bearing absorb are covered. -/
theorem statement_simple_semantic (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) (entry : publicEntry (pubView a.s a.store) pc)
    (g : GamePublication) (row : Nat) (hi : row < 14) :
    frameAddress a.s.publicInput (.semantic (g.answer10 (3*row)) row
      (semanticPayload10 g row).1 (semanticPayload10 g row).2) ∈ AD57 a.s a.store := by
  by_cases lo : row < 2
  · have payload : semanticPayload10 g row = (0,[]) := by
      unfold semanticPayload10
      split_ifs <;> simp_all <;> omega
    rw [payload]
    exact initial_absorb_addresses_of_entry a.s a.store h.precheck_added h.guard_added pc entry
      _ row (by omega)
  · have payload : semanticPayload10 g row =
        (if row = 2 then (1,bytes g.pub.roots.2.1) else (0,[])) := by
      unfold semanticPayload10
      split_ifs <;> simp_all <;> omega
    rw [payload]
    exact simple_semantic_addresses_of_entry a.s a.store h.precheck_added h.guard_added pc entry
      (statement_helper_reachable a epsChk h pc) _ g.pub.roots.2.1 row (by omega) hi

/-- Exact transcript residual under the final theorem's original statement
hypotheses. No validity at helper poles is silently required. -/
theorem statement_transcript_of_payloads (a : AspisData pivot F E) (epsChk : ℚ)
    (h : StatementHypotheses a epsChk) (pc : PC50) (entry : publicEntry (pubView a.s a.store) pc)
    (g : GamePublication)
    (sem : ∀ r, 14 ≤ r → r < 27 →
      frameAddress a.s.publicInput (.semantic (g.answer10 (3*r)) r
        (semanticPayload10 g r).1 (semanticPayload10 g r).2) ∈ AD57 a.s a.store)
    (start : (OpeningFrame5.start 2 (g.answer10 81)).address ∈ AD57 a.s a.store)
    (opening : ∀ r, 27 ≤ r → r < 31 →
      (OpeningFrame5.absorb (openingRow10 g r).before r (g.payload10 r)).address ∈ AD57 a.s a.store)
    (scanner : (OpeningFrame5.absorb (scanner10 g).before 31 (scanner10 g).payload).address ∈ AD57 a.s a.store)
    (rho : (OpeningFrame5.absorb (rhoRow10 g).before 32 []).address ∈ AD57 a.s a.store) :
    ∀ z ∈ transcriptReads10 a.s.publicInput g, z.1 ∈ AD57 a.s a.store := by
  apply transcript_cover_of_absorbs a.s a.store h.precheck_added h.guard_added pc entry g
    _ start opening scanner rho
  intro row _ hi
  by_cases lo : row < 14
  · exact statement_simple_semantic a epsChk h pc entry g row lo
  · exact sem row (by omega) hi

end ManySpend.Cover
end
#print axioms ManySpend.Cover.statement_helper_reachable
#print axioms ManySpend.Cover.statement_simple_semantic
#print axioms ManySpend.Cover.statement_transcript_of_payloads
