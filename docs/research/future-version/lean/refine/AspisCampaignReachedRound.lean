import AspisCampaignReachedBeginHead

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_round (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (ht : t = reachedState H p initial (15+round.val))
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_semantic.semantic_round (dig J) p t alpha running round =
      r1_semantic.semantic_round (dig H) p t alpha running round := by
  subst t
  have er : U8.wrapping_add 15#u8 (UScalar.cast .U8 round) =
      SemanticTranscript.byteRow (15+round.val) := by
    apply UScalar.val_eq_imp
    rw [SemanticTranscript.semantic_round_row round hr,
      SemanticTranscript.byteRow_val _ (by omega)]
  unfold r1_semantic.semantic_round
  simp only [lift,bind_tc_eq,bind_ok,er]
  apply reached_bind
  intro r hrec
  cases r with
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success p _ vr hrec
    subst vr
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    apply reached_bind
    intro r hd
    cases r with
    | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok vals =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro boundary hb
      apply reached_bind
      intro b he
      split
      · rfl
      · rw [hs (15+round.val) (by omega)]

/-- Only the successful intermediate round advances the native recurrence. -/
theorem reached_round_next (H : Oracle) (initial : State) (p : r1_wire.Prefix)
    (t : SemanticTranscript.T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (ht : t = reachedState H p initial (15+round.val)) (out : SemanticTranscript.T)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    out = reachedState H p initial (15+round.val+1) := by
  have he := SemanticTranscript.semantic_round_success H p t out alpha alpha' running running' round h
  have er : U8.wrapping_add 15#u8 (UScalar.cast .U8 round) =
      SemanticTranscript.byteRow (15+round.val) := by
    apply UScalar.val_eq_imp
    rw [SemanticTranscript.semantic_round_row round hr,
      SemanticTranscript.byteRow_val _ (by omega)]
  rw [ht,er] at he
  exact he.trans (reached_next H p initial _ (by omega))

#print axioms reached_round
#print axioms reached_round_next
end AspisCampaign.SemanticCode
end
