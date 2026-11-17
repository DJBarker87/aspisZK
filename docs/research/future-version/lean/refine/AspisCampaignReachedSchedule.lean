import AspisCampaignReachedRounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_begin (H J : Oracle) (initial : State) (p : r1_wire.Prefix)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H p initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)⟩) :
    r1_wire.begin (dig J) p (reachedState H p initial 0) =
      r1_wire.begin (dig H) p (reachedState H p initial 0) := by
  rw [← begin_head_exact,← begin_head_exact]
  exact reached_beginHead H J initial p _ rfl hs

theorem reached_prefix_step (H : Oracle) (p : r1_wire.Prefix) (initial : State)
    (row : U8) (hn : row.val ≤ 26) :
    SemanticTranscript.prefixStep H p (reachedState H p initial row.val) row =
      reachedState H p initial (row.val+1) := by
  have he : SemanticTranscript.byteRow row.val = row := by
    apply UScalar.val_eq_imp
    exact SemanticTranscript.byteRow_val _ (by omega)
  have ht := reached_next H p initial row.val hn
  rw [he] at ht
  exact ht

theorem reached_fold (H : Oracle) (p : r1_wire.Prefix) (initial : State)
    (n : Nat) (hn : n ≤ 27) :
    (SemanticTranscript.rowList n).foldl (SemanticTranscript.prefixStep H p)
      (reachedState H p initial 0) = reachedState H p initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SemanticTranscript.rowList_succ,List.foldl_append]
    simp only [List.foldl]
    rw [ih (by omega)]
    exact reached_next H p initial n (by omega)

theorem reached_begin_next (H : Oracle) (initial : State) (p : r1_wire.Prefix)
    (out : SemanticTranscript.T) (ch : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p (reachedState H p initial 0) = .ok (.Ok ch,out)) :
    out = reachedState H p initial 15 := by
  have ht := SemanticTranscript.begin_success H p _ out ch h
  rw [show SemanticTranscript.beginRows = SemanticTranscript.rowList 15 from rfl] at ht
  exact ht.trans (reached_fold H p initial 15 (by omega))

theorem reached_rounds_next (H : Oracle) (initial : State) (p : r1_wire.Prefix)
    (out : SemanticTranscript.T) (running : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (h : r1_semantic.semantic_rounds (dig H) p (reachedState H p initial 15) =
      .ok (.Ok (running,alpha,out))) :
    out = reachedState H p initial 25 := by
  have ht := SemanticTranscript.semantic_rounds_success H p _ out running alpha h
  rw [SemanticTranscript.roundRows] at ht
  simp only [List.foldl] at ht
  have h15 := reached_prefix_step H p initial 15#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 15) 15#u8 = reachedState H p initial 16 at h15
  have h16 := reached_prefix_step H p initial 16#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 16) 16#u8 = reachedState H p initial 17 at h16
  have h17 := reached_prefix_step H p initial 17#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 17) 17#u8 = reachedState H p initial 18 at h17
  have h18 := reached_prefix_step H p initial 18#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 18) 18#u8 = reachedState H p initial 19 at h18
  have h19 := reached_prefix_step H p initial 19#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 19) 19#u8 = reachedState H p initial 20 at h19
  have h20 := reached_prefix_step H p initial 20#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 20) 20#u8 = reachedState H p initial 21 at h20
  have h21 := reached_prefix_step H p initial 21#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 21) 21#u8 = reachedState H p initial 22 at h21
  have h22 := reached_prefix_step H p initial 22#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 22) 22#u8 = reachedState H p initial 23 at h22
  have h23 := reached_prefix_step H p initial 23#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 23) 23#u8 = reachedState H p initial 24 at h23
  have h24 := reached_prefix_step H p initial 24#u8 (by scalar_tac)
  change SemanticTranscript.prefixStep H p (reachedState H p initial 24) 24#u8 = reachedState H p initial 25 at h24
  rw [h15,h16,h17,h18,h19,h20,h21,h22,h23,h24] at ht
  exact ht

#print axioms reached_begin
#print axioms reached_prefix_step
#print axioms reached_fold
#print axioms reached_begin_next
#print axioms reached_rounds_next
end AspisCampaign.SemanticCode
end
