import E2EHarvestRichRounds
import E2EHarvestRichStrictFrames
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep


open AspisE2E.PortH.G1.ReplyBit AspisRefine.SemanticTranscript
open AspisE2E.PortH.G1.Labelled


open AspisRefine.Semantic



open AspisRefine.SemanticTranscript

def sumcheckPassed (H : Oracle) (p : r1_wire.Prefix) (t : T) : Prop :=
  ∃ value alpha out, r1_semantic.semantic_rounds (dig H) p t =
    .ok (.Ok (value,alpha,out)) ∧ out.next_row.val = 25 ∧
    CanonQM31 value ∧ (∀ j, CanonQM31 (arrayAt alpha j))

theorem rounds_required (H : Oracle) (pub : Join.Public) (p : r1_wire.Prefix)
    (valid : StrictFrames p) (t : T) (start : t.next_row = 15#u8)
    (chs : aspis_core.state_only_prefix.r0.Challenges)
    (continued : ¬ ∃ err, r1_semantic.verify_finish_unobserved (dig H) pub p t chs = .ok (.Err err)) :
    sumcheckPassed H p t := by
  have order : t.next_row.val = 15 := by rw [start]; rfl
  rcases rounds_return H p valid t order with ⟨err,rejected⟩ | ⟨value,alpha,out,run,at25⟩
  · apply False.elim
    apply continued
    unfold r1_semantic.verify_finish_unobserved
    simp only [rejected,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact ⟨_,rfl⟩
  have poly : ∀ j : Fin 10, ∃ xs, SemanticRecordCodec.decode ⟨15+j.val,by omega⟩
      (codecModelBytes (recordAt p (byteRow (15+j.val)))) =
      some ⟨.polynomial xs,by simp only [SemanticRecordCodec.validRow]; omega⟩ := by
    intro j
    have row := byteRow_val (15+j.val) (by omega)
    have h := valid (byteRow (15+j.val)) (by omega)
    rw [row] at h
    simp only [StrictRecord,dite_eq_left (by omega : 15+j.val < 25)] at h
    obtain ⟨⟨pay,ok⟩,dec⟩ := h
    cases pay with
    | polynomial xs => exact ⟨xs,dec⟩
    | _ => simp only [SemanticRecordCodec.validRow] at ok; omega
  choose xs read using poly
  obtain ⟨_,_,_,_,_,_,_,cv,ca,_⟩ := semantic_rounds_strict_equations H p t out value alpha xs read run
  exact ⟨value,alpha,out,run,at25,cv,ca⟩

#print axioms rounds_required
end AspisRefine.Messages
