import AspisSecondContextWord
import R1LiteralMatchingSemanticData

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
attribute [local irreducible] LiteralTypedWords.word

/-- A strict opening view retains precisely the initial and C2 literal words. -/
theorem first_view_word
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (h : LiteralOpeningView.read rs = some v) :
    ∃ c1 c2, LiteralTranscript.c1At rs = some c1 ∧ LiteralTranscript.c2At rs = some c2 ∧
      v.word = LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK c1 c2 := by
  unfold LiteralOpeningView.read at h
  split at h
  · obtain ⟨c1,hc1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,hc2,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨z0,hz0,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z1,hz1,h⟩ := Option.bind_eq_some_iff.mp h
      have he := Option.some.inj h
      subst v
      exact ⟨c1,c2,hc1,hc2,rfl⟩
  · cases h

/-- Context identifies W with the existing byte-backed first-occurrence C1/C2
word. This identity uses the readers, before any authentication argument. -/
theorem first_context_word
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) :
    i.data.W = TypedRecoveredWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (fun a => packed parsed q 0 a.val) (fun a => packed parsed q 1 a.val) := by
  have hr := (input_fields _ _ _ _ ctx.2.2.2.2).2
  obtain ⟨v,hv,hw,_,_⟩ := LiteralMatchingSemanticData.read_matches_view _ _ hr
  obtain ⟨c1,c2,hc1,hc2,he⟩ := first_view_word _ v hv
  rw [Messages.take33_transcript40] at hc1 hc2
  obtain ⟨z0,h0⟩ := Messages.erased_entry D X mpub (codecModelBytes proof) parsed H 33 0 (by omega)
  obtain ⟨z2,h2⟩ := Messages.erased_entry D X mpub (codecModelBytes proof) parsed H 33 2 (by omega)
  simp only [LiteralTranscript.c1At,typedRows,List.getElem?_mapIdx,h0,Option.map_some,
    Messages.msgsOf,Messages.baseMsgs,LiteralTranscript.erase,restore,ite_true,
    show ¬(0:Nat)=33 by decide,ite_false,Option.bind_some,Option.some.injEq] at hc1
  simp only [LiteralTranscript.c2At,typedRows,List.getElem?_mapIdx,h2,Option.map_some,
    Messages.msgsOf,Messages.baseMsgs,LiteralTranscript.erase,restore,
    show ¬(2:Nat)=33 by decide,show ¬(2:Nat)=0 by decide,show (2:Nat)<33 by decide,
    ite_false,ite_true,Option.bind_some,Option.some.injEq] at hc2
  rw [hw,he,← hc1,← hc2]
  exact LiteralTypedWords.word_recovered_eq _ _ _ _

#print axioms first_view_word
#print axioms first_context_word
end AspisRefine.Join
end
