import AspisFinalMatchingRead
import AspisSecondFoldConsistency

set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

/-- The matching reader takes V from its row-30 literal word, independently
of certificate or arithmetic acceptance. -/
theorem matching_read_v
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData) (h : LiteralMatchingData.read rs = some d) :
    LiteralTranscript.vAt rs = some d.V := by
  unfold LiteralMatchingData.read at h
  obtain ⟨common,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨staged,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨word,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gamma,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨kappa,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨alpha0,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨alpha1,_,h⟩ := Option.bind_eq_some_iff.mp h
  have he := Option.some.inj h
  subst d
  exact hw

/-- Exact Context fixes the model V to its existing first-occurrence packed
word. This does not assert consistency of distinct source occurrences. -/
theorem context_second_word
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    i.data.V = (words parsed q).final := by
  have hr := matching_read_v _ _ (input_fields _ _ _ _ ctx.2.2.2.2).2
  obtain ⟨c,hc⟩ := Messages.erased_entry D X mpub (codecModelBytes proof) parsed H 33 30 (by omega)
  have hm := Messages.early_bytes D X mpub (codecModelBytes proof) parsed H
    (Messages.parsed_row_bounds _ _ ctx.2.1) 30 (by omega) (by omega)
  rw [hm] at hc
  rw [Messages.take33_transcript40] at hr
  simp only [LiteralTranscript.vAt,typedRows,List.getElem?_mapIdx,hc,Option.map_some,
    restore,show ¬(30:Nat)=2 by decide,show (30:Nat)=30 by rfl,ite_false,ite_true,
    Option.bind_some,Option.some.injEq] at hr
  exact hr.symm

#print axioms matching_read_v
#print axioms context_second_word
end AspisRefine.FinalRows
end
