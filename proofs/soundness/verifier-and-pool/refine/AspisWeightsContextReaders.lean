import AspisJoinInterface

/-! Reader obligations derivable from the exact acceptance-join guard.
No native/canonical/model field alignment is assumed or asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open RecordedBinaryExperimentBin (SourceInputs)

/-- The actual guard supplies the MatchingData reader equation, independently
of public admission, native sampler alignment, or a semantic endpoint. -/
theorem weights_context_read
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) :
    LiteralMatchingData.read (typedRows parsed q
      (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))) =
      some i.data := by
  exact (input_fields _ _ _ _ ctx.2.2.2.2).2

/-- A successful MatchingData read necessarily contains a successful common
opening-view read. This is a model reader fact, not source alignment. -/
theorem weights_read_opening_view
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData) (hread : LiteralMatchingData.read rs = some d) :
    ∃ v, LiteralOpeningView.read rs = some v := by
  cases hv : LiteralOpeningView.read rs with
  | none => simp [LiteralMatchingData.read, hv] at hread
  | some v => exact ⟨v,rfl⟩

/-- Both model-reader obligations at exactly the Context instance. -/
theorem weights_context_readers
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) :
    let rs := typedRows parsed q
      (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))
    LiteralMatchingData.read rs = some i.data ∧ ∃ v, LiteralOpeningView.read rs = some v := by
  have hr := weights_context_read D X pub proof H mpub parsed p g q i ctx
  exact ⟨hr,weights_read_opening_view _ _ hr⟩

#print axioms weights_context_read
#print axioms weights_read_opening_view
#print axioms weights_context_readers
end AspisRefine.Join
end
