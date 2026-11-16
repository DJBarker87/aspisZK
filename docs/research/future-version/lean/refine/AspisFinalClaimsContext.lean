import AspisFinalContextState
import AspisDigMsgsSuppliers

/-! Identify the computed claims message using precisely Context and the two
value identities already guarded by FinalSumcheckEndpoint. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

/-- The tag follows from the actual public abstraction, on its successful
whole domain, without an extra PublicPre assumption. -/
theorem absPublic_tag (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (h : Semantic.absPublic pub = .ok (some mpub)) : mpub.tag = 2 := by
  unfold Semantic.absPublic at h
  obtain ⟨r,_,h⟩ := (Parser.bind_eq_ok_iff _ _ _).mp h
  cases r with
  | Err e => simp at h
  | Ok bs => exact (Semantic.publicOfBytes_values _ mpub (Result.ok_injective h)).2

/-- The exact Context suffices for prefix alignment. Public parse validity
comes from its input reader; the parser fixes the stored header and row bounds. -/
theorem context_aligned33
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    Aligned parsed (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) := by
  have hf := (input_fields _ _ _ _ ctx.2.2.2.2).1
  have hp := ctx.2.1
  have header := (AspisOneTx.acceptsSummed_iff _).mp (AspisOneTx.parseSummed_header _ _ hp).1
  have wire := (AspisOneTx.parseSummed_header _ _ hp).2
  have valid : Messages.PublicFact_valid mpub := by
    refine ⟨i.decoded,?_⟩
    simpa only [AspisOneTx.take33,Messages.transcript_statement] using hf.1
  exact (Messages.aligned D X mpub (codecModelBytes proof) parsed H wire
    (by omega) (Messages.parsed_row_bounds _ _ hp) valid
    (by simp only [Messages.PublicFact_tag,absPublic_tag pub mpub ctx.1,
      header.2.2.1,Option.getD_some])).1

/-- Exact computed row-33 message at the endpoint's existing claim/rhs guards.
No second-fold endpoint, additional payload event or sampler alignment is used. -/
theorem context_claims_message
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (claim rhs : aspis_core.field.wide_exact.WideExact)
    (ec : absE claim = i.data.p1.eval i.data.alpha1)
    (er : absE rhs = rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
      (QueryResidualBridge.values i.data q)) :
    Messages.msgsOf D X mpub (codecModelBytes proof) parsed H 33 =
      AspisR33.claimsMessage (absE claim) (absE rhs) := by
  have hr := (AspisR33.read33Bytes_typed_agreement _ _ _ q i ctx.2.1
    (context_aligned33 D X pub proof H mpub parsed p g q i ctx) ctx.2.2.2.1 ctx.2.2.2.2).1
  have hr' : AspisR33.read33Bytes (codecModelBytes proof)
      (Messages.transcript D X mpub (codecModelBytes proof) parsed H 33) =
        some (absE claim,absE rhs) := by
    rw [← Messages.take33_transcript40 D X mpub (codecModelBytes proof) parsed H,
      AspisR33.read33Bytes_take33]
    simpa only [ec,er] using hr
  rw [Messages.row33_consistent]
  apply AspisR33.derived33_success
  exact hr'

#print axioms absPublic_tag
#print axioms context_aligned33
#print axioms context_claims_message
end AspisRefine.FinalRows
end
