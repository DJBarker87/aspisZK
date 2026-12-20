import E2EHarvestRichFinalOutcome
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open AspisRefine.Join AspisRefine.Relation
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD AspisBlitzRustConvW2 AspisBlitzRustConvW4 AspisBlitzRustConvW6
open verifier.candidate.one_tx
attribute [local irreducible] AspisR1.RoundPairing.quarter
theorem context_outcome (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H K : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (v : verifier.View) (hv_rel : relation_view proof = .ok (.Ok v))
    (certificate : Slice U8)
    (claim rhs : aspis_core.field.wide_exact.WideExact) (cc : CanonE claim) (crhs : CanonE rhs)
    (geometry : verifier.QueryGeometry)
    (hgeom : verifier.QueryGeometry.for_range p.queries 0#usize compact.QUERIES = .ok (.Ok geometry)) :
    finalStatus (scheduleStatus (finalRoundSchedule H certificate 6 0 i.state32))
      (final_sumcheck_checks (dig K) p v.final_message claim rhs geometry certificate () .NONE) := by
  have hplen := (Merkle.context_wire_length D X pub proof H mpub parsed p g q i ctx).2
  have hqId := Messages.DigFact_queryIdentity D X pub proof H mpub parsed p g q i ctx
  have hqVal := decoded_query_values p.queries q hqId
  have hqLt : ∀ j : Fin 22, (p.queries.val.getD j.val 0#u32).val < 262144 := by
    intro j; rw [hqVal j]; exact (q j).isLt
  have cr := context_rho_canonical D X pub proof H mpub parsed p g q i ctx
  have can := weights_context_native_inputs D X pub proof H mpub parsed p g q i ctx
  obtain ⟨_, view, hview⟩ := weights_context_readers D X pub proof H mpub parsed p g q i ctx
  obtain ⟨csem, cz, _⟩ := Messages.DigFact_preparedAlignment
    D X pub proof H mpub parsed p g q i ctx view hview
  have estate := (Messages.context_saved_state_rho D X pub proof H mpub parsed p g q i ctx).1
  have hfm_canon : finalMessageCanonical v.final_message := by
    have ev := FinalRows.relation_view_final proof v hplen hv_rel
    have hd := FinalRows.context_matching_read_final D X pub proof H mpub parsed p g q i ctx
    obtain ⟨c, hc⟩ := Messages.erased_entry D X mpub (codecModelBytes proof) parsed H 33 31 (by omega)
    rw [Messages.early_bytes D X mpub (codecModelBytes proof) parsed H
      (Messages.parsed_row_bounds _ _ ctx.2.1) 31 (by omega) (by omega)] at hc
    rw [Messages.take33_transcript40] at hd
    have he : (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 33))[31]? =
        some (.payload ⟨rowBytes (Messages.storedView (codecModelBytes proof) parsed) 31,
          Messages.parsed_row_bounds _ _ ctx.2.1 31 (by omega) (by omega)⟩, c) := by
      simp only [typedRows, List.getElem?_mapIdx, hc, Option.map_some, restore]; rfl
    simp only [LiteralOpeningStages.readAt, he, Option.bind_some, LiteralTranscript.valid,
      ne_eq, show ¬(31 : Nat) = 0 by decide, show ¬(31 : Nat) = 2 by decide,
      show ¬(31 : Nat) = 30 by decide, show (31 : Nat) < 33 by decide,
      not_false_eq_true, true_and, ite_true, LiteralTranscript.erase] at hd
    have em : codecModelBytes v.final_message = slice (codecModelBytes proof) 8007 2048 := by
      rw [ev]; exact Parser.modelBytes_byteSlice proof 8007 2048
    have hd' : OpeningRecordCodec.decode .final (framed (codecModelBytes v.final_message)) = some i.data.f := by
      simpa only [rowBytes, Messages.storedView, show ¬(31 : Nat) < 27 by decide,
        show ¬(31 : Nat) = 27 by decide, show ¬(31 : Nat) = 28 by decide,
        show ¬(31 : Nat) = 29 by decide, show ¬(31 : Nat) = 30 by decide,
        ite_false, ite_true, OraclePortCompactDraft.framed, Messages.le32_public, LengthFrameCodec.frame, em] using hd
    have henc : SelectedFieldSequenceCodec.encodeWide i.data.f = codecModelBytes v.final_message :=
      opening_payload_bytes .final _ i.data.f hd'
    have hdw : SelectedFieldSequenceCodec.decodeWide 64 (codecModelBytes v.final_message) = some i.data.f := by
      rw [← henc]; exact SelectedFieldSequenceCodec.decodeWide_encode i.data.f
    have hcells := ((SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ _).mp hdw).2
    intro j
    have hj : FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell v.final_message j.val)) =
        some (i.data.f j) := by
      simpa only [codecModelBytes, finalMessageCell, Slice.from_val, List.slice, Nat.add_sub_cancel_left,
        List.map_take, List.map_drop] using hcells j
    rw [hj]; exact Option.some_ne_none _

  rw [compact.QUERIES] at hgeom
  rw [status_fixed H K certificate 6 0 i.state32 i.state32]
  exact final_outcome K i.state32 p estate v.final_message certificate claim rhs cc crhs geometry
    hgeom hqLt cr hfm_canon can.1 csem cz can.2.2 can.2.1

#print axioms context_outcome

end AspisE2E.PortH.G1.Labelled
