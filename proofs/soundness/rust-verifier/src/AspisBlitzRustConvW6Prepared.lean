import AspisBlitzRustConvW6ModelUnpack
import AspisBlitzRustConvScalarRelation
import AspisBlitzRustConvW4Queries

/-! Second half of Target 2 + Stage 1C assembly: construct
`verifier.Prepared.new (dig H) sem source.1 () scratch = .ok (.Ok p, g)`
from `verify_unobserved` success, the buffered parse path, and model `queries`/`input`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW6
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Relation AspisRefine.Messages
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConv AspisBlitzRustConvW4

theorem prepared_new_converse
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Join.Public) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (parsed : Parsed) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (hq : queries (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q)
    (hi : OraclePortStoredDecisionDraftC4.input parsed q
      (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    ∃ p g, verifier.Prepared.new (dig H) sem source.1 () scratch = .ok (.Ok p, g) := by
  let b := codecModelBytes proof
  let st := causalState H mpub b parsed
  have hb := parsed_row_bounds b parsed hp
  have hstart := packed_semantic_opening_state ContractNe D X H pub mpub proof source sem hpub hsource hsem
  rw [ha, transcript_causal_state D X mpub b parsed H hb 27 (by omega)] at hstart
  have hsupply := packed_viewSupplier_bytes ContractNe D X mpub proof source H hsource
  rw [ha] at hsupply
  have hstep (k : Nat) (lo : 27 ≤ k) (hi' : k < 31) :
      st (k + 1) = (step H (H (RawTranscriptFrameBytes.absorb (st k) k (viewSupplier source.1 k)))).2 := by
    dsimp only [st]
    conv_lhs => rw [causalState]
    simp only [causalStep, ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 26)]
    rw [hsupply k lo (by omega)]
  obtain ⟨hy, raw, hiBytes, hraw, hr0, hroot, hr1, hf⟩ := packed_view_suppliers ContractNe proof source hsource
  have hpath := (Parser.packed_buffered_path_iff ContractNe proof source).mp hsource
  obtain ⟨_, _, encoded, compactY1, semanticOut, y1Out, semantic, y1,
    _, _, _, _, _, _, hview, hparse⟩ := hpath
  have hv := wide_view_variant proof semantic y1 source.1 hview
  -- Step 27: gamma
  obtain ⟨gamma, hgamma, _⟩ := scalar_model_converse H (st 27) 27#u8 (by decide) source.1.y1 true
  have cgamma : CanonE gamma := scalar_canonical _ _ _ _ _ _ _ hgamma
  have f27 : FinalRows.framed source.1.y1 = viewSupplier source.1 27 := by
    simp only [native_frame, viewSupplier, ite_true]
  have st28 : (step H (H (RawTranscriptFrameBytes.absorb (st 27) (27#u8).val
      (RawTranscriptFrameBytes.lengthBytes source.1.y1.val.length ++ source.1.y1.val.map byteOf)))).2 = st 28 := by
    rw [hstep 27 (by omega) (by omega), ← f27]; rfl
  rw [st28] at hgamma
  -- Step 28: kappa
  obtain ⟨kappa, hkappa, _⟩ := scalar_model_converse H (st 28) 28#u8 (by decide)
    (Array.to_slice (codecEncoderBytes source.1.inactive)) false
  have ckappa : CanonE kappa := scalar_canonical _ _ _ _ _ _ _ hkappa
  have f28 : FinalRows.framed (Array.to_slice (codecEncoderBytes source.1.inactive)) = viewSupplier source.1 28 := by
    simp only [native_frame, viewSupplier, show (28 : Nat) ≠ 27 by omega, ite_false, ite_true]
  have st29 : (step H (H (RawTranscriptFrameBytes.absorb (st 28) (28#u8).val
      (RawTranscriptFrameBytes.lengthBytes (Array.to_slice (codecEncoderBytes source.1.inactive)).val.length ++
        (Array.to_slice (codecEncoderBytes source.1.inactive)).val.map byteOf)))).2 = st 29 := by
    rw [hstep 28 (by omega) (by omega), ← f28]; rfl
  rw [st29] at hkappa
  -- Step 29: alpha0
  obtain ⟨alpha0, halpha0, _⟩ := scalar_model_converse H (st 29) 29#u8 (by decide) source.1.round0 false
  have calpha0 : CanonE alpha0 := scalar_canonical _ _ _ _ _ _ _ halpha0
  have f29 : FinalRows.framed source.1.round0 = viewSupplier source.1 29 := by
    simp only [native_frame, viewSupplier, show (29 : Nat) ≠ 27 by omega,
      show (29 : Nat) ≠ 28 by omega, ite_false, ite_true]
  have st30 : (step H (H (RawTranscriptFrameBytes.absorb (st 29) (29#u8).val
      (RawTranscriptFrameBytes.lengthBytes source.1.round0.val.length ++ source.1.round0.val.map byteOf)))).2 = st 30 := by
    rw [hstep 29 (by omega) (by omega), ← f29]; rfl
  rw [st30] at halpha0
  -- Step 30: alpha1
  have hrlen : source.1.round1.val.length ≤ 224 := by
    calc
      _ = (codecModelBytes source.1.round1).length := (List.length_map _).symm
      _ = (slice b 7783 224).length := congrArg List.length hr1
      _ ≤ 224 := List.length_take_le _ _
  cases eroot : source.1.folded_root with
  | none => simp [ParseFact_foldedRoot, eroot] at hroot
  | some root =>
    obtain ⟨payload, ep, epbytes⟩ := second_alpha_payload H ⟨bytesOf (st 30), ()⟩ source.1 root hv eroot hrlen
    obtain ⟨alpha1, halpha1, _⟩ := scalar_model_converse H (st 30) 30#u8 (by decide) payload false
    have calpha1 : CanonE alpha1 := scalar_canonical _ _ _ _ _ _ _ halpha1
    have f30 : FinalRows.framed payload = viewSupplier source.1 30 := by
      rw [native_frame]
      simp only [viewSupplier, show (30 : Nat) ≠ 27 by omega,
        show (30 : Nat) ≠ 28 by omega, show (30 : Nat) ≠ 29 by omega,
        ite_false, ite_true, eroot, Option.map_some, Option.getD_some]
      unfold codecModelBytes
      rw [epbytes, List.map_append]
      simp only [Array.to_slice, Slice.from_val]
    have st31 : (step H (H (RawTranscriptFrameBytes.absorb (st 30) (30#u8).val
        (RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)))).2 = st 31 := by
      rw [hstep 30 (by omega) (by omega), ← f30]; rfl
    rw [st31] at halpha1
    have halpha1' : verifier.second_alpha (dig H) ⟨bytesOf (st 30), ()⟩ source.1 =
        .ok (alpha1, ⟨bytesOf (st 31), ()⟩) := by
      rw [ep]; exact halpha1
    -- Step 31: queries
    have hq_ok : ∃ indices, (queryTail H mpub b parsed).1 = .ok indices := by
      have hq' := hq
      rw [take33_transcript40] at hq'
      have he31 := query_entry D X mpub b parsed H hb 33 (by omega)
      unfold OraclePortSelectedDraft.queries at hq'
      rw [he31] at hq'
      cases hqt : (queryTail H mpub b parsed).1 with
      | error e => simp [hqt] at hq'
      | ok indices => exact ⟨indices, rfl⟩
    obtain ⟨indices, hindices⟩ := hq_ok
    have f31 : RawTranscriptFrameBytes.lengthBytes source.1.final_message.val.length ++
        source.1.final_message.val.map byteOf = rowBytes (storedView b parsed) 31 := by
      have s31 := hsupply 31 (by omega) (by omega)
      simp only [viewSupplier, show (31 : Nat) ≠ 27 by omega, show (31 : Nat) ≠ 28 by omega,
        show (31 : Nat) ≠ 29 by omega, show (31 : Nat) ≠ 30 by omega, ite_false, ite_true] at s31
      exact (native_frame source.1.final_message).trans s31
    have hq_model : (AspisV8R19.Q22SamplerProgram.challengeRun H
        (H (RawTranscriptFrameBytes.absorb (st 31) (31#u8).val
          (RawTranscriptFrameBytes.lengthBytes source.1.final_message.val.length ++
            source.1.final_message.val.map byteOf)))).2.1 = .ok indices := by
      rw [f31]; exact hindices
    obtain ⟨qs, st32, hqs, _, _⟩ := queries_converse ContractMap H (st 31) 31#u8 (by decide)
      source.1.final_message indices hq_model
    -- Step 32: rho
    obtain ⟨rho, hrho, _⟩ := scalar_k_model_converse H st32 32#u8 (by decide)
      (Array.to_slice (Aeneas.Std.Array.empty U8))
    have crho : CanonQM31 rho := scalar_k_canonical _ _ _ _ _ _ hrho
    -- Assemble preparedSamples
    let s : PreparedSamples := ⟨gamma, kappa, alpha0, alpha1, rho, qs,
      bytesOf (step H (H (RawTranscriptFrameBytes.absorb st32 32
        (RawTranscriptFrameBytes.lengthBytes (Array.to_slice (Aeneas.Std.Array.empty U8)).val.length ++
          (Array.to_slice (Aeneas.Std.Array.empty U8)).val.map byteOf)))).2⟩
    have hps : preparedSamples (dig H) sem source.1 () = .ok (.Ok s) := by
      unfold preparedSamples
      simp only [r1_wire.SemanticTranscript.impl.state, bind_ok]
      rw [hstart]
      simp only [bind_ok]
      dsimp only [st] at hgamma hkappa halpha0 halpha1' hqs hrho
      rw [hgamma]
      simp only [bind_ok, uncurry, wide_encoder_returns, hkappa, halpha0, halpha1',
        hv, folds_s2, ite_true, preparedSampleEnd, hqs,
        show U8.wrapping_add 31#u8 1#u8 = 32#u8 from by decide, hrho]
      rfl
    -- Assemble CanonSem sem, y1 decode, and CanonE source.1.inactive for preparedFinish
    have hread : LiteralMatchingData.read
        (typedRows parsed q (AspisOneTx.take33 (Messages.transcript D X mpub b parsed H 40))) =
        some i.data := (input_fields parsed q _ i hi).2
    obtain ⟨ov, rp, _, h25, h26, h27, _, _, _, _, _, _, _, _⟩ := matching_relation_payloads _ i.data hread
    rw [typedRows_take33] at h25 h26 h27
    rw [readRows_decode D X mpub b parsed H q hp 25 (by omega) (by omega)] at h25
    rw [readRows_decode D X mpub b parsed H q hp 26 (by omega) (by omega)] at h26
    rw [readRows_decode D X mpub b parsed H q hp 27 (by omega) (by omega)] at h27
    obtain ⟨sp, hsp, sv⟩ := semantic_claims_values H pub source.1.semantic sem hsem
    rw [hparse] at hsp
    have esp : source.2 = sp := core.result.Result.Ok.inj (Result.ok_injective hsp)
    rw [← esp] at sv
    have recbytes (row : U8) (hr : row.val < 27) :
        codecModelBytes (SemanticTranscript.recordAt source.2 row) = rowBytes parsed row.val := by
      rw [← ha]
      simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes, if_pos hr]
      rfl
    obtain ⟨cs, _, _, _⟩ := sv rp.row25 rp.row26
      (by rw [recbytes 25#u8 (by decide)]; exact h25)
      (by rw [recbytes 26#u8 (by decide)]; exact h26)
    have s27 := hsupply 27 (by omega) (by omega)
    rw [parsed_storedView b parsed hp] at s27
    simp only [viewSupplier, ite_true] at s27
    rw [← s27] at h27
    have enc27 := opening_payload_bytes .gamma _ rp.row27 h27
    change SelectedFieldSequenceCodec.encodeLow rp.row27 = codecModelBytes source.1.y1 at enc27
    have lowY : SelectedFieldSequenceCodec.decodeLow 29 (codecModelBytes source.1.y1) = some rp.row27 := by
      rw [← enc27]
      exact SelectedFieldSequenceCodec.decodeLow_encode rp.row27
    have wideY := low_sequence_wide _ 29 rp.row27 lowY
    obtain ⟨hlY, hcY⟩ := (SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ _).mp wideY
    have lenY : 928 ≤ source.1.y1.val.length := by
      simpa only [codecModelBytes, List.length_map] using hlY.ge
    have cellsY (l : Fin 29) : FoldedLeafCodec.decodeWide
        (codecModelBytes (fieldChunk source.1.y1 l.val)) = some (rp.row27 l).val := by
      simpa only [codecModelBytes, fieldChunk, Slice.from_val, List.map_take, List.map_drop] using hcY l
    have ci : CanonE source.1.inactive := (inactive_reserializes raw source.1.inactive hraw).1
    obtain ⟨p, g, hpf, _⟩ := prepared_finish_refines (dig H) sem cs source.1
      (fun l => (rp.row27 l).val) lenY cellsY ci s cgamma ckappa calpha0 calpha1 crho
    refine ⟨p, g, ?_⟩
    rw [prepared_new_split, hps, bind_ok]
    exact hpf

#check @prepared_new_converse
#print axioms prepared_new_converse
end AspisBlitzRustConvW6
end
