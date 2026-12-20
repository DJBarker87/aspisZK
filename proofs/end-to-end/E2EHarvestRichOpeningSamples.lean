import E2EHarvestRichTailEquality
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

open OraclePortCompactDraft AspisRefine.Relation AspisBlitzRustConvW4 AspisBlitzRustConvW6
attribute [local irreducible] causalState

theorem samples_from_tail (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Join.Public) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem)) :
    let block := causalBlock H mpub (codecModelBytes proof) (abstractPackedParsed proof source)
    ∃ g k a z, CanonE g ∧ CanonE k ∧ CanonE a ∧ CanonE z ∧
      absE g = R0C.ModuloField.gamma (block 27) ∧ absE k = R0C.ModuloField.ordinary (block 28) ∧
      absE a = R0C.ModuloField.ordinary (block 29) ∧ absE z = R0C.ModuloField.ordinary (block 30) ∧
      preparedSamples (dig H) sem source.1 () = parsedTail H mpub proof source g k a z := by
  intro block
  let parsed := abstractPackedParsed proof source
  have ha : abstractPackedParsed proof source = parsed := rfl
  have hp := packed_parsed proof source hsource
  let b := codecModelBytes proof
  let st := causalState H mpub b parsed
  have hb := parsed_row_bounds b parsed hp
  have hstart := packed_semantic_opening_state D X H pub mpub proof source sem hpub hsource hsem
  rw [ha, transcript_causal_state D X mpub b parsed H hb 27 (by omega)] at hstart
  have hsupply := packed_viewSupplier_bytes D X mpub proof source H hsource
  rw [ha] at hsupply
  have hstep (k : Nat) (lo : 27 ≤ k) (hi' : k < 31) :
      st (k + 1) = (step H (H (RawTranscriptFrameBytes.absorb (st k) k (viewSupplier source.1 k)))).2 := by
    dsimp only [st]
    conv_lhs => rw [causalState]
    simp only [causalStep, ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 26)]
    rw [hsupply k lo (by omega)]
  obtain ⟨hy, raw, hiBytes, hraw, hr0, hroot, hr1, hf⟩ := packed_view_suppliers proof source hsource
  have hpath := (Parser.packed_buffered_path_iff proof source).mp hsource
  obtain ⟨_, _, encoded, compactY1, semanticOut, y1Out, semantic, y1,
    _, _, _, _, _, _, hview, hparse⟩ := hpath
  have hv := wide_view_variant proof semantic y1 source.1 hview
  -- Step 27: gamma
  obtain ⟨gamma, hgamma, egamma⟩ := scalar_model_converse H (st 27) 27#u8 (by decide) source.1.y1 true
  have cgamma : CanonE gamma := scalar_canonical _ _ _ _ _ _ _ hgamma
  have f27 : FinalRows.framed source.1.y1 = viewSupplier source.1 27 := by
    simp only [native_frame, viewSupplier, ite_true]
  have st28 : (step H (H (RawTranscriptFrameBytes.absorb (st 27) (27#u8).val
      (RawTranscriptFrameBytes.lengthBytes source.1.y1.val.length ++ source.1.y1.val.map byteOf)))).2 = st 28 := by
    rw [hstep 27 (by omega) (by omega), ← f27]; rfl
  rw [st28] at hgamma
  -- Step 28: kappa
  obtain ⟨kappa, hkappa, ekappa⟩ := scalar_model_converse H (st 28) 28#u8 (by decide)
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
  obtain ⟨alpha0, halpha0, ealpha0⟩ := scalar_model_converse H (st 29) 29#u8 (by decide) source.1.round0 false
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
    obtain ⟨alpha1, halpha1, ealpha1⟩ := scalar_model_converse H (st 30) 30#u8 (by decide) payload false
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

    refine ⟨gamma,kappa,alpha0,alpha1,cgamma,ckappa,calpha0,calpha1,?_,?_,?_,?_,?_⟩
    · unfold block causalBlock
      rw [ha,← hsupply 27 (by omega) (by omega),← f27]
      exact egamma
    · unfold block causalBlock
      rw [ha,← hsupply 28 (by omega) (by omega),← f28]
      exact ekappa
    · unfold block causalBlock
      rw [ha,← hsupply 29 (by omega) (by omega),← f29]
      exact ealpha0
    · unfold block causalBlock
      rw [ha,← hsupply 30 (by omega) (by omega),← f30]
      exact ealpha1
    · unfold preparedSamples
      simp only [r1_wire.SemanticTranscript.impl.state, bind_ok]
      rw [hstart]
      simp only [bind_ok]
      dsimp only [st] at hgamma hkappa halpha0 halpha1'
      rw [hgamma]
      simp only [bind_ok, uncurry, wide_encoder_returns, hkappa, halpha0, halpha1',
        hv, folds_s2, ite_true]
      rfl

#print axioms samples_from_tail

end AspisE2E.PortH.G1.Labelled
