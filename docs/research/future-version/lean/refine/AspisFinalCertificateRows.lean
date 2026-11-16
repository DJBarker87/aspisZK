import AspisFinalTranscriptRows
import AspisDigMsgsSuppliers
import AspisParserHeader

/-! Exact caller certificate slice and final-row codecs, including optional
noncanonical failure. No native/model sampler-state identification is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

/-- CertificateSlice is the supplier's exact whole-tail projection, including
short tails; no accepted-run or exact proof length is needed for this equation. -/
theorem certificate_slice_projection (proof certificate : Slice U8)
    (hc : Join.CertificateSlice proof certificate) :
    Messages.ParseFact_certificate (codecModelBytes proof) certificate := by
  obtain ⟨a,ha,hc⟩ := hc
  have ho : verifier.candidate.one_tx.format.OFF_CERTIFICATE = .ok 55431#usize := by
    rw [verifier.candidate.one_tx.format.OFF_CERTIFICATE,Parser.packed_slot_offset]
  have he : a = 55431#usize := Result.ok_injective (ha.symm.trans ho)
  subst a
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hc
  split at hc
  · have he := Result.ok_injective hc
    subst certificate
    simp [Messages.ParseFact_certificate,codecModelBytes,Slice.drop,
      AspisOneTx.certificateStart_eq,List.map_drop]
  · simp at hc

/-- Rows 34..39 retain the native pair-read result at the exact guarded
certificate slice. Malformed field encodings give the same Parse alternative.
The fixed proof length is discharged from parseSummed rather than assumed. -/
theorem context_certificate_decode
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (certificate : Slice U8) (hc : Join.CertificateSlice proof certificate)
    (j : Nat) (hj : j < 6) :
    ∃ (m : SelectedTranscriptParams.Message) (c : LiteralTranscript.Challenge)
      (result : Option (aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact)),
      (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))[34+j]? =
        some (.payload m,c) ∧
      codecReadPair (Messages.nativeSlice certificate (64*j) 64) = .ok (match result with
        | none => .Err verifier.Error.Parse | some pair => .Ok pair) ∧
      result.map (fun pair => (absE pair.1,absE pair.2)) = AspisOneTx.decodePairS (.payload m) ∧
      (∀ pair, result = some pair → CanonE pair.1 ∧ CanonE pair.2) := by
  have hp := certificate_slice_projection proof certificate hc
  have hl := AspisOneTx.parsedSummed_length _ _ ctx.2.1
  rw [(AspisOneTx.parseSummed_header _ _ ctx.2.1).2] at hl
  obtain ⟨result,hr,hd,hcanon⟩ := Messages.certificate_decode D X mpub (codecModelBytes proof)
    parsed H certificate hp hl j hj
  obtain ⟨m,hm,_⟩ := Messages.certificate_supplier D X mpub (codecModelBytes proof) parsed H
    certificate hp j
  obtain ⟨c,he⟩ := Messages.erased_entry D X mpub (codecModelBytes proof) parsed H 40 (34+j) (by omega)
  rw [hm] at he
  refine ⟨m,c,result,typedRows_final_entry parsed q _ (34+j) (by omega) m c he,hr,?_,hcanon⟩
  unfold AspisOneTx.decodePairS at hd ⊢
  rw [hm] at hd
  exact hd

#print axioms certificate_slice_projection
#print axioms context_certificate_decode
end AspisRefine.FinalRows
end
