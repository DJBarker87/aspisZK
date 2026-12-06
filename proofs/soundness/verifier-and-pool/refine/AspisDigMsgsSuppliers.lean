import AspisDigMsgsAlignment
import AspisCodecComplete

/-! Round-7 supplier byte equations, given individual parser projections.
The equations are about bytes supplied at a reached row; they assert no
continuation past an early return. The row-33 serialization theorem is kept
separate from the unproved native/model arithmetic equality. Packed two-fold
verify_hooked only. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft
open aspis_r1_cost_probe

theorem le32_eq (n : Nat) : le32 n = RawTranscriptFrameBytes.lengthBytes n := by
  simp [le32, RawTranscriptFrameBytes.lengthBytes, List.range_succ, List.ofFn_succ]

/-- Same frame convention as emitted Transcript.absorb (round 6). -/
theorem le32_public (n : Nat) : le32 n = PublicInitFrame.lengthBytes n := by
  simp [le32, PublicInitFrame.lengthBytes, List.range_succ, List.ofFn_succ]

theorem native_frame (s : Slice U8) :
    FinalRows.framed s = framed (codecModelBytes s) := by
  simp only [FinalRows.framed, framed, le32_eq, codecModelBytes, List.length_map]
  rfl

/-- The native slice operation as a total byte view. Parser/caller bounds are
required separately to establish that an emitted indexing operation succeeds. -/
def nativeSlice (s : Slice U8) (off len : Nat) : Slice U8 :=
  Slice.from ((s.val.drop off).take len) (by
    have hh := s.property
    simp only [List.length_take, List.length_drop]
    omega)

theorem nativeSlice_bytes (s : Slice U8) (off len : Nat) :
    codecModelBytes (nativeSlice s off len) = slice (codecModelBytes s) off len := by
  simp [codecModelBytes, nativeSlice, slice, List.map_take, List.map_drop]

/-- Expanded semantic records already contain their tag and length.
The premise is exactly one parser record projection, not a msgsOf equality. -/
def ParseFact_record (parsed : Parsed) (i : Nat) (record : Slice U8) : Prop :=
  codecModelBytes record = parsed.semantic[i]?.getD []

theorem semantic_supplier (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (i : Nat) (lo : 0 < i) (hi : i < 27) (record : Slice U8)
    (ParseFact_projection : ParseFact_record parsed i record) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub b parsed H i) = .payload m ∧
      codecModelBytes record = m.val := by
  refine ⟨_,early_bytes D E pub b parsed H ParseFact_bounds i lo (by omega), ?_⟩
  simpa only [rowBytes, if_pos hi, storedView, ParseFact_record] using ParseFact_projection

/-- A successful native decode determines its original canonical bytes,
so row 28's reserialization agrees with the stored input. -/
theorem inactive_reserializes (raw : Slice U8) (x : aspis_core.field.wide_exact.WideExact)
    (ParseFact_decode : aspis_core.field.wide_exact.WideExact.from_le_bytes raw = .ok (some x)) :
    CanonE x ∧ codecModelBytes (Array.to_slice (codecEncoderBytes x)) = codecModelBytes raw := by
  obtain ⟨res,hr,he,hc⟩ := wide_from_le_bytes_refines raw
  have hh : res = some x := by simpa only [ParseFact_decode, Result.ok.injEq] using hr.symm
  have hx := hc x hh
  rw [hh] at he
  have hd : FoldedLeafCodec.decodeWide (codecModelBytes raw) = some (absE x) := he.symm
  exact ⟨hx, (codecEncoderBytes_model x hx).trans
    (FoldedLeafCodec.encodeWide_of_decode _ _ hd)⟩

/-- Bytes in the native parsed View consumed by rows 27..32. The inactive
writer is represented by its already-proved concrete return value. -/
def viewSupplier (v : verifier.View) (i : Nat) : Bytes :=
  if i = 27 then framed (codecModelBytes v.y1)
  else if i = 28 then framed (codecModelBytes (Array.to_slice (codecEncoderBytes v.inactive)))
  else if i = 29 then framed (codecModelBytes v.round0)
  else if i = 30 then framed
    ((v.folded_root.map (fun a => codecModelBytes (Array.to_slice a))).getD [] ++
      codecModelBytes v.round1)
  else if i = 31 then framed (codecModelBytes v.final_message)
  else framed []

/-- Individual parser output projections. No frame/model-message equality is
assumed; the byte and size consequences are proved below. -/
def ParseFact_y1 (b : Bytes) (v : verifier.View) : Prop :=
  codecModelBytes v.y1 = expand 29 (slice b 7031 464)
def ParseFact_inactiveBytes (b : Bytes) (raw : Slice U8) : Prop :=
  codecModelBytes raw = slice b 7495 32
def ParseFact_round0 (b : Bytes) (v : verifier.View) : Prop :=
  codecModelBytes v.round0 = slice b 7527 224
def ParseFact_foldedRoot (b : Bytes) (v : verifier.View) : Prop :=
  v.folded_root.map (fun a => codecModelBytes (Array.to_slice a)) = some (slice b 7751 32)
def ParseFact_round1 (b : Bytes) (v : verifier.View) : Prop :=
  codecModelBytes v.round1 = slice b 7783 224
def ParseFact_final (b : Bytes) (v : verifier.View) : Prop :=
  codecModelBytes v.final_message = slice b 8007 2048

private theorem adjacent_slices (b : Bytes) (off n m : Nat) (h : off+n ≤ b.length) :
    slice b off n ++ slice b (off+n) m = slice b off (n+m) := by
  unfold slice
  rw [← List.drop_drop]
  have ht := List.take_append_drop n ((b.drop off).take (n+m))
  simpa only [List.take_take, Nat.min_eq_left (by omega : n ≤ n+m),
    List.drop_take, Nat.add_sub_cancel_left] using ht

/-- Every opening-stage row's supplier equals its msgsOf frame, including
row 28's writer and row 30's concatenation. -/
theorem view_suppliers (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (v : verifier.View) (inactiveRaw : Slice U8)
    (ParseFact_bounds : ParseFact_rowBounds b parsed) (ParseFact_length : b.length = 55815)
    (ParseFact_y : ParseFact_y1 b v)
    (ParseFact_i : ParseFact_inactiveBytes b inactiveRaw)
    (ParseFact_read : aspis_core.field.wide_exact.WideExact.from_le_bytes inactiveRaw = .ok (some v.inactive))
    (ParseFact_r0 : ParseFact_round0 b v) (ParseFact_root : ParseFact_foldedRoot b v)
    (ParseFact_r1 : ParseFact_round1 b v) (ParseFact_f : ParseFact_final b v)
    (i : Nat) (lo : 27 ≤ i) (hi : i < 33) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub b parsed H i) = .payload m ∧
      viewSupplier v i = m.val := by
  refine ⟨_,early_bytes D E pub b parsed H ParseFact_bounds i (by omega) hi, ?_⟩
  have hin := (inactive_reserializes inactiveRaw v.inactive ParseFact_read).2.trans ParseFact_i
  have hadj := adjacent_slices b 7751 32 224 (by omega)
  have hcases : i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [viewSupplier, rowBytes, storedView, ParseFact_y1, ParseFact_inactiveBytes,
      ParseFact_round0, ParseFact_foldedRoot, ParseFact_round1, ParseFact_final] at * <;>
    simp [ParseFact_y, hin, ParseFact_r0, ParseFact_root, ParseFact_r1, ParseFact_f, hadj]

/-- The final certificate parameter is the entire proof tail in the packed
path. This is an individual parser/caller slice projection. -/
def ParseFact_certificate (b : Bytes) (certificate : Slice U8) : Prop :=
  codecModelBytes certificate = b.drop AspisOneTx.certificateStart

theorem certificate_supplier (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (certificate : Slice U8) (ParseFact_cert : ParseFact_certificate b certificate)
    (j : Nat) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub b parsed H (34+j)) = .payload m ∧
      FinalRows.framed (nativeSlice certificate (64*j) 64) = m.val := by
  refine ⟨_,certificate_bytes D E pub b parsed H j, ?_⟩
  rw [native_frame, nativeSlice_bytes, ParseFact_cert]
  simp only [slice, certificatePayload, List.drop_drop]

/-- The two native pre-sampling certificate reads agree with decodePairS,
including Parse rejection. No successful-pair hypothesis is added. -/
theorem certificate_decode (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (certificate : Slice U8) (ParseFact_cert : ParseFact_certificate b certificate)
    (ParseFact_length : b.length = 55815) (j : Nat) (hj : j < 6) :
    ∃ result : Option (aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact),
      codecReadPair (nativeSlice certificate (64*j) 64) = .ok (match result with
        | none => .Err verifier.Error.Parse | some p => .Ok p) ∧
      result.map (fun p => (absE p.1, absE p.2)) =
        AspisOneTx.decodePairS (msgsOf D E pub b parsed H (34+j)) ∧
      (∀ p, result = some p → CanonE p.1 ∧ CanonE p.2) := by
  have hl : (nativeSlice certificate (64*j) 64).val.length = 64 := by
    have hh := congrArg List.length ParseFact_cert
    simp only [codecModelBytes, List.length_map, List.length_drop,
      AspisOneTx.certificateStart_eq, ParseFact_length] at hh
    simp only [nativeSlice, Slice.from_val, List.length_take, List.length_drop]
    omega
  obtain ⟨res,hr,he,hc⟩ := decodePairS_refines_reads (nativeSlice certificate (64*j) 64) hl
  refine ⟨res,hr, ?_,hc⟩
  rw [he]
  unfold AspisOneTx.decodePairS
  rw [certificate_bytes]
  congr 2
  apply congrArg TranscriptView.Message.payload
  apply Subtype.ext
  change PublicInitFrame.lengthBytes 64 ++ _ = _
  rw [← le32_public]
  have hm := nativeSlice_bytes certificate (64*j) 64
  rw [ParseFact_cert] at hm
  simpa only [framed, certificatePayload, slice, List.drop_drop,
    show (codecModelBytes (nativeSlice certificate (64*j) 64)).length = 64 by
      simp [codecModelBytes, hl]] using congrArg framed hm

/-- Codec equality for the native computed claims, for arbitrary canonical
native outputs. This does NOT identify finish_relation_round/fold_sums with
read33: that arithmetic refinement is a separate outstanding obligation. -/
theorem claims_supplier (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (hc : CanonE claim) (hr : CanonE rhs2) :
    ∃ raw : Array U8 64#usize,
      verifier.candidate.one_tx.claims_bytes claim rhs2 = .ok raw ∧
      LiteralTranscript.erase (AspisR33.claimsMessage (absE claim) (absE rhs2)) =
        .payload (AspisRows40.Protocol.finalMessage (codecModelBytes (Array.to_slice raw))
          (by have hh := raw.property; simp [codecModelBytes, Array.to_slice])) ∧
      FinalRows.framed (Array.to_slice raw) =
        (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload (absE claim) (absE rhs2))
          (AspisR33.claimsPayload_length _ _)).val := by
  obtain ⟨raw,hs,hm⟩ := claims_bytes_refines claim rhs2 hc hr
  refine ⟨raw,hs, ?_, ?_⟩
  · simp only [AspisR33.claimsMessage, LiteralTranscript.erase, hm]
  · rw [native_frame, hm]
    simp only [framed, AspisRows40.Protocol.finalMessage, le32_eq,
      AspisR33.claimsPayload_length]
    rfl

#print axioms le32_eq
#print axioms native_frame
#print axioms nativeSlice_bytes
#print axioms semantic_supplier
#print axioms inactive_reserializes
#print axioms view_suppliers
#print axioms certificate_supplier
#print axioms certificate_decode
#print axioms claims_supplier
end AspisRefine.Messages
