import AspisDigMsgsSuppliers

/-! Native serialization realization of msgsOf's COMPUTED model claims.
The existential representatives below are not identified with the emitted
finish_relation_round / fold_sums return values. That arithmetic connection
remains a source refinement obligation, never a parser hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

private theorem absCM31_surjective (z : AspisV8R15.ExactTowerBase.CM31Exact) :
    ∃ x : aspis_core.field.CM31, CanonCM31 x ∧ absCM31 x = z := by
  rcases z with ⟨a,b⟩
  obtain ⟨x,hx,ex⟩ := absM31_surjective a
  obtain ⟨y,hy,ey⟩ := absM31_surjective b
  refine ⟨⟨x,y⟩,⟨hx,hy⟩, ?_⟩
  change (⟨absM31 x,absM31 y⟩ : AspisV8R15.ExactTowerBase.CM31Exact) = _
  rw [ex,ey]

private theorem absQM31_surjective (z : AspisV8R15.ExactTowerBase.QM31Exact) :
    ∃ x : aspis_core.field.QM31, CanonQM31 x ∧ absQM31 x = z := by
  rcases z with ⟨a,b⟩
  obtain ⟨x,hx,ex⟩ := absCM31_surjective a
  obtain ⟨y,hy,ey⟩ := absCM31_surjective b
  refine ⟨⟨x,y⟩,⟨hx,hy⟩, ?_⟩
  change (⟨absCM31 x,absCM31 y⟩ : AspisV8R15.ExactTowerBase.QM31Exact) = _
  rw [ex,ey]

theorem absE_surjective (z : AspisWideTower.WideExact) :
    ∃ x : aspis_core.field.wide_exact.WideExact, CanonE x ∧ absE x = z := by
  rcases z with ⟨a,b⟩
  obtain ⟨x,hx,ex⟩ := absQM31_surjective a
  obtain ⟨y,hy,ey⟩ := absQM31_surjective b
  refine ⟨⟨x,y⟩,⟨hx,hy⟩, ?_⟩
  change (⟨absQM31 x,absQM31 y⟩ : AspisWideTower.WideExact) = _
  rw [ex,ey]

/-- No claimed-value inputs: these are the values computed by the model's
byte reader from b and the actual prefix under H, with its rejected-input
zero fallback. -/
def computedPair (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : OraclePortCompactDraft.Parsed)
    (H : Bytes → State) : AspisWideTower.WideExact × AspisWideTower.WideExact :=
  (AspisR33.read33 b (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
    (baseMsgs b parsed) 33)).getD (0,0)

theorem row33_computed (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : OraclePortCompactDraft.Parsed)
    (H : Bytes → State) :
    msgsOf D E pub b parsed H 33 =
      AspisR33.claimsMessage (computedPair D E pub b parsed H).1
        (computedPair D E pub b parsed H).2 := by
  change AspisR33.derived33 b _ = _
  unfold AspisR33.derived33 computedPair
  cases AspisR33.read33 b (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
    (baseMsgs b parsed) 33) with
  | none => rfl
  | some pair => rcases pair with ⟨a,b⟩; rfl

/-- Unconditional satisfiability/serialization theorem for row 33, including
reader failure. Existential native representatives of the computed pair
serialize with the ACTUAL emitted claims_bytes into exactly msgsOf 33. -/
theorem row33_serializes (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : OraclePortCompactDraft.Parsed)
    (H : Bytes → State) :
    ∃ (claim rhs2 : aspis_core.field.wide_exact.WideExact) (raw : Array U8 64#usize),
      CanonE claim ∧ CanonE rhs2 ∧
      absE claim = (computedPair D E pub b parsed H).1 ∧
      absE rhs2 = (computedPair D E pub b parsed H).2 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes claim rhs2 = .ok raw ∧
      LiteralTranscript.erase (msgsOf D E pub b parsed H 33) =
        .payload (AspisRows40.Protocol.finalMessage (codecModelBytes (Array.to_slice raw))
          (by have hh := raw.property; simp [codecModelBytes, Array.to_slice])) ∧
      FinalRows.framed (Array.to_slice raw) =
        (AspisRows40.Protocol.finalMessage
          (AspisR33.claimsPayload (computedPair D E pub b parsed H).1
            (computedPair D E pub b parsed H).2) (AspisR33.claimsPayload_length _ _)).val := by
  obtain ⟨x,hx,ex⟩ := absE_surjective (computedPair D E pub b parsed H).1
  obtain ⟨y,hy,ey⟩ := absE_surjective (computedPair D E pub b parsed H).2
  obtain ⟨raw,hs,hm,hf⟩ := claims_supplier x y hx hy
  refine ⟨x,y,raw,hx,hy,ex,ey,hs, ?_, ?_⟩
  · rw [row33_computed, ← ex, ← ey]
    exact hm
  · simpa only [ex,ey] using hf

/-- The natural-limb row-protocol interface requested by the supplier table,
without canonicality premises. -/
theorem claims_protocol_supplier (claim rhs2 : aspis_core.field.wide_exact.WideExact) :
    ∃ raw : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes claim rhs2 = .ok raw ∧
      FinalRows.framed (Array.to_slice raw) =
        (AspisRows40.Protocol.finalMessage
          (AspisRows40.Protocol.claimsPayload (codecWideLimbs claim) (codecWideLimbs rhs2))
          (AspisRows40.Protocol.pair_length _ _ rfl rfl)).val := by
  obtain ⟨raw,hs,hm⟩ := claims_bytes_protocol_refines claim rhs2
  refine ⟨raw,hs, ?_⟩
  rw [native_frame, hm]
  change le32 _ ++ _ = PublicInitFrame.lengthBytes 64 ++ _
  simp only [AspisRows40.Protocol.claimsPayload]
  rw [AspisRows40.Protocol.pair_length _ _ rfl rfl, le32_public]

#print axioms absE_surjective
#print axioms row33_computed
#print axioms row33_serializes
#print axioms claims_protocol_supplier
end AspisRefine.Messages
