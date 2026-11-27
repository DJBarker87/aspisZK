import AspisDigMsgs

/-! Construction alignment for the actual R33 transcript, not an alignment
hypothesis. Opaque-public validity/tag obligations belong to R-BIND. Packed,
two-fold verify_hooked only; no acceptance or whole-caller refinement claim. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft

/-- Generic access to an actual causal transcript entry. -/
theorem transcript_entry (pr : AspisR33.ProtocolR33) (b : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (hi : i < n) :
    ∃ c, (AspisR33.transcriptR33 pr b H pub pf n).rounds[i]? =
      some (pr.msg b pf i (AspisR33.transcriptR33 pr b H pub pf i), c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · obtain ⟨c,hc⟩ := ih h
      refine ⟨c, ?_⟩
      change ((_ ++ [_])[i]?) = _
      rw [List.getElem?_append_left (by rw [AspisR33.transcript_length]; exact h)]
      exact hc
    · have he : i = n := by omega
      subst i
      refine ⟨(eval H (pr.samp n (AspisR33.transcriptR33 pr b H pub pf n)
        (pr.msg b pf n (AspisR33.transcriptR33 pr b H pub pf n))).toProgram).2, ?_⟩
      change ((_ ++ [_])[n]?) = _
      rw [List.getElem?_append_right (by rw [AspisR33.transcript_length])]
      simp only [AspisR33.transcript_length, Nat.sub_self, List.getElem?_cons_zero]

abbrev transcript (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (n : Nat) := LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
        (msgsOf D E pub b parsed H) n)

theorem transcript_statement (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (n : Nat) :
    (transcript D E pub b parsed H n).statement = pub := by
  simp only [transcript, LiteralTranscript.erasePrefix, AspisR33.transcript_statement]

theorem transcript_length (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (n : Nat) :
    (transcript D E pub b parsed H n).rounds.length = n := by
  simp only [transcript, LiteralTranscript.erasePrefix, List.length_map,
    AspisR33.transcript_length]

theorem transcript_take (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (i k : Nat) :
    (⟨(transcript D E pub b parsed H (i+k)).statement,
      (transcript D E pub b parsed H (i+k)).rounds.take i⟩ : RawCutTranscriptRun.ErasedPrefix) =
      transcript D E pub b parsed H i := by
  simp only [transcript, LiteralTranscript.erasePrefix, ← List.map_take,
    AspisR33.transcript_statement]
  exact congrArg (fun rs => FS.Prefix.mk pub
    (rs.map fun mc => (LiteralTranscript.erase mc.1,mc.2)))
    (AspisR33.transcript_take (AspisR33.protocolR33 D E) b H pub
      (msgsOf D E pub b parsed H) k i)

theorem erased_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (n i : Nat) (hi : i < n) :
    ∃ c, (transcript D E pub b parsed H n).rounds[i]? =
      some (LiteralTranscript.erase (msgsOf D E pub b parsed H i), c) := by
  obtain ⟨c,hc⟩ := transcript_entry (AspisR33.protocolR33 D E) b H pub
    (msgsOf D E pub b parsed H) n i hi
  have hm : (AspisR33.protocolR33 D E).msg b (msgsOf D E pub b parsed H) i
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
        (msgsOf D E pub b parsed H) i) = msgsOf D E pub b parsed H i := by
    by_cases hh : i = 33
    · subst i
      rw [AspisR33.message_33, ← row33_consistent]
    · exact AspisR33.message_off33 D E b _ i _ hh
  rw [hm] at hc
  refine ⟨c, ?_⟩
  simp only [transcript, LiteralTranscript.erasePrefix, List.getElem?_map, hc,
    Option.map_some]

/-- Certificate alignment needs no parser/canonicality/success premise at all:
the same exact slices, including short slices, are used on both sides. -/
theorem alignedCert (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    AspisOneTx.AlignedCert (storedView b parsed) (transcript D E pub b parsed H 40) := by
  intro j hj
  obtain ⟨c,hc⟩ := erased_entry D E pub b parsed H 40 (34+j) (by omega)
  rw [certificate_bytes] at hc
  exact ⟨_,c,hc,rfl⟩

/-- These two public propositions are intentionally not inferred by parsing the
opaque public carrier in this lane. They expose the existing Aligned contract. -/
def PublicFact_valid (pub : LiteralTranscript.Public) : Prop :=
  ∃ decoded, SemanticPublicWire.parsePublic pub.pubBytes = some decoded

def PublicFact_tag (pub : LiteralTranscript.Public) (b : Bytes) : Prop :=
  pub.tag = b[8]?.getD 0

/-- R1 alignment of the first 33 actual causal rows. The byte/length hypotheses
are parser output facts, while the two public hypotheses belong to R-BIND. -/
theorem aligned33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (ParseFact_length : 48 ≤ b.length)
    (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (PublicFact_validity : PublicFact_valid pub) (PublicFact_variant : PublicFact_tag pub b) :
    Aligned (storedView b parsed) (transcript D E pub b parsed H 33) := by
  have hs : (transcript D E pub b parsed H 33).statement = pub :=
    transcript_statement D E pub b parsed H 33
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact PublicFact_variant
  · rw [hs]; exact PublicFact_validity
  · exact transcript_length D E pub b parsed H 33
  · obtain ⟨c,hc⟩ := erased_entry D E pub b parsed H 33 0 (by omega)
    have hm : LiteralTranscript.erase (msgsOf D E pub b parsed H 0) =
        .initial (rootState b) := by
      rw [msgsOf_off33 D E pub b parsed H 0 (by omega)]
      rfl
    rw [hm] at hc
    exact ⟨rootState b,c,hc,rootState_bytes b ParseFact_length⟩
  · intro i lo hi
    obtain ⟨c,hc⟩ := erased_entry D E pub b parsed H 33 i hi
    rw [early_bytes D E pub b parsed H ParseFact_bounds i lo hi] at hc
    exact ⟨_,c,hc,rfl⟩

theorem take33_transcript40 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    AspisOneTx.take33 (transcript D E pub b parsed H 40) =
      transcript D E pub b parsed H 33 := by
  exact transcript_take D E pub b parsed H 33 7

/-- Both exact predicates consumed by parseReachedS. No alignment premise. -/
theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (ParseFact_wire : parsed.wire = b)
    (ParseFact_length : 48 ≤ b.length)
    (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (PublicFact_validity : PublicFact_valid pub) (PublicFact_variant : PublicFact_tag pub b) :
    Aligned parsed (AspisOneTx.take33 (transcript D E pub b parsed H 40)) ∧
      AspisOneTx.AlignedCert parsed (transcript D E pub b parsed H 40) := by
  have he : storedView b parsed = parsed := by
    cases parsed with
    | mk wire sem => exact congrArg (fun w => Parsed.mk w sem) ParseFact_wire.symm
  constructor
  · rw [take33_transcript40]
    simpa only [he] using aligned33 D E pub b parsed H ParseFact_length ParseFact_bounds
      PublicFact_validity PublicFact_variant
  · simpa only [he] using alignedCert D E pub b parsed H

#print axioms transcript_entry
#print axioms transcript_statement
#print axioms transcript_length
#print axioms transcript_take
#print axioms erased_entry
#print axioms alignedCert
#print axioms aligned33
#print axioms take33_transcript40
#print axioms aligned
end AspisRefine.Messages
