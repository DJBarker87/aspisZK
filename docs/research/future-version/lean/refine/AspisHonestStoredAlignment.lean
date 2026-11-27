import AspisHonestStoredRun
import AspisJoinParserBounds
import AspisHonestPublic

/-! First-33 stored byte alignment of the constructed run. Bounds and public
validity are proved from the constructed wire and spend, not target premises.
The restored opening words and semantic endpoint remain separate joins. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredAlignment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

def rowTail (result : Parsed) (i : Nat) : SelectedTranscriptParams.Message :=
  Messages.bounded (rowBytes result i)

/-- The initial semantic messages erase to their actual serialized row bytes. -/
theorem semantic_erasure (p : SemanticPrefixCodec.Full) (r0 : State)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (i : Fin 25) (h0 : i.val ≠ 0) :
    LiteralTranscript.erase (HonestSemanticReader.rowMessage p r0 word1 word2 i) =
      .payload (HonestSemanticReader.rowBytes i (p i)) := by
  simp only [HonestSemanticReader.rowMessage,HonestSemanticReader.message,ite_eq_right h0]
  split <;> rfl

/-- Generic alignment helper. Its layout/size premises are discharged below
from the full constructed parser result; none asserts alignment or a check. -/
theorem aligned_core (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (oracle : Bytes → State) (stored : Bytes) (parsed : Parsed) (p : SemanticPrefixCodec.Full) (r0 : State)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)
    (pairs : Fin 6 → HonestCertificate.Pair) (n : Nat) (hn : n = 33)
    (bounds : ∀ i, 0 < i → i < 33 → (rowBytes parsed i).length ≤ SelectedTranscriptParams.D)
    (root : bytes r0 = root0 parsed) (tag : parsed.wire[8]? = some 2)
    (rows : ∀ i : Fin 25, rowBytes parsed i.val = SemanticRecordCodec.encode (p i)) :
    Aligned parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle (HonestPublic.protocolPublic d)
        (proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))) n)) := by
  let pub := HonestPublic.protocolPublic d
  let rest := rowTail parsed
  let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs rest)
  generalize hP : AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored oracle pub pf n = P
  have hs := AspisR33.transcript_statement (AspisR33.protocolR33 D E) stored oracle pub pf n
  rw [hP] at hs
  have hl := AspisR33.transcript_length (AspisR33.protocolR33 D E) stored oracle pub pf n
  rw [hP] at hl
  have entries (i : Nat) (hi : i < 33) : ∃ c, P.rounds[i]? = some (pf i,c) := by
    have he := transcript_entry (AspisR33.protocolR33 D E) stored oracle pub pf n i (by omega)
    dsimp only at he
    rw [hP,AspisR33.message_off33 D E stored pf i _ (by omega)] at he
    exact ⟨_,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · change P.statement.tag = parsed.wire[8]?.getD 0
    rw [hs,tag]
    exact HonestPublic.protocolPublic_tag d
  · change ∃ decoded, SemanticPublicWire.parsePublic P.statement.pubBytes = some decoded
    rw [hs]
    exact ⟨_,HonestPublic.parse_bytes d⟩
  · simpa only [LiteralTranscript.erasePrefix,List.length_map] using hl.trans hn
  · obtain ⟨c,he⟩ := entries 0 (by omega)
    rw [show pf 0 = .initial r0 word1 from proof_zero ..] at he
    refine ⟨r0,c,?_,root⟩
    simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,LiteralTranscript.erase]
  · intro i lo hi
    obtain ⟨c,he⟩ := entries i hi
    by_cases h25 : i < 25
    · have hm := semantic_erasure p r0 word1 word2 ⟨i,h25⟩ (by exact Nat.ne_of_gt lo)
      have hb := rows ⟨i,h25⟩
      refine ⟨HonestSemanticReader.rowBytes ⟨i,h25⟩ (p ⟨i,h25⟩),c,?_,hb.symm⟩
      simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,pf,proof,dite_eq_left h25,hm]
    · have hb : (rowBytes parsed i).length ≤ SelectedTranscriptParams.D := bounds i lo hi
      have hm : (rest i).val = rowBytes parsed i := Messages.bounded_exact _ hb
      refine ⟨rest i,c,?_,hm⟩
      simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,pf,proof,dite_eq_right h25]
      simp only [HonestCertificate.tail,dite_eq_right (by omega : ¬ (34 ≤ i ∧ i < 40))]
      split <;> rfl


/-- Erased prefix transport with symbolic row counts. -/
theorem erased_take (pr : AspisR33.ProtocolR33) (stored : Bytes) (oracle : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n k : Nat) :
    (⟨(LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf (n+k))).statement,
      (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf (n+k))).rounds.take n⟩ :
      RawCutTranscriptRun.ErasedPrefix) =
      LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr stored oracle pub pf n) := by
  simp only [LiteralTranscript.erasePrefix,AspisR33.transcript_statement,← List.map_take]
  rw [AspisR33.transcript_take]

variable (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev w := HonestStoredRun.stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
abbrev result := HonestStoredRun.parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs

include r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs in
 theorem physical :
    slice (w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) 16 32 = bytes r0 ∧
    (w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs)[8]? = some 2 := by
  simp [w,HonestStoredRun.stored,HonestStoredRun.preCertificate,HonestStoredProof.front,
    HonestStoredProof.header, AspisOneTx.summedMagic, slice,List.append_assoc,List.drop_append,
    List.take_append,bytes_length,-List.ofFn_succ]

theorem semantic_row (i : Fin 25) :
    rowBytes (result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) i.val =
      SemanticRecordCodec.encode (p i) := by
  have hl : (SemanticPrefixCodec.encodeFull p).length = 25 := by
    simp [SemanticPrefixCodec.encodeFull, SemanticPrefixCodec.entriesOf]
  simp only [rowBytes,ite_eq_left (by have := i.isLt; omega : i.val < 27),result,
    HonestStoredRun.parsed]
  rw [List.getElem?_append_left (by rw [hl]; exact i.isLt)]
  simp only [SemanticPrefixCodec.encodeFull,SemanticPrefixCodec.entriesOf,List.map_ofFn,
    Function.comp_def,SemanticPrefixCodec.encodeEntry,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let stored := w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let parsed := result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))
    Aligned parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H (HonestPublic.protocolPublic d) pf 33)) := by
  apply aligned_core D E H _ _ p r0 d word1 word2 wordV pairs 33 rfl
  · have h := Messages.parsed_row_bounds _ _
      (HonestStoredRun.stored_parse r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs)
    exact h
  · exact (physical r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs).1.symm
  · exact (physical r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs).2
  · exact semantic_row r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs

/-- Full parser and both byte-alignment stages succeed on the same causal
forty-row run. The source-input reader and terminal equations remain open. -/
theorem reached (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord) :
    let stored := w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let parsed := result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))
    AspisOneTx.parseReachedS stored (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H (HonestPublic.protocolPublic d) pf 40)) =
      some parsed := by
  dsimp only
  let stored := w r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
  let parsed := result r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
  let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs (rowTail parsed))
  let pub := HonestPublic.protocolPublic d
  have hp : AspisOneTx.parseSummed stored = some parsed := HonestStoredRun.stored_parse ..
  have ha : Aligned parsed (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40))) := by
    rw [show AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40)) =
      LiteralTranscript.erasePrefix
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 33) from
          erased_take (AspisR33.protocolR33 D E) stored H pub pf 33 7]
    exact aligned r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs D E d word1 word2 wordV
  have hc : AspisOneTx.AlignedCert parsed (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40)) :=
    HonestCertificate.aligned D E _ (HonestStoredRun.preCertificate_length ..)
      pub p r0 word1 word2 wordV pairs (rowTail parsed) _
  change AspisOneTx.parseReachedS stored (LiteralTranscript.erasePrefix
    (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40)) = some parsed
  rw [AspisOneTx.parseReachedS,hp]
  exact ite_eq_left (And.intro ha hc)

#print axioms reached
#print axioms erased_take
#print axioms aligned_core
#print axioms semantic_erasure
#print axioms physical
#print axioms semantic_row
#print axioms aligned
end AspisRefine.HonestStoredAlignment
