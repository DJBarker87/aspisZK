import AspisHonestCertificate
import AspisHonestCausalSemantic

/-! One stored wire, its forward Parsed result, and its actual causal forty-row
run under the chosen total oracle. This is a parser/transcript join; preCertificate
alignment, authentication on this assembled Parsed and terminal equations
remain distinct obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredRun
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft SemanticCoefficientCodec
open MixedLeafEncoding FoldedLeafCodec HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

variable (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2) (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)

def preCertificate : Bytes :=
  HonestStoredProof.front r0 r2 p a b y1 inactive polys ++
    HonestPackedOpenings.region c1 c2 v s ++
    (List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2)

theorem preCertificate_length : (preCertificate r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2).length = 55431 := by
  simp only [preCertificate, List.length_append, HonestStoredProof.front_length,
    HonestPackedOpenings.region_length, List.length_ofFn]

def stored (pairs : Fin 6 → HonestCertificate.Pair) : Bytes :=
  preCertificate r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 ++ HonestCertificate.certificate pairs

def parsed (pairs : Fin 6 → HonestCertificate.Pair) : Parsed :=
  ⟨stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs,
    SemanticPrefixCodec.encodeFull p ++
      [HonestCompactRows.header 25 ++ FixedWidthDecoder.encode encodeLow a,
       HonestCompactRows.header 26 ++ FixedWidthDecoder.encode encodeLow b]⟩

theorem stored_parse (pairs : Fin 6 → HonestCertificate.Pair) :
    AspisOneTx.parseSummed (stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) =
      some (parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs) := by
  have h := HonestStoredProof.parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2
    (HonestCertificate.fixed pairs)
  simpa only [HonestStoredProof.wire, HonestMergedWire.wire, HonestCertificate.fixed_bytes,
    stored, preCertificate, parsed, List.append_assoc] using h

/-- Independent typed data is enough to construct the whole operational run,
read its semantic preCertificate, align the serialized final certificate, and prove
shared-oracle consistency. No acceptance or successful row-33 read is claimed. -/
theorem constructed (pairs : Fin 6 → HonestCertificate.Pair)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (word1 : LiteralTranscript.C1Word)
    (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)
    (rest : Nat → SelectedTranscriptParams.Message)
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact) :
    let w := stored r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let result := parsed r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs
    let pf := proof p r0 word1 word2 wordV (HonestCertificate.tail pairs rest)
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) w H pub pf 40
    AspisOneTx.parseSummed w = some result ∧
    P.rounds.length = 40 ∧
    LiteralSemanticPrefix.read eK 0 (P.rounds.take 25) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK word2) p (fun _ => 0)) ∧
    AspisOneTx.AlignedCert result (LiteralTranscript.erasePrefix P) ∧
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) w pf 40 0 ⟨pub,[]⟩)).2 = P ∧
    (∀ q ∈ (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) w pf 40 0 ⟨pub,[]⟩)).1,
      q.2 = H q.1) := by
  dsimp only
  refine ⟨stored_parse ..,AspisR33.transcript_length ..,?_,?_,?_,?_⟩
  · exact HonestCausalSemantic.read ..
  · exact HonestCertificate.aligned D E _ (preCertificate_length ..) pub p r0 word1 word2 wordV pairs rest _
  · exact program_result ..
  · exact HonestCausalOracle.answers H _

#print axioms preCertificate_length
#print axioms stored_parse
#print axioms constructed
end AspisRefine.HonestStoredRun
