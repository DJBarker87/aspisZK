import AspisHonestFinalRowsW5
import AspisHonestStoredRun

/-! W5, part 6 (1 December 2026): the stored bytes of the honest run at an ARBITRARY oracle.

The stored proof is `pre ++ certificate pairs`: a 55431-byte front (header, semantic rows,
opening values, openings, Merkle nodes) and the six 64-byte final-sumcheck pairs. The pairs of
rows 34..39 depend on the row-33 reply, and row 33 is the message the verifier derives from the
stored bytes (`AspisR33.derived33 stored`). The loop is cut by:

- `read33Bytes_congr`: the row-33 reader gives the same result on two parsed wires with the same
  semantic rows and the same first 55431 bytes. It reads the wire only through the tag byte,
  root 0, `rowBytes` (bytes below 10055) and the openings selected by the queries (bytes below
  28359): `aligned_eq`, `words_eq`, `typedRows_eq`, `input_eq`.
- `derived33_cert`: hence `derived33 (pre ++ certificate pairs)` does not depend on `pairs`,
  given only that the parser reads `pre ++ certificate pairs` with the same semantic rows for
  every `pairs` (`HonestParse`; `honest_parse` proves it for the honest front of
  `HonestStoredRun.preCertificate`, every typed content).
- `prefixOf_congr`: the running transcript depends on the stored bytes only through
  `derived33`, so it is the same at `pre ++ certificate pairs` for every `pairs`.
- `storedOf`: the honest stored bytes, `pre ++ certificate (pairsOf ..)`, the pairs read off the
  running transcript at the zero certificate (the same transcript, by the previous point).
- `alignedCert`: rows 34..39 of the published honest proof are the stored certificate frames.
- `aligned_rows`: the first-33 alignment from row-level byte facts of the prover's messages
  (`WireRows`: tag, public parse, row 0 root, rows 1..32 bytes equal to `rowBytes`).
- `parseReached`: `parseReachedS (storedOf ..) tr = some ⟨storedOf .., sem⟩` for the published
  honest transcript, from `HonestParse` and `WireRows`.
- `prefixOf_agree`: two rules that agree on rows below k give the same running transcript up to
  k; used to read the honest data from a rule that does not yet contain the final rows.
Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisR1.OraclePortCompactDraft
open AspisAcceptance (EW KQ)
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5
open SemanticCoefficientCodec MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

/-! ### The row-33 reader reads only the first 55431 bytes -/

/-- Same semantic rows and the same first 55431 wire bytes. -/
def PrefixEq (p p' : Parsed) : Prop :=
  p.semantic = p'.semantic ∧ p.wire.take 55431 = p'.wire.take 55431

theorem slice_take (b : Bytes) (K o m : Nat) (hk : o + m ≤ K) :
    slice (b.take K) o m = slice b o m := by
  unfold slice
  rw [List.drop_take, List.take_take]
  congr 1
  omega

theorem slice_eq {p p' : Parsed} (h : PrefixEq p p') (o m : Nat) (hk : o + m ≤ 55431) :
    slice p.wire o m = slice p'.wire o m := by
  rw [← slice_take p.wire 55431 o m hk, ← slice_take p'.wire 55431 o m hk, h.2]

theorem opening_eq {p p' : Parsed} (h : PrefixEq p p') (pos : Nat) (hpos : pos < 22) :
    OraclePortSelectedDraft.opening p pos = OraclePortSelectedDraft.opening p' pos := by
  unfold OraclePortSelectedDraft.opening
  exact slice_eq h _ _ (by omega)

theorem packed_eq {p p' : Parsed} (h : PrefixEq p p') (q : Fin 22 → Fin 262144) (kind i : Nat) :
    OraclePortStoredDecisionDraftC4.packed p q kind i =
      OraclePortStoredDecisionDraftC4.packed p' q kind i := by
  unfold OraclePortStoredDecisionDraftC4.packed
  cases hs : OraclePortStoredDecisionDraftC4.selectedPosition q kind i with
  | none => rfl
  | some pos =>
    have hmem : pos ∈ List.range 22 := by
      unfold OraclePortStoredDecisionDraftC4.selectedPosition at hs
      exact List.mem_of_find?_eq_some hs
    have hpos : pos < 22 := List.mem_range.mp hmem
    simp only [Option.map_some, opening_eq h pos hpos]

theorem words_eq {p p' : Parsed} (h : PrefixEq p p') (q : Fin 22 → Fin 262144) :
    OraclePortStoredDecisionDraftC4.words p q = OraclePortStoredDecisionDraftC4.words p' q := by
  unfold OraclePortStoredDecisionDraftC4.words
  simp only [packed_eq h q]

theorem typedRows_eq {p p' : Parsed} (h : PrefixEq p p') (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) :
    OraclePortStoredDecisionDraftC4.typedRows p q tr =
      OraclePortStoredDecisionDraftC4.typedRows p' q tr := by
  unfold OraclePortStoredDecisionDraftC4.typedRows
  rw [words_eq h q]

theorem input_eq {p p' : Parsed} (h : PrefixEq p p') (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) :
    OraclePortStoredDecisionDraftC4.input p q tr = OraclePortStoredDecisionDraftC4.input p' q tr := by
  unfold OraclePortStoredDecisionDraftC4.input
  rw [typedRows_eq h q tr]

theorem rowBytes_eq {p p' : Parsed} (h : PrefixEq p p') (row : Nat) :
    rowBytes p row = rowBytes p' row := by
  unfold rowBytes
  rw [h.1, slice_eq h 7031 464 (by norm_num), slice_eq h 7495 32 (by norm_num),
    slice_eq h 7527 224 (by norm_num), slice_eq h 7751 256 (by norm_num),
    slice_eq h 8007 2048 (by norm_num)]

theorem wire8_eq {p p' : Parsed} (h : PrefixEq p p') : p.wire[8]? = p'.wire[8]? := by
  have h8 := congrArg (fun l : Bytes => l[8]?) h.2
  simpa [List.getElem?_take] using h8

theorem aligned_eq {p p' : Parsed} (h : PrefixEq p p') (tr : RawCutTranscriptRun.ErasedPrefix) :
    Aligned p tr = Aligned p' tr := by
  have hr : rowBytes p = rowBytes p' := funext (rowBytes_eq h)
  have h0 : root0 p = root0 p' := slice_eq h 16 32 (by norm_num)
  unfold Aligned
  rw [wire8_eq h, h0, hr]

theorem read33Bytes_congr (s s' : Bytes) (p p' : Parsed)
    (hp : AspisOneTx.parseSummed s = some p) (hp' : AspisOneTx.parseSummed s' = some p')
    (h : PrefixEq p p') (tr : RawCutTranscriptRun.ErasedPrefix) :
    AspisR33.read33Bytes s tr = AspisR33.read33Bytes s' tr := by
  by_cases ha : Aligned p' (AspisOneTx.take33 tr)
  · have h1 : AspisR33.parsePrefix33S s tr = some p := by
      simp [AspisR33.parsePrefix33S, hp, aligned_eq h, ha]
    have h2 : AspisR33.parsePrefix33S s' tr = some p' := by
      simp [AspisR33.parsePrefix33S, hp', ha]
    simp [AspisR33.read33Bytes, h1, h2, input_eq h]
  · have h1 : AspisR33.parsePrefix33S s tr = none := by
      simp [AspisR33.parsePrefix33S, hp, aligned_eq h, ha]
    have h2 : AspisR33.parsePrefix33S s' tr = none := by
      simp [AspisR33.parsePrefix33S, hp', ha]
    simp [AspisR33.read33Bytes, h1, h2]

theorem derived33_congr (s s' : Bytes)
    (hr : ∀ tr, AspisR33.read33Bytes s tr = AspisR33.read33Bytes s' tr)
    (P : LiteralTranscript.Prefix) : AspisR33.derived33 s P = AspisR33.derived33 s' P := by
  unfold AspisR33.derived33 AspisR33.read33
  rw [hr]

/-! ### The running transcript depends on the stored bytes only through row 33 -/

theorem prefixOf_congr (s s' : Bytes) (hd : ∀ P, AspisR33.derived33 s P = AspisR33.derived33 s' P)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step) (n : Nat) :
    prefixOf s H pub step n = prefixOf s' H pub step n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : rowMsg s step n (prefixOf s' H pub step n) =
        rowMsg s' step n (prefixOf s' H pub step n) := by
      unfold rowMsg
      rw [hd]
    simp only [prefixOf, ih, hr]

/-- Two rules agreeing on the rows below `k` give the same running transcript up to `k`. -/
theorem prefixOf_agree (s : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (st st' : Step) (k : Nat) (hag : ∀ i, i < k → ∀ P, st i P = st' i P) (n : Nat) (hn : n ≤ k) :
    prefixOf s H pub st n = prefixOf s H pub st' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (by omega)
    have hr : rowMsg s st n (prefixOf s H pub st' n) = rowMsg s st' n (prefixOf s H pub st' n) := by
      unfold rowMsg
      split_ifs
      · rfl
      · exact hag n (by omega) _
    simp only [prefixOf, e, hr]

/-! ### The honest stored bytes -/

/-- The parser reads `pre ++ certificate pairs` with the same semantic rows for every pairs. -/
def HonestParse (pre : Bytes) (sem : List Bytes) : Prop :=
  ∀ pairs : Fin 6 → HonestCertificate.Pair,
    AspisOneTx.parseSummed (pre ++ HonestCertificate.certificate pairs) =
      some ⟨pre ++ HonestCertificate.certificate pairs, sem⟩

/-- `HonestParse` holds for the honest front, for every typed content. -/
theorem honest_parse (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b y1 : Fin 29 → LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :
    HonestParse (HonestStoredRun.preCertificate r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2)
      (SemanticPrefixCodec.encodeFull p ++
        [HonestCompactRows.header 25 ++ FixedWidthDecoder.encode encodeLow a,
         HonestCompactRows.header 26 ++ FixedWidthDecoder.encode encodeLow b]) :=
  fun pairs => HonestStoredRun.stored_parse r0 r2 p a b y1 inactive polys c1 c2 v s n0 n1 n2 pairs

theorem prefixEq_cert (pre : Bytes) (sem : List Bytes) (hpre : pre.length = 55431) (c c' : Bytes) :
    PrefixEq ⟨pre ++ c, sem⟩ ⟨pre ++ c', sem⟩ := by
  refine ⟨rfl, ?_⟩
  show (pre ++ c).take 55431 = (pre ++ c').take 55431
  rw [List.take_left' hpre, List.take_left' hpre]

variable (pre : Bytes) (sem : List Bytes) (hpre : pre.length = 55431) (hparse : HonestParse pre sem)

include hpre hparse in
theorem derived33_cert (pairs pairs' : Fin 6 → HonestCertificate.Pair) (P : LiteralTranscript.Prefix) :
    AspisR33.derived33 (pre ++ HonestCertificate.certificate pairs) P =
      AspisR33.derived33 (pre ++ HonestCertificate.certificate pairs') P :=
  derived33_congr _ _ (read33Bytes_congr _ _ _ _ (hparse pairs) (hparse pairs')
    (prefixEq_cert pre sem hpre _ _)) P

variable (H : Bytes → State) (pub : LiteralTranscript.Public)
    (F : ℕ → EW) (U : KQ → ℕ → EW) (base : Step)

/-- The zero certificate. -/
def c0 : Fin 6 → HonestCertificate.Pair := fun _ => (0, 0)

/-- The final-sumcheck pairs the prover writes, read off its running transcript. -/
def pairsOf : Fin 6 → HonestCertificate.Pair := fun b =>
  finalPair F U (prefixOf (pre ++ HonestCertificate.certificate c0) H pub (finalStep F U base)
    (34 + b.val)) b.val

/-- The honest stored bytes. -/
def storedOf : Bytes := pre ++ HonestCertificate.certificate (pairsOf pre H pub F U base)

include hpre hparse in
theorem prefix_storedOf (n : Nat) :
    prefixOf (storedOf pre H pub F U base) H pub (finalStep F U base) n =
      prefixOf (pre ++ HonestCertificate.certificate c0) H pub (finalStep F U base) n :=
  prefixOf_congr _ _ (derived33_cert pre sem hpre hparse _ _) H pub _ n

include hpre hparse in
theorem msg_cert (b : Nat) (hb : b < 6) :
    msgAt (storedOf pre H pub F U base) H pub (finalStep F U base) (34 + b) =
      AspisR33.claimsMessage (pairsOf pre H pub F U base ⟨b, hb⟩).1
        (pairsOf pre H pub F U base ⟨b, hb⟩).2 := by
  rw [msgAt_off33 (storedOf pre H pub F U base) H pub (finalStep F U base) (34 + b) (by omega)]
  show (if 34 ≤ 34 + b ∧ 34 + b < 40 then _ else _) = _
  rw [if_pos ⟨by omega, by omega⟩, show 34 + b - 34 = b by omega,
    prefix_storedOf pre sem hpre hparse H pub F U base]
  rfl

include hpre hparse in
/-- Rows 34..39 of the published honest proof are the stored certificate frames. -/
theorem alignedCert (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    AspisOneTx.AlignedCert ⟨storedOf pre H pub F U base, sem⟩
      (erased D E (storedOf pre H pub F U base) H pub (finalStep F U base) 40) := by
  intro b hb
  let i : Fin 6 := ⟨b, hb⟩
  refine ⟨AspisRows40.Protocol.finalMessage
      (AspisR33.claimsPayload (pairsOf pre H pub F U base i).1 (pairsOf pre H pub F U base i).2)
      (AspisR33.claimsPayload_length _ _),
    chalAt (storedOf pre H pub F U base) H pub (finalStep F U base) (34 + b), ?_, ?_⟩
  · rw [erased_entry D E _ H pub _ 40 (34 + b) (by omega),
      msg_cert pre sem hpre hparse H pub F U base b hb]
    rfl
  · have hs := HonestCertificate.read (pairsOf pre H pub F U base) pre hpre i
    show _ = framed (slice (pre ++ HonestCertificate.certificate (pairsOf pre H pub F U base))
      (AspisOneTx.certificateStart + 64 * i.val) 64)
    rw [hs]
    exact HonestCertificate.framed_payload _ _

/-! ### First-33 alignment and the parse -/

/-- Row-level byte facts of the prover's first 33 messages against a parsed wire. -/
structure WireRows (stored : Bytes) (step : Step) (p : Parsed) : Prop where
  tag : pub.tag = p.wire[8]?.getD 0
  pub_parse : ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x
  row0 : ∃ root word, msgAt stored H pub step 0 = .initial root word ∧ bytes root = root0 p
  rows : ∀ row, 0 < row → row < 33 → ∃ b,
    LiteralTranscript.erase (msgAt stored H pub step row) = .payload b ∧ b.val = rowBytes p row

theorem aligned_rows (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (step : Step) (p : Parsed) (n : Nat) (hn : 33 ≤ n)
    (hw : WireRows H pub stored step p) :
    Aligned p (AspisOneTx.take33 (erased D E stored H pub step n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (erased D E stored H pub step n).statement.tag = _
    rw [erased_statement]
    exact hw.tag
  · change ∃ d, SemanticPublicWire.parsePublic (erased D E stored H pub step n).statement.pubBytes = some d
    rw [erased_statement]
    exact hw.pub_parse
  · simp only [AspisOneTx.take33, List.length_take, erased, LiteralTranscript.erasePrefix,
      List.length_map, AspisR33.transcript_length]
    omega
  · obtain ⟨root, word, hm, hb⟩ := hw.row0
    refine ⟨root, chalAt stored H pub step 0, ?_, hb⟩
    rw [take33_entry D E stored H pub step n 0 (by omega) (by omega), hm]
    rfl
  · intro row lo hi
    obtain ⟨b, hb, hv⟩ := hw.rows row lo hi
    exact ⟨b, chalAt stored H pub step row,
      by rw [take33_entry D E stored H pub step n row (by omega) hi, hb], hv⟩

include hpre hparse in
/-- The decision's parser reaches the honest stored bytes on the published honest transcript. -/
theorem parseReached (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (hw : WireRows H pub (storedOf pre H pub F U base) (finalStep F U base)
      ⟨storedOf pre H pub F U base, sem⟩) :
    AspisOneTx.parseReachedS (storedOf pre H pub F U base)
        (erased D E (storedOf pre H pub F U base) H pub (finalStep F U base) 40) =
      some ⟨storedOf pre H pub F U base, sem⟩ := by
  have hp : AspisOneTx.parseSummed (storedOf pre H pub F U base) =
      some ⟨storedOf pre H pub F U base, sem⟩ := hparse _
  have ha := aligned_rows H pub D E _ _ _ 40 (by omega) hw
  have hc := alignedCert pre sem hpre hparse H pub F U base D E
  rw [AspisOneTx.parseReachedS, hp]
  exact ite_eq_left (And.intro ha hc)

#print axioms slice_take
#print axioms slice_eq
#print axioms packed_eq
#print axioms words_eq
#print axioms typedRows_eq
#print axioms input_eq
#print axioms rowBytes_eq
#print axioms wire8_eq
#print axioms aligned_eq
#print axioms read33Bytes_congr
#print axioms derived33_congr
#print axioms prefixOf_congr
#print axioms prefixOf_agree
#print axioms honest_parse
#print axioms prefixEq_cert
#print axioms derived33_cert
#print axioms prefix_storedOf
#print axioms msg_cert
#print axioms alignedCert
#print axioms aligned_rows
#print axioms parseReached
end AspisRefine.HonestStoredW5
