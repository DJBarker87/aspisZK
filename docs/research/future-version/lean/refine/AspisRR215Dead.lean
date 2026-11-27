import AspisRRKS1Prover
import AspisRows40FinalStarts

/-! Round 215, item 1 (first part): addresses on which the concrete Aspis byte decoder `decFinal`
returns `none` at EVERY table, by frame shape alone.

* `decFinal_none_of_shape`: an input of length at most `L` that is not an absorb frame
  (`parseAbsorb` fails: shorter than 34 bytes or byte 32 nonzero) and does not begin with the
  first byte of the public-initialisation domain (85) is rejected by `dec` and by `finalRow`,
  hence by `decFinal`, at every table.
* `decFinal_none_derivation`: the honest sampler's derivation addresses (they begin with the
  37-byte tag `Round84.privateTag 6`, whose byte 32 is 108 and whose byte 0 is 97) and the
  empty read are rejected by `decFinal` at every table.
* `decFinal_none_of_label`: an input whose first byte is not 85 and whose byte 33 (the label
  position of an absorb frame) is below 160 or at least 200 is rejected at every table: the label
  dispatches to row 0 (the initialisation decoder, which needs the byte-85 domain) or to a row
  of 40 or more (no component, no final row).
* `decFinal_none_leaf`: an honest leaf address `[16, t] ++ 480 zero bytes ++ salt` has byte 33
  equal to 0, so it is rejected at every table.
* `node_parse_witness`: a node address `0x12 ++ left ++ right` has byte 32 equal to the last
  byte of `left` and byte 33 equal to the first byte of `right`; a node address CAN be an absorb
  frame. This is a statement about the frame parse only; it does not say that any node address
  decodes at any table.
* `starts_le_live`: for any decoder, the decoded first reads of a trace number at most the
  entries whose address is not known to be rejected at every table.

Nothing here constrains what the adversary submits or queries; the statements are about
fixed byte shapes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round215
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 CanonicalAddressEmbedding RecordedBinaryExperimentBin
open DecodedFirstReadUnionBound

/-- `dec` rejects a canonical address that is neither an absorb frame nor an initialisation frame. -/
theorem dec_none_of_frames (a : Addr BinHonestStartFrames.L)
    (hc : CanonicalByteAddress.Canonical a)
    (hn : parseAbsorb a = none) (hi : RawPublicInitParser.parse a = none)
    (T : Table Bytes State) : dec a.toBytes T = none := by
  have hs : RawFullPublicSelection.select a.toBytes T = none := by
    change RawPublicSelectionLift.select BinHonestStartFrames.L
      (FullPublicSelection.select BinHonestStartFrames.p)
      (toBytes (⟨a, hc⟩ : AddrC BinHonestStartFrames.L)) T = none
    rw [RawPublicSelectionLift.of_canonical]
    simp only [FullPublicSelection.select, hn, EarlyPublicSelection.initial, hi, Option.map_none]
  simp only [RecordedBinaryExperimentBin.dec, RawAdaptiveLiteralDecoder.decode, hs,
    Option.bind_none]

/-- An initialisation frame begins with the byte 85 of its domain tag. -/
theorem init_parse_none_of_head (a : Addr BinHonestStartFrames.L)
    (h : a.toBytes.getD 0 0 ≠ 85) : RawPublicInitParser.parse a = none := by
  cases hp : RawPublicInitParser.parse a with
  | none => rfl
  | some x =>
    obtain ⟨pub, root⟩ := x
    have hs := (RawPublicInitParser.parse_sound a pub root hp).2
    have hb := (PublicInitParse.parse_sound pub.pubBytes a root hs).2
    exfalso
    apply h
    rw [hb]
    simp [PublicInitFrame.domain]

theorem decFinal_none_of_shape (e : Bytes) (hL : e.length ≤ BinHonestStartFrames.L)
    (h32 : ¬ (34 ≤ e.length ∧ e.getD 32 1 = 0)) (h0 : e.getD 0 0 ≠ 85)
    (T : Table Bytes State) : AspisRows40.FinalStarts.decFinal e T = none := by
  let a : Addr BinHonestStartFrames.L := Addr.ofBytes e hL
  have hb : a.toBytes = e := Addr.toBytes_ofBytes e hL
  have hc : CanonicalByteAddress.Canonical a := CanonicalByteAddress.canonical_ofBytes e hL
  have hn : parseAbsorb a = none := by
    rw [AspisRows40.Starts.parseAbsorb_eq, hb]
    unfold AspisRows40.Starts.parseBytes
    rw [if_neg h32]
  have hi : RawPublicInitParser.parse a = none :=
    init_parse_none_of_head a (by rw [hb]; exact h0)
  have hd : dec e T = none := by
    have := dec_none_of_frames a hc hn hi T
    rwa [hb] at this
  have hf : AspisRows40.Starts.finalRow e = none := by
    unfold AspisRows40.Starts.finalRow AspisRows40.Starts.parseBytes
    rw [if_neg h32]
    rfl
  exact AspisRows40.Starts.decAspis_none _ e T hd hf

/-- The shape of a sampler-origin read: the empty read, or a derivation address (it begins with
the 37-byte tag `privateTag 6`). -/
def SamplerShape (e : Bytes) : Prop :=
  e = [] ∨ ∃ rest : Bytes, e = Round84.privateTag 6 ++ rest ∧ e.length ≤ 138

theorem decFinal_none_derivation (e : Bytes) (he : SamplerShape e) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal e T = none := by
  rcases he with rfl | ⟨rest, rfl, hl⟩
  · apply decFinal_none_of_shape _ (by norm_num [BinHonestStartFrames.L, SelectedTranscriptParams.L])
    · simp
    · simp
  · apply decFinal_none_of_shape _ (by
      simp only [BinHonestStartFrames.L, SelectedTranscriptParams.L]; omega)
    · have h32 : (Round84.privateTag 6 ++ rest).getD 32 1 = 108 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [Round84.privateTag])]
        simp [Round84.privateTag]
      rw [h32]; rintro ⟨_, h⟩; exact absurd h (by decide)
    · have h0 : (Round84.privateTag 6 ++ rest).getD 0 0 = 97 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [Round84.privateTag])]
        simp [Round84.privateTag]
      rw [h0]; decide

/-- An initialisation frame of any public statement begins with the byte 85. -/
theorem pubinit_parse_none (a : Addr BinHonestStartFrames.L) (pb : Bytes)
    (h : a.toBytes.getD 0 0 ≠ 85) : PublicInitParse.parse pb a = none := by
  cases hp : PublicInitParse.parse pb a with
  | none => rfl
  | some root =>
    exfalso
    apply h
    have hb := (PublicInitParse.parse_sound pb a root hp).2
    rw [hb]
    simp [PublicInitFrame.domain]

/-- The unified decoder rejects an absorb frame that is not an initialisation frame and whose
label byte dispatches to row 0 (byte below 160) or to a row of 40 or more (byte of 200 or more). -/
theorem unified_none_of_label (pub : UnifiedSampler.Public BinHonestStartFrames.L)
    (a : Addr BinHonestStartFrames.L) (T' : Table (Addr BinHonestStartFrames.L) State)
    (hD : 5 ≤ BinHonestStartFrames.p.D)
    (h0 : a.toBytes.getD 0 0 ≠ 85) (s : State) (lab : AspisV8R19.DuplexFrames.Byte) (data : Bytes)
    (hp : parseAbsorb a = some (s, lab, data)) (hlab : lab.val < 160 ∨ 200 ≤ lab.val) :
    UnifiedDecoder.decode BinHonestStartFrames.p hD pub a T' = none := by
  have hpi := pubinit_parse_none a pub.pubBytes h0
  unfold UnifiedDecoder.decode
  rw [hpi]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, hp, Option.bind_some]
  by_cases hr : UnifiedLabels.row lab = 0
  · rw [hr, UnifiedDecoder.component_initial]
    simp [DecoderStateList.lift, UnifiedInitialDecoder.decode, InitialDecoder.decode, hpi]
  · have hr40 : 33 ≤ UnifiedLabels.row lab := by
      have hrow : UnifiedLabels.row lab = lab.val - 160 := rfl
      omega
    rw [UnifiedDecoder.component_none _ _ _ _ hr40]

/-- `decFinal` rejects, at every table, an input that begins with a byte other than 85 and whose
byte 33 (the label position of an absorb frame) is below 160 or at least 200. -/
theorem decFinal_none_of_label (e : Bytes) (hL : e.length ≤ BinHonestStartFrames.L)
    (h0 : e.getD 0 0 ≠ 85)
    (hlab : (e.getD 33 0).val < 160 ∨ 200 ≤ (e.getD 33 0).val)
    (T : Table Bytes State) : AspisRows40.FinalStarts.decFinal e T = none := by
  by_cases h32 : 34 ≤ e.length ∧ e.getD 32 1 = 0
  swap
  · exact decFinal_none_of_shape e hL h32 h0 T
  let a : Addr BinHonestStartFrames.L := Addr.ofBytes e hL
  have hb : a.toBytes = e := Addr.toBytes_ofBytes e hL
  have hc : CanonicalByteAddress.Canonical a := CanonicalByteAddress.canonical_ofBytes e hL
  have hD : 5 ≤ BinHonestStartFrames.p.D := by
    norm_num [BinHonestStartFrames.p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have hpa : parseAbsorb a = some (stateOfBytes e, e.getD 33 0, e.drop 34) := by
    rw [AspisRows40.Starts.parseAbsorb_eq, hb]
    unfold AspisRows40.Starts.parseBytes
    rw [if_pos h32]
  have hf : AspisRows40.Starts.finalRow e = none := by
    unfold AspisRows40.Starts.finalRow AspisRows40.Starts.parseBytes
    rw [if_pos h32]
    simp only [Option.bind_some]
    have hrow : UnifiedLabels.row (e.getD 33 0) = (e.getD 33 0).val - 160 := rfl
    have hnc : ¬ (33 ≤ UnifiedLabels.row (e.getD 33 0) ∧ UnifiedLabels.row (e.getD 33 0) < 40) := by
      omega
    rw [if_neg hnc]
  have hd : dec e T = none := by
    unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode
    cases hs : RawFullPublicSelection.select e T with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some]
      unfold RawLiteralDecoderDensity.decode RawUnifiedDecoder.decode
      cases hc' : CanonicalRawTrace.decode BinHonestStartFrames.L e with
      | none => rfl
      | some ac =>
        have hb' : ac.1.toBytes = e := (CanonicalRawTrace.decode_iff _ e ac).1 hc'
        have hpa' : parseAbsorb ac.1 = some (stateOfBytes e, e.getD 33 0, e.drop 34) := by
          rw [AspisRows40.Starts.parseAbsorb_eq, hb']
          unfold AspisRows40.Starts.parseBytes
          rw [if_pos h32]
        have hu := unified_none_of_label pub ac.1 (RawBoundedTrace.table BinHonestStartFrames.L T) hD
          (by rw [hb']; exact h0) _ _ _ hpa' hlab
        simp only [Option.bind_some]
        rw [RawUnifiedDecoder.atCanonical_none BinHonestStartFrames.p hD pub ac T hu]
        rfl
  exact AspisRows40.Starts.decAspis_none _ e T hd hf

/-- The shape of an honest leaf address: tag bytes `16, t`, then 480 zero bytes, then the salt. -/
def LeafShape (e : Bytes) : Prop :=
  ∃ (t : AspisV8R19.DuplexFrames.Byte) (rest : Bytes),
    e = [16, t] ++ List.replicate 480 0 ++ rest ∧ e.length ≤ 514

theorem leaf_getD (t : AspisV8R19.DuplexFrames.Byte) (z rest : Bytes) (hz : z.length = 480)
    (h0z : ∀ k, z.getD k 0 = 0) :
    ([16, t] ++ z ++ rest).getD 0 0 = 16 ∧ ([16, t] ++ z ++ rest).getD 33 0 = 0 := by
  constructor
  · rw [List.getD_eq_getElem?_getD, List.append_assoc]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by simp only [List.length_append, hz, List.length_cons, List.length_nil]; omega),
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    have := h0z (33 - ([16, t] : Bytes).length)
    rw [List.getD_eq_getElem?_getD] at this
    simpa using this

theorem decFinal_none_leaf (e : Bytes) (he : LeafShape e) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal e T = none := by
  obtain ⟨t, rest, rfl, hl⟩ := he
  have hz : (List.replicate 480 (0 : AspisV8R19.DuplexFrames.Byte)).length = 480 :=
    List.length_replicate ..
  have h0z : ∀ k, (List.replicate 480 (0 : AspisV8R19.DuplexFrames.Byte)).getD k 0 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  obtain ⟨g0, g33⟩ := leaf_getD t _ rest hz h0z
  apply decFinal_none_of_label _ (by
    simp only [BinHonestStartFrames.L, SelectedTranscriptParams.L]; omega)
  · rw [g0]; decide
  · left
    rw [g33]; decide

/-- A node address can be an absorb frame: byte 32 is the last byte of the left child. -/
theorem node_parse_witness :
    ∃ l r : State, 34 ≤ (AspisRR.Fixed.nodeAddress l r).length ∧
      (AspisRR.Fixed.nodeAddress l r).getD 32 1 = 0 := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
  · simp [AspisRR.Fixed.nodeAddress, bytes_length]
  · simp [AspisRR.Fixed.nodeAddress, bytes, List.getD_eq_getElem?_getD]

/-- Decoded first reads are at most the entries not known to be rejected. -/
theorem starts_le_live {X M C I A Y : Type} [DecidableEq I] (dec : Dec X M C I A Y)
    (live : I → Prop) [DecidablePred live]
    (hdead : ∀ i, ¬ live i → ∀ t, dec i t = none)
    (t : Table I A) (tr : List (I × A)) :
    decoderFirstReads dec t tr ≤ (tr.filter (fun q => decide (live q.1))).length := by
  induction tr generalizing t with
  | nil => rfl
  | cons q tr ih =>
    have h := ih (put t q.1 q.2)
    simp only [decoderFirstReads, List.filter_cons]
    by_cases hl : live q.1
    · simp only [hl, decide_true, if_true, List.length_cons]
      split <;> omega
    · have hz : ¬ (t q.1 = none ∧ dec q.1 t ≠ none) := by
        intro hh; exact hh.2 (hdead q.1 hl t)
      simp only [hl, decide_false, if_false, hz, Bool.false_eq_true, ite_false, zero_add]
      exact h

#print axioms dec_none_of_frames
#print axioms init_parse_none_of_head
#print axioms decFinal_none_of_shape
#print axioms decFinal_none_derivation
#print axioms pubinit_parse_none
#print axioms unified_none_of_label
#print axioms decFinal_none_of_label
#print axioms leaf_getD
#print axioms decFinal_none_leaf
#print axioms node_parse_witness
#print axioms starts_le_live
end AspisRR.Round215
end
