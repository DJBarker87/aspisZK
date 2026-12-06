import AspisHonestStoredOpening

/-! Forward staged payload readback on byte-restored rows of the actual causal
run. The words are those selected from the stored openings by the model. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredOpening
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening
attribute [local instance] Classical.propDecidable

/-- A payload restored at an opening row retains the exact strict codec input,
including the second-word constructor at row 30. -/
theorem readAt_restore {A : Type} (decode : Bytes → Option A)
    (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (i : Nat) (lo : 25 ≤ i) (hi : i < 33)
    (b : SelectedTranscriptParams.Message) (c : LiteralTranscript.Challenge)
    (entry : tr.rounds[i]? = some (.payload b,c)) :
    LiteralOpeningStages.readAt (typedRows parsed q tr) i decode = decode b.val := by
  simp only [LiteralOpeningStages.readAt, typedRows, List.getElem?_mapIdx,
    entry, Option.map_some, Option.bind_some, restore]
  rw [ite_eq_right (by omega : i ≠ 2)]
  by_cases h30 : i = 30
  · subst i
    simp only [ite_true, LiteralTranscript.valid, ite_true, LiteralTranscript.erase]
  · simp [h30, LiteralTranscript.valid, LiteralTranscript.erase,
      show i ≠ 0 by omega, show i ≠ 2 by omega, hi]

/-- The reached erased payload at each opening row is the stored row's bytes;
no reduction of the forty-row transcript is used. -/
theorem erased_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word)
    (wordV : LiteralTranscript.VWord) (pairs : Fin 6 → HonestCertificate.Pair)
    (parsed : Parsed) (i : Nat) (lo : 25 ≤ i) (hi : i < 33) :
    (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (transcript D E stored pub p root word1 word2 wordV
        (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) 40))).rounds[i]? =
      some (.payload (HonestStoredAlignment.rowTail parsed i),challenge pub i) := by
  simp only [AspisOneTx.take33, LiteralTranscript.erasePrefix,
    List.getElem?_take, ite_eq_left hi, List.getElem?_map]
  rw [entry D E stored pub p root word1 word2 wordV
    (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail parsed)) 40 i (by omega) (by omega)]
  rw [message, AspisR33.message_off33 D E stored _ i _ (by omega)]
  simp only [proof, dite_eq_right (by omega : ¬ i < 25), HonestCertificate.tail,
    dite_eq_right (by omega : ¬ (34 ≤ i ∧ i < 40)), Option.map_some]
  split <;> rfl

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (r0 : State) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)

abbrev parsed := result r0 p o c1 c2 v s n0 n1 n2 pairs
abbrev run := transcript D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire pub p r0 word1 word2 wordV
  (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs))) 40
abbrev rows := typedRows (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q
  (AspisOneTx.take33 (LiteralTranscript.erasePrefix
    (run D E r0 pub p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV)))

/-- A symbolic row-index helper, independently discharged by the full parser. -/
theorem readAt {A : Type} (decode : Bytes → Option A) (i : Nat) (lo : 25 ≤ i) (hi : i < 33) :
    LiteralOpeningStages.readAt
      (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) i decode =
        decode (rowBytes (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) i) := by
  have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
    pub p r0 word1 word2 wordV pairs (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) i lo hi
  have hr := readAt_restore decode (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q _ i lo hi _ _ he
  have hp := HonestStoredRun.stored_parse r0 o.row30.1 p o.row25 o.row26 o.row27
    (inactive o) (polynomials o) c1 c2 v s n0 n1 n2 pairs
  have hb := Messages.parsed_row_bounds _ _ hp i (by omega) hi
  change (rowBytes (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) i).length ≤ SelectedTranscriptParams.D at hb
  rw [HonestStoredAlignment.rowTail, Messages.bounded_exact _ hb] at hr
  exact hr

theorem at25 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 25 (CircleRecordCodec.decode 0) = some o.row25 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 25 (by omega) (by omega)]
  rw [HonestStoredOpening.row25]
  exact CircleRecordCodec.decode_encode _

theorem at26 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 26 (CircleRecordCodec.decode 1) = some o.row26 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 26 (by omega) (by omega)]
  rw [HonestStoredOpening.row26]
  exact CircleRecordCodec.decode_encode _

theorem at27 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 27 (OpeningRecordCodec.decode .gamma) = some o.row27 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 27 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).1]
  exact OpeningRecordCodec.decode_encode _

theorem at28 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 28 (OpeningRecordCodec.decode .kappa) = some o.row28 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 28 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.1]
  exact OpeningRecordCodec.decode_encode _

theorem at29 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 29 (OpeningRecordCodec.decode .first) = some o.row29 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 29 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.2.1]
  exact OpeningRecordCodec.decode_encode _

theorem at30 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 30 (OpeningRecordCodec.decode .second) = some o.row30 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 30 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.2.2.1]
  exact OpeningRecordCodec.decode_encode _

theorem at31 : LiteralOpeningStages.readAt
    (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) 31 (OpeningRecordCodec.decode .final) = some o.row31 := by
  rw [readAt D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV _ 31 (by omega) (by omega)]
  rw [(later_rows r0 p o c1 c2 v s n0 n1 n2 pairs).2.2.2.2]
  exact OpeningRecordCodec.decode_encode _

theorem readSecond :
    LiteralOpeningStages.readSecond
      (rows D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV) =
        some ⟨⟨⟨⟨o.row25,o.row26,o.row27⟩,o.row28⟩,o.row29⟩,o.row30⟩ := by
  unfold LiteralOpeningStages.readSecond LiteralOpeningStages.readFirst
    LiteralOpeningStages.readKappa LiteralOpeningStages.readGamma
  rw [at25 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at26 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at27 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at28 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at29 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rw [at30 D E r0 pub p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV]
  rfl

#print axioms readAt_restore
#print axioms erased_entry
#print axioms readAt
#print axioms at25
#print axioms at26
#print axioms at27
#print axioms at28
#print axioms at29
#print axioms at30
#print axioms at31
#print axioms readSecond
end AspisRefine.HonestRestoredOpening
