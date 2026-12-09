import AspisHonestSemanticReadW5

/-! W5, part 5 (1 December 2026): the opening rows 25..31 and the whole of A_read at an
ARBITRARY oracle.

The honest prover (Rust `prove_from_semantics`) writes rows 25..31 after the replies of the rows
before them: the two circle records (rows 25, 26), the gamma, kappa and first opening records
(27..29), the second record with the attached final word (row 30) and the final record (row 31).
`o` is the record set actually sent (each field computed by the prover at its own row's prefix;
the instance supplies it as an explicit `Payloads.mk` of those values), `vRule P` the final word it
attaches at row 30; `OpenRows` says that rows 25..31 of the message rule are those messages (one
field per row). `o` is a parameter rather than a definition over `prefixOf`: a definition whose
fields sit at different prefixes made the elaborator and kernel compare `prefixOf 25` with
`prefixOf 26` by unfolding (attempts w5-12, w5-13; see RECORD-W5).

- `readAt_payload`, `readAt_second`: generic readback of a payload row and of the second row on
  the typed honest rows.
- `at25` .. `at31`, `readSecond`, `vAt`: the per-row readers return the fields of `o`; `vAt` returns the
  final word restored from the parsed wire (`(words p q).final`), not the prover's `vRule`
  (the modelling point of RECORD-W5).
- `ordinary_open`: rows 25 and 27..30 get ordinary replies, read back by `ordinaryAt`.
- `read_any`: A_READ. `LiteralMatchingData.read` of the first 33 typed rows returns
  `SelectedOpeningData.data o view.word (words p q).final view.functionals view.baseFunctional`
  at the actual replies of rows 27..30, with `view = viewAt (words p q) semPairs .. z25 z26` at the
  actual replies of rows 25 and 26. No challenge value, query vector or oracle is fixed.
Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningReadW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
attribute [local instance] Classical.propDecidable

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)
    (o : SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)

/-- The prover's opening rows, each computed at its own prefix: rows 25, 26 the circle records,
27..29 the gamma, kappa and first records, 30 the second record with the attached final word,
31 the final record. -/
structure OpenRows : Prop where
  r25 : step 25 (prefixOf stored H pub step 25) = .payload (CircleRecordCodec.message o.row25)
  r26 : step 26 (prefixOf stored H pub step 26) = .payload (CircleRecordCodec.message o.row26)
  r27 : step 27 (prefixOf stored H pub step 27) = .payload (OpeningRecordCodec.message o.row27)
  r28 : step 28 (prefixOf stored H pub step 28) = .payload (OpeningRecordCodec.message o.row28)
  r29 : step 29 (prefixOf stored H pub step 29) = .payload (OpeningRecordCodec.message o.row29)
  r30 : step 30 (prefixOf stored H pub step 30) =
    .second (OpeningRecordCodec.message o.row30) (vRule (prefixOf stored H pub step 30))
  r31 : step 31 (prefixOf stored H pub step 31) = .payload (OpeningRecordCodec.message o.row31)

/-! ### Generic readback on the typed honest rows -/

theorem readAt_payload {A : Type} (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (n k : Nat) (hk : k < n) (hk33 : k < 33) (h2 : k ≠ 2) (h30 : k ≠ 30)
    (b : SelectedTranscriptParams.Message) (hv : LiteralTranscript.valid k (.payload b))
    (hm : msgAt stored H pub step k = .payload b) (dec : Bytes → Option A) :
    LiteralOpeningStages.readAt
      ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33)
      k dec = dec b.val := by
  unfold LiteralOpeningStages.readAt
  rw [typed_entry p q _ k hk33 _ _ (erased_entry D E stored H pub step n k hk), hm]
  have hr : OraclePortStoredDecisionDraftC4.restore (OraclePortStoredDecisionDraftC4.words p q) k
      (LiteralTranscript.erase (.payload b)) = .payload b := by
    simp only [LiteralTranscript.erase, OraclePortStoredDecisionDraftC4.restore, if_neg h2,
      if_neg h30]
  rw [hr]
  simp only [Option.bind_some]
  rw [if_pos hv]
  rfl

theorem restore30 (w : CanonicalCutEnrichedTranscript.Words) (b : SelectedTranscriptParams.Message) :
    OraclePortStoredDecisionDraftC4.restore w 30 (.payload b) = .second b w.final := by
  simp [OraclePortStoredDecisionDraftC4.restore]

theorem typed30 (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat)
    (hn : 33 ≤ n) (b : SelectedTranscriptParams.Message) (v : LiteralTranscript.VWord)
    (hm : msgAt stored H pub step 30 = .second b v) :
    ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33)[30]? =
      some (.second b (OraclePortStoredDecisionDraftC4.words p q).final,
        chalAt stored H pub step 30) := by
  rw [typed_entry p q _ 30 (by omega) _ _ (erased_entry D E stored H pub step n 30 (by omega)), hm]
  change some (OraclePortStoredDecisionDraftC4.restore _ 30 (.payload b), _) = _
  rw [restore30]

theorem readAt_second {A : Type} (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (n : Nat) (hn : 33 ≤ n) (b : SelectedTranscriptParams.Message) (v : LiteralTranscript.VWord)
    (hm : msgAt stored H pub step 30 = .second b v) (dec : Bytes → Option A) :
    LiteralOpeningStages.readAt
      ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33)
      30 dec = dec b.val := by
  unfold LiteralOpeningStages.readAt
  rw [typed30 D E stored H pub step p q n hn b v hm]
  simp only [Option.bind_some]
  rw [if_pos (show LiteralTranscript.valid 30 (.second b (OraclePortStoredDecisionDraftC4.words p q).final) by
    simp [LiteralTranscript.valid])]
  rfl

/-- The V word read at row 30 is the final word restored from the parsed wire. -/
theorem vAt_read (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (n : Nat) (hn : 33 ≤ n) (b : SelectedTranscriptParams.Message) (v : LiteralTranscript.VWord)
    (hm : msgAt stored H pub step 30 = .second b v) :
    LiteralTranscript.vAt
      ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) =
      some (OraclePortStoredDecisionDraftC4.words p q).final := by
  unfold LiteralTranscript.vAt
  rw [typed30 D E stored H pub step p q n hn b v hm]
  rfl

/-- An ordinary reply at a row whose message erases to a payload, read back by `ordinaryAt`. -/
theorem ordinaryAt_read (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (n k : Nat) (hk : k < n) (hk33 : k < 33) (h0 : k ≠ 0) (h26 : k ≠ 26) (h31 : k ≠ 31)
    (b : SelectedTranscriptParams.Message)
    (hb : LiteralTranscript.erase (msgAt stored H pub step k) = .payload b) :
    chalAt stored H pub step k =
        (TranscriptView.Value.ordinary (chalVal (chalAt stored H pub step k)),
          (chalAt stored H pub step k).2) ∧
      LiteralChallengeRead.ordinaryAt
        ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33)
        k = some (chalVal (chalAt stored H pub step k)) := by
  obtain ⟨v, s, hv⟩ := ordinary_row H k h0 h26 h31 (prefixOf stored H pub step k)
    (msgAt stored H pub step k) b hb
  have hv' : chalAt stored H pub step k = (TranscriptView.Value.ordinary v, s) := hv
  refine ⟨by rw [hv']; rfl, ?_⟩
  unfold LiteralChallengeRead.ordinaryAt
  rw [typed_entry p q _ k hk33 _ _ (erased_entry D E stored H pub step n k hk), hv']
  rfl

/-! ### The honest opening rows -/

section Rows
variable (ho : OpenRows stored H pub step o vRule)
include ho

theorem msg25 : msgAt stored H pub step 25 =
    .payload (CircleRecordCodec.message o.row25) := by
  rw [msgAt_off33 stored H pub step 25 (by omega)]; exact ho.r25

theorem msg26 : msgAt stored H pub step 26 =
    .payload (CircleRecordCodec.message o.row26) := by
  rw [msgAt_off33 stored H pub step 26 (by omega)]; exact ho.r26

theorem msg27 : msgAt stored H pub step 27 =
    .payload (OpeningRecordCodec.message o.row27) := by
  rw [msgAt_off33 stored H pub step 27 (by omega)]; exact ho.r27

theorem msg28 : msgAt stored H pub step 28 =
    .payload (OpeningRecordCodec.message o.row28) := by
  rw [msgAt_off33 stored H pub step 28 (by omega)]; exact ho.r28

theorem msg29 : msgAt stored H pub step 29 =
    .payload (OpeningRecordCodec.message o.row29) := by
  rw [msgAt_off33 stored H pub step 29 (by omega)]; exact ho.r29

theorem msg30 : msgAt stored H pub step 30 =
    .second (OpeningRecordCodec.message o.row30)
      (vRule (prefixOf stored H pub step 30)) := by
  rw [msgAt_off33 stored H pub step 30 (by omega)]; exact ho.r30

theorem msg31 : msgAt stored H pub step 31 =
    .payload (OpeningRecordCodec.message o.row31) := by
  rw [msgAt_off33 stored H pub step 31 (by omega)]; exact ho.r31

variable (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat) (hn : 33 ≤ n)
include hn

theorem at25 : LiteralOpeningStages.readAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 25 (CircleRecordCodec.decode 0) =
    some o.row25 := by
  rw [readAt_payload D E stored H pub step p q n 25 (by omega) (by omega) (by omega) (by omega) _
    (by simp [LiteralTranscript.valid]) (msg25 stored H pub step o vRule ho)]
  exact CircleRecordCodec.decode_encode _

theorem at26 : LiteralOpeningStages.readAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 26 (CircleRecordCodec.decode 1) =
    some o.row26 := by
  rw [readAt_payload D E stored H pub step p q n 26 (by omega) (by omega) (by omega) (by omega) _
    (by simp [LiteralTranscript.valid]) (msg26 stored H pub step o vRule ho)]
  exact CircleRecordCodec.decode_encode _

theorem at27 : LiteralOpeningStages.readAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 27 (OpeningRecordCodec.decode .gamma) =
    some o.row27 := by
  rw [readAt_payload D E stored H pub step p q n 27 (by omega) (by omega) (by omega) (by omega) _
    (by simp [LiteralTranscript.valid]) (msg27 stored H pub step o vRule ho)]
  exact OpeningRecordCodec.decode_encode _

theorem at28 : LiteralOpeningStages.readAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 28 (OpeningRecordCodec.decode .kappa) =
    some o.row28 := by
  rw [readAt_payload D E stored H pub step p q n 28 (by omega) (by omega) (by omega) (by omega) _
    (by simp [LiteralTranscript.valid]) (msg28 stored H pub step o vRule ho)]
  exact OpeningRecordCodec.decode_encode _

theorem at29 : LiteralOpeningStages.readAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 29 (OpeningRecordCodec.decode .first) =
    some o.row29 := by
  rw [readAt_payload D E stored H pub step p q n 29 (by omega) (by omega) (by omega) (by omega) _
    (by simp [LiteralTranscript.valid]) (msg29 stored H pub step o vRule ho)]
  exact OpeningRecordCodec.decode_encode _

theorem at30 : LiteralOpeningStages.readAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 30 (OpeningRecordCodec.decode .second) =
    some o.row30 := by
  rw [readAt_second D E stored H pub step p q n hn _ _ (msg30 stored H pub step o vRule ho)]
  exact OpeningRecordCodec.decode_encode _

theorem at31 : LiteralOpeningStages.readAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) 31 (OpeningRecordCodec.decode .final) =
    some o.row31 := by
  rw [readAt_payload D E stored H pub step p q n 31 (by omega) (by omega) (by omega) (by omega) _
    (by simp [LiteralTranscript.valid]) (msg31 stored H pub step o vRule ho)]
  exact OpeningRecordCodec.decode_encode _

theorem readSecond : LiteralOpeningStages.readSecond ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) =
    some ⟨⟨⟨⟨o.row25, o.row26,
      o.row27⟩, o.row28⟩,
      o.row29⟩, o.row30⟩ := by
  unfold LiteralOpeningStages.readSecond LiteralOpeningStages.readFirst
    LiteralOpeningStages.readKappa LiteralOpeningStages.readGamma
  rw [at25 D E stored H pub step o vRule ho p q n hn,
    at26 D E stored H pub step o vRule ho p q n hn,
    at27 D E stored H pub step o vRule ho p q n hn,
    at28 D E stored H pub step o vRule ho p q n hn,
    at29 D E stored H pub step o vRule ho p q n hn,
    at30 D E stored H pub step o vRule ho p q n hn]
  rfl

theorem vAt : LiteralTranscript.vAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) = some (OraclePortStoredDecisionDraftC4.words p q).final :=
  vAt_read D E stored H pub step p q n hn _ _ (msg30 stored H pub step o vRule ho)

/-- Rows 25 and 27..30 get ordinary replies at every oracle, read back by `ordinaryAt`. -/
theorem ordinary_open (k : Nat) (hk : k = 25 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30) :
    chalAt stored H pub step k =
        (TranscriptView.Value.ordinary (chalVal (chalAt stored H pub step k)),
          (chalAt stored H pub step k).2) ∧
      LiteralChallengeRead.ordinaryAt ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) k = some (chalVal (chalAt stored H pub step k)) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact ordinaryAt_read D E stored H pub step p q n 25 (by omega) (by omega) (by omega)
      (by omega) (by omega) _ (by rw [msg25 stored H pub step o vRule ho]; rfl)
  · exact ordinaryAt_read D E stored H pub step p q n 27 (by omega) (by omega) (by omega)
      (by omega) (by omega) _ (by rw [msg27 stored H pub step o vRule ho]; rfl)
  · exact ordinaryAt_read D E stored H pub step p q n 28 (by omega) (by omega) (by omega)
      (by omega) (by omega) _ (by rw [msg28 stored H pub step o vRule ho]; rfl)
  · exact ordinaryAt_read D E stored H pub step p q n 29 (by omega) (by omega) (by omega)
      (by omega) (by omega) _ (by rw [msg29 stored H pub step o vRule ho]; rfl)
  · exact ordinaryAt_read D E stored H pub step p q n 30 (by omega) (by omega) (by omega)
      (by omega) (by omega) _ (by rw [msg30 stored H pub step o vRule ho]; rfl)

end Rows

/-! ### A_read at every oracle -/

/-- The value of the reply at row `k` of the honest transcript. -/
abbrev g (k : Nat) : AspisWideTower.WideExact := chalVal (chalAt stored H pub step k)

variable (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)

theorem semPairs_length (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) :
    (semPairs stored H pub step semRule p q).length = 25 := by
  simp only [semPairs, SemanticPayloadView.pairs, List.length_ofFn]

/-- The common opening view of the honest run at its actual replies of rows 25 and 26. -/
abbrev viewOf (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) :
    LiteralOpeningView.View :=
  viewAt (OraclePortStoredDecisionDraftC4.words p q) (semPairs stored H pub step semRule p q)
    (semPairs_length stored H pub step semRule p q) (g stored H pub step 25) (g stored H pub step 26)

/-- The matching data the honest run is read to: the opening records actually sent, the words
restored from the parsed wire, the actual replies of rows 25..30. -/
abbrev dataOf (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) :
    MatchingSupport.Data AspisWideTower.WideExact :=
  SelectedOpeningData.data o
    (viewOf stored H pub step semRule p q).word (OraclePortStoredDecisionDraftC4.words p q).final
    (viewOf stored H pub step semRule p q).functionals
    (viewOf stored H pub step semRule p q).baseFunctional
    (g stored H pub step 27) (g stored H pub step 28) (g stored H pub step 29) (g stored H pub step 30)

/-- A_READ at every oracle: the matching-data reader of the first 33 typed honest rows succeeds
and returns `dataOf`. -/
theorem read_any (hs : SemRows stored H pub step semRule root c1 c2)
    (ho : OpenRows stored H pub step o vRule)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n : Nat) (hn : 33 ≤ n) :
    LiteralMatchingData.read
        ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) =
      some (dataOf stored H pub step o semRule p q) := by
  have hb26 : step 26 (prefixOf stored H pub step 26) =
      .payload (CircleRecordCodec.message o.row26) := ho.r26
  have hb25 : step 25 (prefixOf stored H pub step 25) =
      .payload (CircleRecordCodec.message o.row25) := ho.r25
  obtain ⟨z0, z1, hlen, hopen, h25, h26⟩ :=
    opening_read D E stored H pub step semRule root c1 c2 hs p q n hn _ _ hb25 hb26
  have e0 : g stored H pub step 25 = z0 := by
    show chalVal (chalAt stored H pub step 25) = z0
    rw [h25]; rfl
  have e1 : g stored H pub step 26 = z1 := by
    show chalVal (chalAt stored H pub step 26) = z1
    rw [h26]; rfl
  subst e0 e1
  have hopen' : LiteralOpeningView.read
      ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33) =
      some (viewOf stored H pub step semRule p q) := hopen
  exact HonestReaderAssembly.matching _ (viewOf stored H pub step semRule p q)
    o (OraclePortStoredDecisionDraftC4.words p q).final
    (g stored H pub step 27) (g stored H pub step 28) (g stored H pub step 29) (g stored H pub step 30)
    hopen'
    (readSecond D E stored H pub step o vRule ho p q n hn)
    (at31 D E stored H pub step o vRule ho p q n hn)
    (vAt D E stored H pub step o vRule ho p q n hn)
    (ordinary_open D E stored H pub step o vRule ho p q n hn 27 (by omega)).2
    (ordinary_open D E stored H pub step o vRule ho p q n hn 28 (by omega)).2
    (ordinary_open D E stored H pub step o vRule ho p q n hn 29 (by omega)).2
    (ordinary_open D E stored H pub step o vRule ho p q n hn 30 (by omega)).2

#print axioms readAt_payload
#print axioms restore30
#print axioms typed30
#print axioms readAt_second
#print axioms vAt_read
#print axioms ordinaryAt_read
#print axioms msg25
#print axioms msg30
#print axioms msg31
#print axioms at25
#print axioms at26
#print axioms at27
#print axioms at28
#print axioms at29
#print axioms at30
#print axioms at31
#print axioms readSecond
#print axioms vAt
#print axioms ordinary_open
#print axioms semPairs_length
#print axioms read_any
end AspisRefine.HonestOpeningReadW5
