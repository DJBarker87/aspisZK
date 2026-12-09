import AspisHonestExistsW5

/-! W5b, part 2 (1 December 2026): the honest front and its run at an ARBITRARY oracle, and
`WireRows` for it.

The prover's rule for rows 0..32 is `baseRule semRule root c1 c2 openRule vRule`: rows 0..24 the
semantic rows of `semRule P` (row 0 the trace root and C1 word, row 2 the C2 word), rows 25..31
the opening records of `openRule P` (row 30 with the final word `vRule P`), row 32 the empty rho
record. `P` is always the prefix the prover has seen.

The front is built AFTER rows 0..32, from the records actually sent (stage 2 of
AspisHonestExistsW5): with `Pf := prefixOf [] H pub B` (rows 0..33 do not depend on the stored
bytes, `prefix_free`),

    sp  := semOf Pf semRule           -- row i's semantic record, at row i's prefix
    o   := oOf Pf openRule            -- row k's opening record, at row k's prefix
    pre := front root sp o c1v c2v v sl n0 n1 n2   (HonestStoredRun.preCertificate, root at
           bytes 16..48, the C2 root inside sp, the folded root o.row30.1)

`o` and `sp` are records of parameters `Pf` (not structures over different `prefixOf` values;
see the w5-12/w5-13 repair in RECORD-W5).

- `wire_front` (WireRows for the actual honest front, at every oracle): rows 1..24 by
  `HonestStoredAlignment.semantic_row` and `semantic_erasure`; row 0 by `physical`; rows 25..31
  because the opening records encode to the wire slices (`HonestStoredOpening.row25`, `row26`,
  `later_rows`); row 32 the empty frame (`rho_bytes`).
- `base_front`: all base-level facts of AspisHonestExistsW5 for this front, given the public's
  tag, its parse, and the row-31 event.
- `honestW5_front`: NON-VACUITY. For every oracle `H`, decoder/extractor, rules and opening
  region, off the row-31 refusal of the run, `HonestW5 x w H p q tr data q0` is inhabited.

The Merkle node regions `n0 n1 n2` and the opened leaves `c1v c2v v sl` are free here: neither
`arithmetic_complete` nor `HonestW5` reads them. Their authentication is AspisHonestMerkleW5.
Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFrontW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisR1.OraclePortCompactDraft SemanticCoefficientCodec MixedLeafEncoding FoldedLeafCodec
open AspisAcceptance (EW)
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5

/-- The empty rho record of row 32. -/
def rhoMsg : SelectedTranscriptParams.Message := OpeningRecordCodec.message (row := .rho) ()

theorem rho_bytes (p : Parsed) : rhoMsg.val = rowBytes p 32 := by
  unfold rowBytes
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
  simp only [rhoMsg, OpeningRecordCodec.message, OpeningRecordCodec.encode,
    OpeningRecordCodec.encodePayload, LengthFrameCodec.frame, framed, HonestCompactRows.le32_public]

/-- The prover's rule for rows 0..32, each row computed from the prefix it has seen. -/
def baseRule (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) : Step := fun i P =>
  if h : i < 25 then HonestSemanticReader.rowMessage (semRule P) root c1 c2 ⟨i, h⟩
  else if i = 25 then .payload (CircleRecordCodec.message (openRule P).row25)
  else if i = 26 then .payload (CircleRecordCodec.message (openRule P).row26)
  else if i = 27 then .payload (OpeningRecordCodec.message (openRule P).row27)
  else if i = 28 then .payload (OpeningRecordCodec.message (openRule P).row28)
  else if i = 29 then .payload (OpeningRecordCodec.message (openRule P).row29)
  else if i = 30 then .second (OpeningRecordCodec.message (openRule P).row30) (vRule P)
  else if i = 31 then .payload (OpeningRecordCodec.message (openRule P).row31)
  else .payload rhoMsg

/-- Row `k`'s opening record at row `k`'s prefix, for a prefix family `Pf`. -/
def oOf (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    SelectedOpeningData.Payloads :=
  ⟨(openRule (Pf 25)).row25, (openRule (Pf 26)).row26, (openRule (Pf 27)).row27,
    (openRule (Pf 28)).row28, (openRule (Pf 29)).row29, (openRule (Pf 30)).row30,
    (openRule (Pf 31)).row31⟩

/-- Row `i`'s semantic record at row `i`'s prefix. -/
def semOf (Pf : Nat → LiteralTranscript.Prefix)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) : SemanticPrefixCodec.Full :=
  fun i => semRule (Pf i.val) i

/-- The honest 55431-byte front of the records actually sent. -/
def front (root : State) (sp : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) : Bytes :=
  HonestStoredRun.preCertificate root o.row30.1 sp o.row25 o.row26 o.row27
    (HonestStoredOpening.inactive o) (HonestStoredOpening.polynomials o) c1v c2v v sl n0 n1 n2

/-- Its semantic rows as the parser returns them. -/
def semBytes (sp : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads) : List Bytes :=
  SemanticPrefixCodec.encodeFull sp ++
    [HonestCompactRows.header 25 ++ FixedWidthDecoder.encode encodeLow o.row25,
     HonestCompactRows.header 26 ++ FixedWidthDecoder.encode encodeLow o.row26]

section Rule
variable (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord) (P : LiteralTranscript.Prefix)

theorem base_sem (i : Nat) (h : i < 25) :
    baseRule semRule root c1 c2 openRule vRule i P =
      HonestSemanticReader.rowMessage (semRule P) root c1 c2 ⟨i, h⟩ := by
  unfold baseRule; rw [dif_pos h]

theorem base_0 : baseRule semRule root c1 c2 openRule vRule 0 P = .initial root c1 := by
  rw [base_sem semRule root c1 c2 openRule vRule P 0 (by omega)]
  simp [HonestSemanticReader.rowMessage, HonestSemanticReader.message]

theorem base_25 : baseRule semRule root c1 c2 openRule vRule 25 P =
    .payload (CircleRecordCodec.message (openRule P).row25) := by
  unfold baseRule; rw [dif_neg (by omega), if_pos rfl]

theorem base_26 : baseRule semRule root c1 c2 openRule vRule 26 P =
    .payload (CircleRecordCodec.message (openRule P).row26) := by
  unfold baseRule; rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]

theorem base_27 : baseRule semRule root c1 c2 openRule vRule 27 P =
    .payload (OpeningRecordCodec.message (openRule P).row27) := by
  unfold baseRule; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem base_28 : baseRule semRule root c1 c2 openRule vRule 28 P =
    .payload (OpeningRecordCodec.message (openRule P).row28) := by
  unfold baseRule
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem base_29 : baseRule semRule root c1 c2 openRule vRule 29 P =
    .payload (OpeningRecordCodec.message (openRule P).row29) := by
  unfold baseRule
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]

theorem base_30 : baseRule semRule root c1 c2 openRule vRule 30 P =
    .second (OpeningRecordCodec.message (openRule P).row30) (vRule P) := by
  unfold baseRule
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem base_31 : baseRule semRule root c1 c2 openRule vRule 31 P =
    .payload (OpeningRecordCodec.message (openRule P).row31) := by
  unfold baseRule
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem base_32 : baseRule semRule root c1 c2 openRule vRule 32 P = .payload rhoMsg := by
  unfold baseRule
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end Rule

theorem oOf_row25 (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    (oOf Pf openRule).row25 = (openRule (Pf 25)).row25 := rfl
theorem oOf_row26 (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    (oOf Pf openRule).row26 = (openRule (Pf 26)).row26 := rfl
theorem oOf_row27 (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    (oOf Pf openRule).row27 = (openRule (Pf 27)).row27 := rfl
theorem oOf_row28 (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    (oOf Pf openRule).row28 = (openRule (Pf 28)).row28 := rfl
theorem oOf_row29 (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    (oOf Pf openRule).row29 = (openRule (Pf 29)).row29 := rfl
theorem oOf_row30 (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    (oOf Pf openRule).row30 = (openRule (Pf 30)).row30 := rfl
theorem oOf_row31 (Pf : Nat → LiteralTranscript.Prefix)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads) :
    (oOf Pf openRule).row31 = (openRule (Pf 31)).row31 := rfl

section Run
variable (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (c1v : Nat → C1) (c2v : Nat → C2) (v : Nat → Folded) (sl : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)

/-- The rule, its prefix family, the records sent, the front and its semantic rows. -/
abbrev Pf : Nat → LiteralTranscript.Prefix := prefixOf [] H pub (baseRule semRule root c1 c2 openRule vRule)
abbrev oH : SelectedOpeningData.Payloads := oOf (Pf semRule root c1 c2 openRule vRule H pub) openRule
abbrev spH : SemanticPrefixCodec.Full := semOf (Pf semRule root c1 c2 openRule vRule H pub) semRule
abbrev preH : Bytes :=
  front root (spH semRule root c1 c2 openRule vRule H pub) (oH semRule root c1 c2 openRule vRule H pub)
    c1v c2v v sl n0 n1 n2
abbrev semH : List Bytes :=
  semBytes (spH semRule root c1 c2 openRule vRule H pub) (oH semRule root c1 c2 openRule vRule H pub)

/-- The front with the zero certificate is the existing honest parsed result of the records. -/
theorem parsed_eq :
    (⟨S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2),
      semH semRule root c1 c2 openRule vRule H pub⟩ : Parsed) =
      HonestStoredOpening.result root (spH semRule root c1 c2 openRule vRule H pub)
        (oH semRule root c1 c2 openRule vRule H pub) c1v c2v v sl n0 n1 n2 c0 := rfl

/-- Messages below row 33 at the front are the rule at the stored-free prefix. -/
theorem msg_front (k : Nat) (hk : k < 33) :
    msgAt (S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2)) H pub
        (baseRule semRule root c1 c2 openRule vRule) k =
      baseRule semRule root c1 c2 openRule vRule k (Pf semRule root c1 c2 openRule vRule H pub k) := by
  rw [msgAt_off33 _ H pub _ k (by omega), prefix_free _ [] H pub _ k (by omega)]

/-- WIREROWS for the actual honest front, at every oracle. -/
theorem wire_front (htag : pub.tag = 2)
    (hpub : ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x) :
    WireRows H pub (S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2))
      (baseRule semRule root c1 c2 openRule vRule)
      ⟨S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2),
        semH semRule root c1 c2 openRule vRule H pub⟩ := by
  rw [parsed_eq]
  have phys := HonestStoredAlignment.physical root (oH semRule root c1 c2 openRule vRule H pub).row30.1
    (spH semRule root c1 c2 openRule vRule H pub)
    (oH semRule root c1 c2 openRule vRule H pub).row25 (oH semRule root c1 c2 openRule vRule H pub).row26
    (oH semRule root c1 c2 openRule vRule H pub).row27
    (HonestStoredOpening.inactive (oH semRule root c1 c2 openRule vRule H pub))
    (HonestStoredOpening.polynomials (oH semRule root c1 c2 openRule vRule H pub)) c1v c2v v sl n0 n1 n2 c0
  have later := HonestStoredOpening.later_rows root (spH semRule root c1 c2 openRule vRule H pub)
    (oH semRule root c1 c2 openRule vRule H pub) c1v c2v v sl n0 n1 n2 c0
  refine ⟨?_, hpub, ?_, ?_⟩
  · rw [htag]
    show 2 = (HonestStoredRun.stored root _ _ _ _ _ _ _ c1v c2v v sl n0 n1 n2 c0)[8]?.getD 0
    rw [phys.2]
    rfl
  · refine ⟨root, c1, ?_, phys.1.symm⟩
    rw [msg_front semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2 0 (by omega)]
    exact base_0 semRule root c1 c2 openRule vRule _
  · intro row lo hi
    by_cases h25 : row < 25
    · refine ⟨HonestSemanticReader.rowBytes ⟨row, h25⟩
          (semRule (Pf semRule root c1 c2 openRule vRule H pub row) ⟨row, h25⟩), ?_, ?_⟩
      · rw [msg_front semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2 row hi,
          base_sem semRule root c1 c2 openRule vRule _ row h25]
        exact HonestStoredAlignment.semantic_erasure _ root c1 c2 ⟨row, h25⟩ (Nat.ne_of_gt lo)
      · exact (HonestStoredAlignment.semantic_row root (oH semRule root c1 c2 openRule vRule H pub).row30.1
          (spH semRule root c1 c2 openRule vRule H pub)
          (oH semRule root c1 c2 openRule vRule H pub).row25 (oH semRule root c1 c2 openRule vRule H pub).row26
          (oH semRule root c1 c2 openRule vRule H pub).row27
          (HonestStoredOpening.inactive (oH semRule root c1 c2 openRule vRule H pub))
          (HonestStoredOpening.polynomials (oH semRule root c1 c2 openRule vRule H pub))
          c1v c2v v sl n0 n1 n2 c0 ⟨row, h25⟩).symm
    · have hm := msg_front semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2 row hi
      have hr : row = 25 ∨ row = 26 ∨ row = 27 ∨ row = 28 ∨ row = 29 ∨ row = 30 ∨ row = 31 ∨
          row = 32 := by omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [base_25, ← oOf_row25 (Pf semRule root c1 c2 openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl,
          (HonestStoredOpening.row25 root _ _ c1v c2v v sl n0 n1 n2 c0).symm⟩
      · rw [base_26, ← oOf_row26 (Pf semRule root c1 c2 openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl,
          (HonestStoredOpening.row26 root _ _ c1v c2v v sl n0 n1 n2 c0).symm⟩
      · rw [base_27, ← oOf_row27 (Pf semRule root c1 c2 openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.1.symm⟩
      · rw [base_28, ← oOf_row28 (Pf semRule root c1 c2 openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.1.symm⟩
      · rw [base_29, ← oOf_row29 (Pf semRule root c1 c2 openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.2.1.symm⟩
      · rw [base_30, ← oOf_row30 (Pf semRule root c1 c2 openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.2.2.1.symm⟩
      · rw [base_31, ← oOf_row31 (Pf semRule root c1 c2 openRule vRule H pub) openRule] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, later.2.2.2.2.symm⟩
      · rw [base_32] at hm
        exact ⟨_, (congrArg LiteralTranscript.erase hm).trans rfl, rho_bytes _⟩

/-- OPENROWS of the base run at the front: the records sent are `oH`. -/
theorem open_front :
    OpenRows (S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2)) H pub
      (baseRule semRule root c1 c2 openRule vRule) (oH semRule root c1 c2 openRule vRule H pub) vRule := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefix_free _ [] H pub _ 25 (by omega), base_25, oOf_row25]
  · rw [prefix_free _ [] H pub _ 26 (by omega), base_26, oOf_row26]
  · rw [prefix_free _ [] H pub _ 27 (by omega), base_27, oOf_row27]
  · rw [prefix_free _ [] H pub _ 28 (by omega), base_28, oOf_row28]
  · rw [prefix_free _ [] H pub _ 29 (by omega), base_29, oOf_row29]
  · rw [prefix_free _ [] H pub _ 30 (by omega), base_30, oOf_row30]
  · rw [prefix_free _ [] H pub _ 31 (by omega), base_31, oOf_row31]

theorem sem_front :
    SemRows (S0 (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2)) H pub
      (baseRule semRule root c1 c2 openRule vRule) semRule root c1 c2 := by
  unfold SemRows
  intro i
  rw [base_sem semRule root c1 c2 openRule vRule _ i.val i.isLt]

/-- All base-level facts for the honest front, at every oracle, off the row-31 event. -/
theorem base_front (x : R0P.Public SemanticPublicWire.M31) (htag : pub.tag = 2)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hok : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub (baseRule semRule root c1 c2 openRule vRule) 31).1) :
    BaseFacts (preH semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2)
      (semH semRule root c1 c2 openRule vRule H pub) pub (baseRule semRule root c1 c2 openRule vRule)
      semRule root c1 c2 (oH semRule root c1 c2 openRule vRule H pub) vRule rhoMsg H x where
  pre_len := HonestStoredRun.preCertificate_length ..
  parse := honest_parse root (oH semRule root c1 c2 openRule vRule H pub).row30.1
    (spH semRule root c1 c2 openRule vRule H pub)
    (oH semRule root c1 c2 openRule vRule H pub).row25 (oH semRule root c1 c2 openRule vRule H pub).row26
    (oH semRule root c1 c2 openRule vRule H pub).row27
    (HonestStoredOpening.inactive (oH semRule root c1 c2 openRule vRule H pub))
    (HonestStoredOpening.polynomials (oH semRule root c1 c2 openRule vRule H pub)) c1v c2v v sl n0 n1 n2
  pub_parse := hpub
  sem_rows := sem_front semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2
  open_rows := open_front semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2
  row32 := base_32 ..
  not_refused := by
    rw [chal_base _ [] H pub (baseRule semRule root c1 c2 openRule vRule)
      (baseRule semRule root c1 c2 openRule vRule) (fun _ _ _ => rfl) 31 (by omega)]
    exact hok
  wire := wire_front semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2 htag ⟨x, hpub⟩

include c1v c2v v sl n0 n1 n2 in
/-- NON-VACUITY of `HonestW5` at every oracle `H`: for any decoder/extractor, rules and opening
region, off the counted row-31 event of the run, the relation is inhabited. -/
theorem honestW5_front (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (q0 : Fin 1024 → EW)
    (htag : pub.tag = 2) (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hok : ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub (baseRule semRule root c1 c2 openRule vRule) 31).1) :
    ∃ p q tr data, HonestW5 x w H p q tr data q0 :=
  honestW5_of_base D E _ _ pub _ semRule root c1 c2 _ vRule rhoMsg H x
    (base_front semRule root c1 c2 openRule vRule H pub c1v c2v v sl n0 n1 n2 x htag hpub hok) w q0

end Run

#print axioms rho_bytes
#print axioms base_sem
#print axioms base_0
#print axioms base_25
#print axioms base_30
#print axioms base_32
#print axioms oOf_row25
#print axioms parsed_eq
#print axioms msg_front
#print axioms wire_front
#print axioms open_front
#print axioms sem_front
#print axioms base_front
#print axioms honestW5_front
end AspisRefine.HonestFrontW5
