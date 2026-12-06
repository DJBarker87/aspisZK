import AspisBlitzRustAllocTail

/-! Wave 17 (allocation): Semantic converse, `verify_hooked_converse_off_alloc`, and
allocation-free `converseOffFilter3_circle` / `rust_model_verdict_eq_off_filter3`.
Because `callerFilter3 c = false` implies `AllocOK c` (`VerifierSevenAllocsOK`), the
converse off `callerFilter3` requires NO allocation-success hypothesis at all. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustAlloc
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.SemanticTranscript AspisRefine.Messages
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisBlitzRustConv AspisBlitzRustConvW4 AspisBlitzRustConvW5 AspisBlitzRustConvW6
open AspisBlitzRustConvW12 AspisBlitzRustConvW13 AspisBlitzRustConvW14 AspisBlitzRustConvW15
open AspisBlitzRustFinal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp
  R0P.Mask.terminalZ R0P.Mask.maskClaimsR0 R0P.SemSource.terminalValue
  R0P.Mask.maskValue semanticPublic absQM31

def SemanticVerifyUnobservedConverseOffAlloc (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) : Prop :=
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
  AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  AspisContracts.TrustedStd.rangeClone →
  VerifierSevenAllocsOK →
  ProposedClaimsBoxArray3Success →
  ∀ (H : Bytes → State) (pub : Join.Public) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (parsed : Parsed) (source : verifier.View × r1_wire.Prefix)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs),
    PublicPre pub →
    (∀ sp, r0.Public.semantic pub = .ok sp → TransitionConsistent sp) →
    Semantic.absPublic pub = .ok (some mpub) →
    AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
    Parser.packedBufferedParsePath proof source →
    Parser.abstractPackedParsed proof source = parsed →
    let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) →
    queries (AspisOneTx.take33 tr) = some q →
    OraclePortStoredDecisionDraftC4.input parsed q (AspisOneTx.take33 tr) = some i →
    AspisOneTx.verifyS (typedRows parsed q tr) i = true →
    ¬ CirclePointsCoincideAt H pub source.2 →
    ∃ sem, r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem)

private theorem view_semantic_row_eq
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (mpub : Semantic.ModelPublic) (proof : Slice U8) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q) = some view)
    (k : Nat) (hk0 : 0 < k) (hk : k < 25) :
    (view.semantic.map Prod.snd).getD k 0 =
      R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed k) := by
  have sv := (opening_view_values _ view hview).1
  have hb := parsed_row_bounds _ _ hp
  have challenge := readRows_challenge D X mpub (codecModelBytes proof) parsed H q hb
  have hc := challenge k hk0 (by omega)
  rw [SelectedChallengeMap.semantic_row _ (by omega)] at hc
  have hc' : LiteralChallengeRead.ordinaryAt
      ((readRows D X mpub (codecModelBytes proof) parsed H q).take 25) k =
      some (R0P.SemSource.semChal (causalBlock H mpub (codecModelBytes proof) parsed k)) := by
    simpa only [LiteralChallengeRead.ordinaryAt, List.getElem?_take,
      ite_eq_left hk] using hc
  exact semantic_read_challenge 0 _ _ sv k _ hc'

theorem semanticVerifyUnobservedConverseOff_alloc
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) :
    SemanticVerifyUnobservedConverseOffAlloc D X := by
  intro ContractNe ContractMap ContractUnwrap ContractReserve ContractClone hAlloc box3
    H pub mpub proof parsed source q i hpre hcons hpub hp hbuf habs tr
    hguard hq hi hverifyS hncoinc
  have hp' : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (prefixParsed (codecModelBytes proof) source.2) := by
    change AspisOneTx.parseSummed (codecModelBytes proof) =
      some (Parser.abstractPackedParsed proof source)
    rw [habs]; exact hp
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp hbuf
  have root := Parser.packed_parse_path_root ContractNe proof source path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩ := path
  have hroot : FinalRows.stateOfBytes source.2.c1_root = rootState (codecModelBytes proof) := by
    apply root_state_of_bytes
    exact root
  -- Unpack verifyS & readers
  have hread : LiteralMatchingData.read ((typedRows parsed q tr).take 33) = some i.data := by
    unfold AspisOneTx.verifyS at hverifyS
    cases hr : LiteralMatchingData.read ((typedRows parsed q tr).take 33) with
    | none => rw [hr] at hverifyS; simp at hverifyS
    | some d =>
      rw [hr] at hverifyS
      simp only [decide_eq_true_eq] at hverifyS
      rw [hverifyS.1]
  obtain ⟨view, p_op, hview0, hp25, hp26, _, _, _, _, _, dY, _, _, _⟩ :=
    matching_relation_payloads _ i.data hread
  have hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q) = some view := by
    unfold readRows; exact hview0
  obtain ⟨_, hend⟩ := verifyS_unpack parsed q _ i hread hverifyS
  -- Public transcript
  have hpub_tr := public_transcript_value H pub mpub source.2.c1_root hpub
  set initial : T := ⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
    (FinalRows.stateOfBytes source.2.c1_root))), (), 0#u8⟩
  have hinit_state : FinalRows.stateOfBytes initial.state =
      H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))) := by
    simp only [initial, FinalRows.state_roundtrip, hroot]
  -- Begin (rows 0..14)
  obtain ⟨challenges, t15, hbegin⟩ := semantic_begin_converse H source.2 initial rfl
    (fun row hrow => ⟨⟨row, recordAt source.2 row⟩,
      validated_record_converse source.2 row (by omega)⟩)
  have ht15_fold : t15 = beginRows.foldl (prefixStep H source.2) initial :=
    begin_success H source.2 initial t15 challenges hbegin
  have ht15_row : t15.next_row = 15#u8 := by
    rw [ht15_fold]
    exact begin_next_row H source.2 initial rfl
  obtain ⟨clambda, cchi, ctheta, czc, cmu, ceta⟩ :=
    begin_challenge_canonical H source.2 initial t15 challenges hbegin
  have hcv_raw := begin_challenge_record_values H source.2 initial t15 challenges hbegin
  have cv : ∀ j : Fin 15, Semantic.maskEmbed (absQM31 (beginChallengeAt challenges j)) =
      (view.semantic.map Prod.snd).getD j.val 0 := by
    intro j
    have hj := (hcv_raw j).2
    rw [hinit_state] at hj
    by_cases h0 : j.val = 0
    · have rz := parsed_zero _ _ hp'
      simp only [prefixParsed] at rz
      have ez : recordChallenge H source.2 0
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof)))) =
          (step H (H (RawTranscriptFrameBytes.rowZero
            (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))))))).1 := by
        simp only [recordChallenge, recordState, rz]; rfl
      have sv := (opening_view_values _ view hview).1
      have hb := parsed_row_bounds _ _ hp
      have hc := readRows_zero_challenge D X mpub (codecModelBytes proof) parsed H q hb
      rw [SelectedChallengeMap.semantic_row _ (by omega)] at hc
      have hc' : LiteralChallengeRead.ordinaryAt
          ((readRows D X mpub (codecModelBytes proof) parsed H q).take 25) 0 =
          some (R0P.SemSource.semChal (step H (H (RawTranscriptFrameBytes.rowZero
            (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState (codecModelBytes proof))))))).1) := by
        simpa only [LiteralChallengeRead.ordinaryAt, List.getElem?_take,
          if_pos (by omega : 0 < 25), if_pos (by omega : 0 < 33)] using hc
      have vv := semantic_read_challenge 0 _ _ sv 0 _ hc'
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext h0
      subst hj0
      simp only [show (0 : Fin 15).val = 0 from rfl] at hj ⊢
      rw [hj, ez]
      exact vv.symm
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
      rw [recordChallenge_causal H mpub (codecModelBytes proof) source.2 hp' j.val hpos (by omega)] at hj
      rw [view_semantic_row_eq D X mpub proof parsed H q hp view hview j.val hpos (by have := j.isLt; omega)]
      rw [← habs]
      exact congrArg Semantic.maskEmbed hj
  -- Semantic payloads
  obtain ⟨ps, cs, he, hd⟩ := semantic_reader_payloads D X mpub proof parsed H q hp view hview
  -- Row 14
  have hvr14 : r1_wire.Prefix.validated_record source.2 14#u8 = .ok (.Ok ⟨14#u8, recordAt source.2 14#u8⟩) :=
    validated_record_converse source.2 14#u8 (by decide)
  have h14_dec : SemanticRecordCodec.decode 14 (codecModelBytes (recordAt source.2 14#u8)) =
      some ⟨.maskSum (SemanticPayloadView.claimPayloadAt14 ps), by simp [SemanticRecordCodec.validRow]⟩ := by
    have hrb14 : codecModelBytes (recordAt source.2 14#u8) = rowBytes parsed 14 := by
      rw [← habs]
      simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes,
        ite_eq_left (by decide : (14#u8).val < 27)]
      rfl
    rw [hrb14]
    exact (hd 14 (by decide)).trans (congrArg some (Subtype.ext (SemanticPayloadView.claimAt14_payload ps)))
  obtain ⟨hlen14, hx14⟩ := semantic_maskSum_low_sequence (recordAt source.2 14#u8) _ h14_dec
  obtain ⟨r0_14, hr0, hr0_val⟩ := decode_k_low_converse 1#usize (by decide) ⟨14#u8, recordAt source.2 14#u8⟩
    (show (14 : Nat) ≤ (14#u8).val by decide) 1 (by decide) (by simpa using hlen14)
    (fun _ => SemanticPayloadView.claimPayloadAt14 ps) hx14 0#usize (by decide)
  let running0 := Semantic.arrayAt r0_14 ⟨0, by scalar_tac⟩
  have hrun0 : Array.index_usize r0_14 0#usize = .ok running0 := by
    unfold Array.index_usize running0 Semantic.arrayAt
    have hl : (0#usize).val < r0_14.val.length := by simpa using r0_14.property
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl]
  have crun0 : CanonQM31 running0 := (hr0_val ⟨0, by decide⟩).1
  -- Rows 15..24
  have mk_round (j : Fin 10) : ∃ R : RoundIn source.2 (byteRow (15 + j.val)), True := by
    have hvr := validated_record_converse source.2 (byteRow (15 + j.val)) (by rw [byteRow_val _ (by omega)]; omega)
    have hdec : SemanticRecordCodec.decode ⟨15 + j.val, by omega⟩
        (codecModelBytes (recordAt source.2 (byteRow (15 + j.val)))) =
        some ⟨.polynomial (SemanticPayloadView.coeffAt ps j), by simp only [SemanticRecordCodec.validRow]; omega⟩ := by
      have hr : (byteRow (15 + j.val)).val = 15 + j.val := byteRow_val _ (by omega)
      have hrb : codecModelBytes (recordAt source.2 (byteRow (15 + j.val))) = rowBytes parsed (15 + j.val) := by
        rw [← habs]
        simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes, hr,
          ite_eq_left (by omega : 15 + j.val < 27)]
        rfl
      rw [hrb]
      exact (hd ⟨15 + j.val, by omega⟩ (by dsimp; omega)).trans
        (congrArg some (Subtype.ext (SemanticPayloadView.coeffAt_payload ps j)))
    obtain ⟨hlen, hx⟩ := semantic_polynomial_low_sequence ⟨15 + j.val, by omega⟩ (by dsimp; omega)
      (recordAt source.2 (byteRow (15 + j.val))) (SemanticPayloadView.coeffAt ps j) hdec
    obtain ⟨a, ha, ea_k⟩ := decode_k_low_converse 28#usize (by decide)
      ⟨byteRow (15 + j.val), recordAt source.2 (byteRow (15 + j.val))⟩
      (by dsimp; rw [byteRow_val _ (by omega)]; omega) 28 (by decide) hlen _ hx 0#usize (by decide)
    exact ⟨⟨⟨byteRow (15 + j.val), recordAt source.2 (byteRow (15 + j.val))⟩, a, hvr, ha,
      fun k => (ea_k k).1⟩, trivial⟩
  obtain ⟨R0, _⟩ := mk_round ⟨0, by decide⟩
  obtain ⟨R1, _⟩ := mk_round ⟨1, by decide⟩
  obtain ⟨R2, _⟩ := mk_round ⟨2, by decide⟩
  obtain ⟨R3, _⟩ := mk_round ⟨3, by decide⟩
  obtain ⟨R4, _⟩ := mk_round ⟨4, by decide⟩
  obtain ⟨R5, _⟩ := mk_round ⟨5, by decide⟩
  obtain ⟨R6, _⟩ := mk_round ⟨6, by decide⟩
  obtain ⟨R7, _⟩ := mk_round ⟨7, by decide⟩
  obtain ⟨R8, _⟩ := mk_round ⟨8, by decide⟩
  obtain ⟨R9, _⟩ := mk_round ⟨9, by decide⟩
  let t16 := R0.nxt H t15
  let t17 := R1.nxt H t16
  let t18 := R2.nxt H t17
  let t19 := R3.nxt H t18
  let t20 := R4.nxt H t19
  let t21 := R5.nxt H t20
  let t22 := R6.nxt H t21
  let t23 := R7.nxt H t22
  let t24 := R8.nxt H t23
  let t25 := R9.nxt H t24
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
    rounds_bnd_of_endpoint D X mpub proof parsed H source q i hp habs hend view hview
      initial hinit_state ⟨14#u8, recordAt source.2 14#u8⟩ hvr14 r0_14 hr0 running0 hrun0
      R0 R1 R2 R3 R4 R5 R6 R7 R8 R9
      t15 ht15_fold t16 rfl t17 rfl t18 rfl t19 rfl t20 rfl t21 rfl t22 rfl t23 rfl
  obtain ⟨running, alpha, hsr, crun⟩ := semantic_rounds_converse H source.2 t15 ht15_row
    ⟨14#u8, recordAt source.2 14#u8⟩ hvr14 r0_14 hr0 running0 hrun0 crun0
    R0 R1 R2 R3 R4 R5 R6 R7 R8 R9
    t16 rfl t17 rfl t18 rfl t19 rfl t20 rfl t21 rfl t22 rfl t23 rfl t24 rfl t25 rfl
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  have ht25_row : t25.next_row = 25#u8 := by
    have o0 : t15.next_row = 15#u8 := ht15_row
    have o1 : t16.next_row = 16#u8 := nxt_order H t15 R0 o0 16#u8 (by decide)
    have o2 : t17.next_row = 17#u8 := nxt_order H t16 R1 o1 17#u8 (by decide)
    have o3 : t18.next_row = 18#u8 := nxt_order H t17 R2 o2 18#u8 (by decide)
    have o4 : t19.next_row = 19#u8 := nxt_order H t18 R3 o3 19#u8 (by decide)
    have o5 : t20.next_row = 20#u8 := nxt_order H t19 R4 o4 20#u8 (by decide)
    have o6 : t21.next_row = 21#u8 := nxt_order H t20 R5 o5 21#u8 (by decide)
    have o7 : t22.next_row = 22#u8 := nxt_order H t21 R6 o6 22#u8 (by decide)
    have o8 : t23.next_row = 23#u8 := nxt_order H t22 R7 o7 23#u8 (by decide)
    exact nxt_order H t23 R8 o8 24#u8 (by decide) |> fun o9 => nxt_order H t24 R9 o9 25#u8 (by decide)
  obtain ⟨calpha_raw, valpha⟩ := semantic_rounds_values H source.2 t15 t25 running alpha hsr
  have calpha : ∀ j, CanonQM31 (Relation.arrayAt alpha j) := calpha_raw
  have ea : ∀ j : Fin 10, Semantic.maskEmbed (absQM31 (Semantic.arrayAt alpha j)) =
      (view.semantic.map Prod.snd).getD (15 + j.val) 0 := by
    intro j
    have vj := valpha j
    change absQM31 (Semantic.arrayAt alpha j) = _ at vj
    rw [ht15_fold, ← List.foldl_append, begin_round_prefix j] at vj
    rw [recordBlock_fold H source.2 initial (15 + j.val) (by have := j.isLt; omega)] at vj
    rw [hinit_state, recordChallenge_causal H mpub (codecModelBytes proof) source.2 hp'
      (15 + j.val) (by have := j.isLt; omega) (by have := j.isLt; omega)] at vj
    rw [view_semantic_row_eq D X mpub proof parsed H q hp view hview (15 + j.val) (by omega) (by have := j.isLt; omega)]
    rw [← habs]
    exact congrArg Semantic.maskEmbed vj
  -- Row 25 & 26
  have hvr25 : r1_wire.Prefix.validated_record source.2 25#u8 = .ok (.Ok ⟨25#u8, recordAt source.2 25#u8⟩) :=
    validated_record_converse source.2 25#u8 (by decide)
  have hvr26 : r1_wire.Prefix.validated_record source.2 26#u8 = .ok (.Ok ⟨26#u8, recordAt source.2 26#u8⟩) :=
    validated_record_converse source.2 26#u8 (by decide)
  have hp25' : LiteralOpeningStages.readAt (readRows D X mpub (codecModelBytes proof) parsed H q) 25
      (CircleRecordCodec.decode 0) = some p_op.row25 := hp25
  have hp26' : LiteralOpeningStages.readAt (readRows D X mpub (codecModelBytes proof) parsed H q) 26
      (CircleRecordCodec.decode 1) = some p_op.row26 := hp26
  rw [readRows_decode D X mpub (codecModelBytes proof) parsed H q hp 25 (by decide) (by decide)] at hp25'
  rw [readRows_decode D X mpub (codecModelBytes proof) parsed H q hp 26 (by decide) (by decide)] at hp26'
  have hrb25 : rowBytes parsed 25 = codecModelBytes (recordAt source.2 25#u8) := by
    rw [← habs]
    simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes,
      ite_eq_left (by decide : (25#u8).val < 27)]
    rfl
  have hrb26 : rowBytes parsed 26 = codecModelBytes (recordAt source.2 26#u8) := by
    rw [← habs]
    simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes,
      ite_eq_left (by decide : (26#u8).val < 27)]
    rfl
  rw [hrb25] at hp25'
  rw [hrb26] at hp26'
  obtain ⟨hlen25, hx25⟩ := circle_low_sequence 0 (recordAt source.2 25#u8) p_op.row25 hp25'
  obtain ⟨hlen26, hx26⟩ := circle_low_sequence 1 (recordAt source.2 26#u8) p_op.row26 hp26'
  obtain ⟨c0, hc0, ec0⟩ := decode_k_low_converse 29#usize (by decide) ⟨25#u8, recordAt source.2 25#u8⟩
    (show (14 : Nat) ≤ (25#u8).val by decide) 116 (by decide) hlen25 _ hx25 0#usize (by decide)
  obtain ⟨c1, hc1, ec1⟩ := decode_k_low_converse 29#usize (by decide) ⟨25#u8, recordAt source.2 25#u8⟩
    (show (14 : Nat) ≤ (25#u8).val by decide) 116 (by decide) hlen25 _ hx25 29#usize (by decide)
  obtain ⟨c2, hc2, ec2⟩ := decode_k_low_converse 29#usize (by decide) ⟨25#u8, recordAt source.2 25#u8⟩
    (show (14 : Nat) ≤ (25#u8).val by decide) 116 (by decide) hlen25 _ hx25 58#usize (by decide)
  obtain ⟨extra, hextra, eextra⟩ := decode_k_low_converse 29#usize (by decide) ⟨25#u8, recordAt source.2 25#u8⟩
    (show (14 : Nat) ≤ (25#u8).val by decide) 116 (by decide) hlen25 _ hx25 87#usize (by decide)
  obtain ⟨bz1, hbz1, _⟩ := decode_k_low_converse 29#usize (by decide) ⟨26#u8, recordAt source.2 26#u8⟩
    (show (14 : Nat) ≤ (26#u8).val by decide) 29 (by decide) hlen26 _ hx26 0#usize (by decide)
  obtain ⟨claims, hclaims, hclaims_at⟩ :=
    claims_converse_alloc hAlloc ContractReserve box3 source.2 ⟨25#u8, recordAt source.2 25#u8⟩ c0 c1 c2 hvr25 hc0 hc1 hc2
  have cclaims : ∀ r j, CanonQM31 (Relation.arrayAt (Relation.arrayAt claims r) j) := by
    intro r j
    have hr := hclaims_at r
    change Relation.arrayAt claims r = ![c0, c1, c2] r at hr
    rw [hr]
    fin_cases r
    · exact (ec0 j).1
    · exact (ec1 j).1
    · exact (ec2 j).1
  have cextra : ∀ j, CanonQM31 (Relation.arrayAt extra j) := fun j => (eextra j).1
  have claims_eq : ∀ (r : Fin 3) (l : Fin 29),
      Semantic.maskEmbed (absQM31 (Relation.arrayAt (Relation.arrayAt claims r) l)) =
        i.data.Y ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩ l := by
    intro r l
    have hr := hclaims_at r
    change Relation.arrayAt claims r = ![c0, c1, c2] r at hr
    rw [hr, dY]
    fin_cases r
    · exact (ec0 l).2
    · exact (ec1 l).2
    · exact (ec2 l).2
  have extra_eq : ∀ l : Fin 29,
      Semantic.maskEmbed (absQM31 (Relation.arrayAt extra l)) = i.data.Y 3 l := by
    intro l
    rw [dY]
    exact (eextra l).2
  -- Public semantic & terminal
  have hsp_ex : ∃ sp, r0.Public.semantic pub = .ok sp := by
    cases pub <;> exact ⟨_, rfl⟩
  obtain ⟨sp, hsp⟩ := hsp_ex
  have hdecoded := (input_fields _ _ _ _ hi).1.1
  rw [take33_transcript40, transcript_statement] at hdecoded
  obtain ⟨ca, _, epub⟩ := public_semantic_projection pub mpub sp i.decoded hpub hsp hdecoded
  have hvt_pub : ValidateTransitionOfPublicPre pub := fun sp' hsp' =>
    validate_transition_of_publicPre_and_consistent pub hpre sp' hsp' (hcons sp' hsp')
  obtain ⟨terminal, hterm, cterm⟩ := terminal_qm31_converse ContractMap ContractClone pub mpub
    hpre hvt_pub hpub claims alpha challenges cclaims calpha clambda cchi ctheta czc cmu
  -- Row 2 payload
  have h2_dec := hd ⟨2, by decide⟩ (by decide)
  change SemanticRecordCodec.decode 2 (rowBytes parsed 2) = some (ps 2) at h2_dec
  have hrb2 : rowBytes parsed 2 = codecModelBytes (recordAt source.2 2#u8) := by
    rw [← habs]
    simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes,
      ite_eq_left (by decide : (2#u8).val < 27)]
    rfl
  rw [hrb2] at h2_dec
  have hlen2 : (recordAt source.2 2#u8).val.length = 37 := by
    have hb := (SemanticRecordCodec.encode_of_decode 2 _ _ h2_dec).symm
    rcases hps : ps 2 with ⟨val, hval⟩
    cases val with
    | c2Root r =>
      rw [hps] at hb
      have hl := congrArg List.length hb
      simpa only [codecModelBytes, List.length_map, SemanticRecordCodec.encode,
        SemanticRecordCodec.payloadBytes, RecordFrameCodec.frame, RecordFrameCodec.header,
        List.length_append, List.length_cons, List.length_nil,
        PublicInitFrame.lengthBytes_length, bytes, List.length_ofFn] using hl
    | _ => simp [SemanticRecordCodec.validRow] at hval
  obtain ⟨payload, root2, hpay2, htry⟩ := row2_payload_converse source.2 hlen2
  -- Arithmetic join
  have harith := harith_of_endpoint ContractMap ContractClone D X pub mpub sp hpre hpub hsp ca
    proof parsed H source q i hp habs hend view hview challenges cv
    t15 t25 running alpha hsr ea claims cclaims claims_eq terminal hterm
    clambda cchi ctheta czc cmu ceta extra cextra extra_eq epub
  -- Circle points distinctness from ¬ CirclePointsCoincideAt
  have hneq_pts : ∀ (z0 z1 : aspis_core.circle.SecureCirclePoint) (t2 t3 : T),
      r1_wire.SemanticTranscript.circle_validated (dig H) t25 ⟨25#u8, recordAt source.2 25#u8⟩ = .ok (.Ok z0, t2) →
      r1_wire.SemanticTranscript.circle_validated (dig H) t2 ⟨26#u8, recordAt source.2 26#u8⟩ = .ok (.Ok z1, t3) →
      z0 ≠ z1 := by
    intro z0 z1 t2 t3 hz0 hz1 heq
    exact hncoinc ⟨initial, t15, challenges, running, alpha, t25, hpub_tr, hbegin, hsr,
      ⟨⟨25#u8, recordAt source.2 25#u8⟩, ⟨26#u8, recordAt source.2 26#u8⟩,
       z0, z1, t2, t3, hvr25, hvr26, hz0, hz1, heq⟩⟩
  -- Finish after row 24
  obtain ⟨sem, hfin⟩ := verify_finish_after_row24 ContractUnwrap H pub source.2 t15 challenges
    running alpha t25 hsr crun calpha ht25_row claims hclaims cclaims terminal hterm cterm ceta
    ⟨25#u8, recordAt source.2 25#u8⟩ hvr25 rfl extra hextra cextra
    ⟨26#u8, recordAt source.2 26#u8⟩ hvr26 rfl bz1 hbz1 payload hpay2 root2 htry harith hneq_pts
  refine ⟨sem, ?_⟩
  unfold r1_semantic.verify_unobserved
  rw [hpf]
  simp only [uncurry, lift, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, bind_ok, hpub_tr, hbegin, hfin]

theorem verify_hooked_converse_off_alloc
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hAlloc : VerifierSevenAllocsOK)
    (box3 : ProposedClaimsBoxArray3Success)
    (c : EntryContext) (H : Bytes → State)
    (pub : Join.Public) (proof : Slice U8) (input : Input)
    (hpre : PublicPre pub)
    (hcons : ∀ sp, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = .ok sp →
      TransitionConsistent sp)
    (himg : InputImage pub proof input)
    (hnbad : ¬ Bad D X c H input)
    (hncoinc : ∀ source, Parser.packedBufferedParsePath proof source →
      ¬ CirclePointsCoincideAt H pub source.2)
    (hmodel : Transport.ModelAccepts D H input) :
    verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ()) := by
  obtain ⟨mpub, parsed, hpub, hp, hguard, hlen40, q, i, hreached, hq, hmerkle, hi, hverifyS⟩ :=
    model_accepts_details D X pub proof H input himg hmodel
  have hclean : ¬ Collision.LeafDupColl H parsed q := by
    intro hcoll
    apply hnbad
    obtain ⟨mpub', parsed', hpub', hp', hstored, hstmt, _⟩ := himg
    have ep : mpub' = mpub := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
    have er : parsed' = parsed := Option.some.inj (hp'.symm.trans hp)
    exact ⟨parsed, q, by rw [hstored]; exact hp, by rw [hstored, hstmt, ep]; exact hq, hcoll⟩
  obtain ⟨hshape, hscan, scratch, source, hscratch, hcut, habs, hprep_eq⟩ :=
    parseSummed_source_cut_alloc ContractNe ContractReserve hAlloc proof parsed hp
  have hbuf : Parser.packedBufferedParsePath proof source :=
    Parser.allocated_cut_buffered proof scratch source hcut
  obtain ⟨sem, hsem⟩ := semanticVerifyUnobservedConverseOff_alloc D X
    ContractNe ContractMap ContractUnwrap ContractReserve ContractClone
    hAlloc box3 H pub mpub proof parsed source q i hpre hcons hpub hp hbuf habs
    hguard hq hi hverifyS (hncoinc source hbuf)
  obtain ⟨p, g, hprep_new⟩ := prepared_new_converse ContractNe ContractMap D X H pub mpub proof
    parsed source sem q i hpub hp hbuf habs hsem hq hi
    (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)
  have hprefix : r1_wire.Prefix.parse source.1.semantic = .ok (.Ok source.2) := by
    rcases hbuf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩
    exact hpf
  have hsem_after : Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem) := by
    have hfac := Parser.verify_unobserved_prefix_factor (dig H) pub source.1.semantic ()
    rw [hfac, hprefix, bind_ok] at hsem
    exact hsem
  have hprep_ok : verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p, g) := by
    rw [hprep_eq]
    unfold Parser.preparePackedAfterPrefix
    simp! only [hsem_after, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      verifier.candidate.one_tx.Hook.note, bind_tc_eq, bind_ok, hprep_new]
  have ctx : Join.Context D X pub proof H mpub parsed p g q i := ⟨hpub, hp, hprep_ok, hq, hi⟩
  have hgeom_ok := joinGeometry_converse_alloc ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve hAlloc D X pub proof H mpub parsed p g q i ctx hmerkle hclean hverifyS
  rw [Parser.verify_hooked_stages]
  unfold Parser.verifyHookedStages Parser.joinScan Parser.joinPrepare
  simp! only [hshape, hscan, verifier.candidate.one_tx.Hook.note, hprep_ok, hgeom_ok,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, uncurry]

/-- Converse off `callerFilter3` with NO allocation-success hypothesis: `callerFilter3 c = false`
supplies `AllocOK c` (`VerifierSevenAllocsOK`) directly. -/
theorem converseOffFilter3_circle
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (box3 : ProposedClaimsBoxArray3Success)
    (c : EntryContext) (H : Bytes → State)
    (hS3 : callerFilter3 c = false)
    (himg : EntryImage c (callerImage d c))
    (hnbad : ¬ Bad D X c H (callerImage d c))
    (hncoinc : ¬ AspisBlitzRustBad.circlePointsCoincideCtx d c H)
    (hmodel : Transport.ModelAccepts D H (callerImage d c)) :
    RustAccepts c H (callerImage d c) := by
  obtain ⟨hS2, hAlloc⟩ := callerFilter3_false_parts c hS3
  have ⟨hF1, hET⟩ := callerFilter2_false_parts c hS2
  obtain ⟨s, pub, proof, hci, hinput_img⟩ := himg
  obtain ⟨s', pub', proof', hvalid, hsem_pub, hpair⟩ :=
    entry_success (fun s pub proof => .ok (.Ok (s, pub, proof)))
      c.program_id c.accounts c.data c.current_slot (s, pub, proof) hci
  have heq : (s', pub', proof') = (s, pub, proof) := core.result.Result.Ok.inj (Result.ok_injective hpair)
  have hs_eq : s' = s := (Prod.mk.inj heq).1
  have hpub_eq : pub' = pub := (Prod.mk.inj (Prod.mk.inj heq).2).1
  rw [hs_eq] at hvalid hsem_pub
  rw [hpub_eq] at hsem_pub
  have hpre : PublicPre pub := ⟨s, hvalid, hsem_pub⟩
  have hcons : ∀ sp,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = .ok sp →
      TransitionConsistent sp := fun sp hsp => hET s pub proof sp hci hsp
  have hncoinc_at : ∀ source, Parser.packedBufferedParsePath proof source →
      ¬ CirclePointsCoincideAt H pub source.2 :=
    fun source hbuf hco => hncoinc (circlePointsCoincide_of_w15 ContractNe ContractUnwrap d c H
      hF1 ⟨s, pub, proof, source, hci, hbuf, hco⟩)
  have hvh := verify_hooked_converse_off_alloc D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone hAlloc box3 c H pub proof (callerImage d c)
    hpre hcons hinput_img hnbad hncoinc_at hmodel
  obtain ⟨out, hout⟩ := AspisBlitzRustConvW9.emit_result_converse ContractNe s hvalid
  have hfin : finish (dig H) s pub proof = .ok (.Ok out) := by
    unfold finish verifier.candidate.one_tx.verify_unobserved
    simp! only [hvh, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_eq, bind_ok, hout]
  have hcap : captureFinish (dig H) s pub proof = .ok (.Ok (s, pub, proof, out)) := by
    simp only [captureFinish, hfin, bind_ok]
  have hobs : observed (dig H) c = .ok (.Ok (s, pub, proof, out)) :=
    entry_of_callerInputs (captureFinish (dig H)) c s pub proof (s, pub, proof, out) hci hcap
  exact ⟨(s, pub, proof, out), hobs, hinput_img⟩

#check @converseOffFilter3_circle
#print axioms converseOffFilter3_circle
end AspisBlitzRustAlloc
end
