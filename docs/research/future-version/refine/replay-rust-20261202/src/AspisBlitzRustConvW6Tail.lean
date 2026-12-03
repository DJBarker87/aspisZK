import AspisBlitzRustConvW6Prepared
import AspisBlitzRustConvW4First
import AspisBlitzRustConvW4SecondResult
import AspisBlitzRustConvW2Final
import AspisBlitzRustConvW4Merkle
import AspisGeometryJoin
import AspisStage2TransportOCASix

/-! Stage 1D of the assembly: from `Join.Context D X pub proof H mpub parsed p g q i`,
authentication `(eval H (verifyMergedAll parsed q)).2 = true`, off-collision
`¬ LeafDupColl H parsed q`, and model arithmetic `verifyS (typedRows parsed q tr) i = true`,
construct the entire native verifier tail `Parser.joinGeometry (dig H) pub proof () .NONE g p = .ok (.Ok ())`
under the adopted contracts and the proposed 25,015-byte allocation row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW6
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Join AspisRefine.Relation AspisRefine.Messages
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp AspisR1.RoundPairing.quarter

/-- Construct `relation_view proof = .ok (.Ok v)` from proof length 55815 and
canonical `inactive` bytes at offset 7495..7527. -/
theorem relation_view_converse (proof : Slice U8) (hl : proof.val.length = 55815)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (hinactive : aspis_core.field.wide_exact.WideExact.from_le_bytes
      (Parser.byteSlice proof 7495 32) = .ok (some inactive)) :
    ∃ v, verifier.candidate.one_tx.relation_view proof = .ok (.Ok v) := by
  unfold verifier.candidate.one_tx.relation_view
  rw [Parser.offset_inactive, Parser.offset_round0]
  simp only [bind_ok]
  rw [Parser.range_index proof 7495#usize 7527#usize (by decide) (by simp; omega)]
  simp only [bind_ok]
  have hslice : Parser.byteSlice proof (7495#usize).val ((7527#usize).val - (7495#usize).val) =
      Parser.byteSlice proof 7495 32 := rfl
  rw [hslice, hinactive]
  simp only [bind_ok]
  rw [Parser.offset_folded_root]
  simp only [bind_ok]
  rw [Parser.range_index proof 7527#usize 7751#usize (by decide) (by simp; omega)]
  simp only [bind_ok]
  rw [Parser.offset_round1, Parser.offset_final]
  simp only [bind_ok]
  rw [Parser.range_index proof 7783#usize 8007#usize (by decide) (by simp; omega)]
  simp only [bind_ok]
  rw [Parser.offset_openings]
  simp only [bind_ok]
  rw [Parser.range_index proof 8007#usize 10055#usize (by decide) (by simp; omega)]
  simp only [bind_ok]
  exact ⟨_, rfl⟩

/-- Reconstruct `finalRoundSchedule` from `FinalPart` on the causal transcript. -/
theorem final_schedule_of_model
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (certificate : Slice U8) (hcert : Join.CertificateSlice proof certificate)
    (rounds : List (AspisV8R15.ExactTowerBase.QM31Exact × AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hlen : rounds.length = 6)
    (hrows : ∀ b (hb : b < 6),
      ∃ m vb st,
        (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))[34 + b]? =
          some (m, (.ordinary vb, st)) ∧
        AspisOneTx.decodePairS m = some ((rounds[b]'(by omega)).2.1, (rounds[b]'(by omega)).2.2) ∧
        (rounds[b]'(by omega)).1 = SelectedChallengeMap.rhoOf vb) :
    ∃ state, finalRoundSchedule H certificate 6 0
      (FinalRows.causalState D X mpub (codecModelBytes proof) parsed H 34) = .done rounds state := by
  have hcert_msgs := FinalRows.context_certificate_messages D X pub proof H mpub parsed p g q i ctx certificate hcert
  have hclen : certificate.val.length = 384 := by
    have hl := AspisOneTx.parsedSummed_length _ _ ctx.2.1
    rw [(AspisOneTx.parseSummed_header _ _ ctx.2.1).2] at hl
    have hp : proof.val.length = 55815 := by simpa [codecModelBytes] using hl
    have hc := FinalRows.certificate_slice_projection proof certificate hcert
    have hcl := congrArg List.length hc
    simp only [codecModelBytes, List.length_map, List.length_drop, hp, AspisOneTx.certificateStart] at hcl
    exact hcl
  have aux : ∀ n b, b + n = 6 →
      ∃ state, finalRoundSchedule H certificate n b
        (FinalRows.causalState D X mpub (codecModelBytes proof) parsed H (34 + b)) =
        .done (rounds.drop b) state := by
    intro n
    induction n with
    | zero =>
      intro b hb
      refine ⟨FinalRows.causalState D X mpub (codecModelBytes proof) parsed H (34 + b), ?_⟩
      simp only [finalRoundSchedule, List.drop_eq_nil_of_le (by omega : rounds.length ≤ b)]
    | succ n ih =>
      intro b hb
      have hb6 : b < 6 := by omega
      obtain ⟨m, vb, st, hentry, hdec, hrho_eq⟩ := hrows b hb6
      obtain ⟨m', hm', hfm'⟩ := hcert_msgs b hb6
      have hstep := FinalRows.causal_final_step D X mpub (codecModelBytes proof) parsed H q
        (34 + b) (by omega) (by omega) (finalRoundRow b)
        (by simp [finalRoundRow, Nat.mod_eq_of_lt (by omega : 34 + b < 256)])
        (finalRoundBytes certificate b) m' hm' hfm'
      dsimp only at hstep
      have heq := Option.some.inj (hstep.1.symm.trans hentry)
      have hm_eq : LiteralTranscript.Message.payload m' = m := congrArg Prod.fst heq
      have hc_eq := congrArg Prod.snd heq
      have hval_eq : R0P.SemSource.semChal (finalRoundDuplex H
            (FinalRows.causalState D X mpub (codecModelBytes proof) parsed H (34 + b))
            (finalRoundRow b) (finalRoundBytes certificate b)).1 = vb :=
        TranscriptView.Value.ordinary.inj (congrArg Prod.fst hc_eq)
      have hr_eq : R0P.SemSource.qm31Sample (finalRoundDuplex H
          (FinalRows.causalState D X mpub (codecModelBytes proof) parsed H (34 + b))
          (finalRoundRow b) (finalRoundBytes certificate b)).1 = (rounds[b]'(by omega)).1 := by
        rw [hrho_eq, ← hval_eq]
        simpa only [SelectedChallengeMap.rhoOf, R0P.SemSource.semChal, QuadraticAlgebra.algebraMap_re] using rfl
      have hnext_st : FinalRows.causalState D X mpub (codecModelBytes proof) parsed H (34 + (b + 1)) =
          (finalRoundDuplex H
            (FinalRows.causalState D X mpub (codecModelBytes proof) parsed H (34 + b))
            (finalRoundRow b) (finalRoundBytes certificate b)).2 := by
        rw [show 34 + (b + 1) = (34 + b) + 1 by omega]
        exact hstep.2
      have hblen : (finalRoundBytes certificate b).val.length = 64 := by
        simp [finalRoundBytes, List.slice, hclen]; omega
      have hpair : finalRoundPairModel (finalRoundBytes certificate b) =
          some ((rounds[b]'(by omega)).2.1, (rounds[b]'(by omega)).2.2) := by
        have hp' := FinalRows.pair_model_message (finalRoundBytes certificate b) hblen m' hfm'
        rw [← hp', hm_eq, hdec]
      obtain ⟨state, hrec⟩ := ih (b + 1) (by omega)
      rw [hnext_st] at hrec
      refine ⟨state, ?_⟩
      simp only [finalRoundSchedule, show 64 * b + 64 ≤ certificate.val.length by omega, ite_true,
        hpair, hrec, hr_eq]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : b < rounds.length)]
  simpa only [List.drop_zero] using aux 6 0 (by omega)

/-- Complete native verifier tail converse: from `Join.Context`, Merkle authentication,
off-collision (`¬ LeafDupColl`), and model arithmetic `verifyS`, construct
`Parser.joinGeometry (dig H) pub proof () .NONE g p = .ok (.Ok ())`. -/
theorem joinGeometry_converse
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (alloc : ProposedVerifierTryReserveExactSuccess25015)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (authenticated : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q)
    (hverifyS : AspisOneTx.verifyS
      (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) i = true) :
    Parser.joinGeometry (dig H) pub proof () .NONE g p = .ok (.Ok ()) := by
  let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
  -- 0. Unpack verifyS
  have hread : LiteralMatchingData.read
      (List.take 33 (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))) =
      some i.data := by
    have hf := (input_fields parsed q (AspisOneTx.take33 tr) i ctx.2.2.2.2).2
    simpa only [typedRows_take33, tr] using hf
  have hqdec : LiteralQueryRead.decode i.queryBytes = some q := by
    have hq31 := (input_fields parsed q (AspisOneTx.take33 tr) i ctx.2.2.2.2).1.2.1
    have hq' := ctx.2.2.2.1
    unfold OraclePortSelectedDraft.queries at hq'
    rw [hq31] at hq'
    exact hq'
  unfold AspisOneTx.verifyS at hverifyS
  rw [hread] at hverifyS
  rw [decide_eq_true_eq] at hverifyS
  obtain ⟨_, boundaries, _, hqpart⟩ := hverifyS
  obtain ⟨firstBatch, finalPart⟩ := hqpart q hqdec
  -- Proof length
  have hl_bytes := AspisOneTx.parsedSummed_length _ _ ctx.2.1
  rw [(AspisOneTx.parseSummed_header _ _ ctx.2.1).2] at hl_bytes
  have hplen : proof.val.length = 55815 := by simpa [codecModelBytes] using hl_bytes
  -- Query identity
  have hqId := Messages.DigFact_queryIdentity ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx
  have hqVal := decoded_query_values p.queries q hqId
  have hqFin : ∀ j : Fin 22, (p.queries.val[j.val]'(by simp)).val = (q j).val := by
    intro j
    simpa only [List.getD, List.getElem?_eq_getElem (by simp : j.val < p.queries.val.length), Option.getD_some] using hqVal j
  have hqLt : ∀ j : Fin 22, (p.queries.val.getD j.val 0#u32).val < 262144 := by
    intro j; rw [hqVal j]; exact (q j).isLt
  -- 1. QueryGeometry.for_range
  have hqRange : ∀ v ∈ p.queries.val.slice (0#usize).val (22#usize).val, v.val < 262144 := by
    intro v hv
    have hv' : v ∈ p.queries.val := by
      have hslice : p.queries.val.slice 0 22 = p.queries.val := by
        simp [List.slice, p.queries.property]
      simpa only [show (0#usize).val = 0 from rfl, show (22#usize).val = 22 from rfl, hslice] using hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv'
    have hj22 : j < 22 := by simpa using hj
    rw [hqFin ⟨j, hj22⟩]
    exact (q ⟨j, hj22⟩).isLt
  obtain ⟨geometry, hgeom, _, _, _, _⟩ := geometry_for_range_model p.queries 0#usize 22#usize
    (by decide) (by decide) hqRange
  have hgeomQ : verifier.QueryGeometry.for_range p.queries 0#usize aspis_r1_cost_probe.compact.QUERIES = .ok (.Ok geometry) := by
    simpa only [aspis_r1_cost_probe.compact.QUERIES] using hgeom
  -- 2. Openings slice & FoldContext
  let openings := Parser.byteSlice proof (10055#usize).val ((28359#usize).val - (10055#usize).val)
  have hopen_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
      { start := 10055#usize, «end» := 28359#usize } = .ok openings :=
    Parser.range_index proof 10055#usize 28359#usize (by scalar_tac) (by scalar_tac)
  have hopen_len : openings.val.length = 22 * 832 := by
    rw [Parser.byteSlice_length proof (10055#usize).val ((28359#usize).val - (10055#usize).val) (by scalar_tac)]
    scalar_tac
  have fc : FoldContext proof p geometry openings :=
    ⟨hgeomQ, 10055#usize, 28359#usize, Parser.offset_openings, Parser.packed_off_nodes, hopen_idx⟩
  -- 3. First & Second fold via W4.first_fold_converse + hsecond_oca_proved
  have cr := context_rho_canonical D X pub proof H mpub parsed p g q i ctx
  have er := (Messages.context_saved_state_rho ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx).2
  have can := weights_context_native_inputs D X pub proof H mpub parsed p g q i ctx
  obtain ⟨_, view, hview⟩ := weights_context_readers D X pub proof H mpub parsed p g q i ctx
  obtain ⟨csem, cz, _, _, ea0, ea1, ek⟩ := Messages.DigFact_preparedAlignment ContractNe ContractUnwrap
    D X pub proof H mpub parsed p g q i ctx view hview
  obtain ⟨cg, eg, hpowers⟩ := first_context_gamma ContractNe D X pub proof H mpub parsed p g q i ctx
  have scans (j : Fin 22) := first_native_initial_cells openings (by omega) j
    (first_context_prefix_canonical D X pub proof H mpub parsed p g q i ctx geometry openings fc (by omega) j)
  have hw := first_initial_context D X pub proof H mpub parsed p g q i ctx geometry openings fc (by omega) authenticated clean
  obtain ⟨sr, hv⟩ := first_selected_context D X pub proof H mpub parsed p g q i ctx geometry openings fc authenticated clean hqFin
  have geo := context_geometry (Messages.DigFact_queryIdentity ContractNe ContractMap) D X pub proof H mpub parsed p g q i ctx geometry openings fc
  have consistent := second_payload_consistent_off_collision H (codecModelBytes proof) parsed ctx.2.1 q authenticated clean
  have cells := FinalRows.context_second_cells D X pub proof H mpub parsed p g q i ctx geometry openings fc consistent
  have firstBatch' : AspisAcceptance.FirstBatch
      (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) (absQM31 p.rho) i.data q := by
    simpa only [er] using firstBatch
  obtain ⟨sums, hsums, hfold_ne⟩ := first_fold_converse 25015 alloc ContractReserve (by decide)
    openings hopen_len p.queries p.rho cr p.alpha
    (fun j => by simpa only [Relation.arrayAt] using can.2.2 j)
    g p.gamma cg hpowers geometry hgeom
    (fun j => (scans j).1) (fun w j => (scans j).2.1 w) sr q i.data geo cells
    (by simpa only [Relation.arrayAt] using ea1) hqFin
    (by simpa only [Relation.arrayAt] using ea0) eg hw hv firstBatch'
  obtain ⟨crhs2, erhs2⟩ := hsecond_oca_proved ContractNe ContractMap ContractUnwrap D X
    pub proof H mpub parsed p g q i ctx geometry openings fc authenticated clean sums hsums
  -- 4. relation_view + finish_relation_round 0 & 1
  obtain ⟨source, sem, hsource, ha, hsem, hn⟩ := context_prepared_source ContractNe D X pub proof H mpub parsed p g q i ctx
  obtain ⟨_, raw, hrawBytes, hraw, _, _, _, _⟩ := packed_view_suppliers ContractNe proof source hsource
  have hraw_eq : raw = Parser.byteSlice proof 7495 32 := by
    apply Slice.ext
    have h1 : codecModelBytes raw = codecModelBytes (Parser.byteSlice proof 7495 32) :=
      hrawBytes.trans (Parser.modelBytes_byteSlice proof 7495 32).symm
    exact (List.map_injective_iff (f := byteOf)).mpr (fun a b hab => UScalar.val_eq_imp a b (by
      have := congrArg Fin.val hab; simpa [byteOf] using this)) h1
  rw [hraw_eq] at hraw
  obtain ⟨v, hv_rel⟩ := relation_view_converse proof hplen source.1.inactive hraw
  obtain ⟨hrel, _, _⟩ := Messages.source_relationInputs ContractNe ContractMap ContractUnwrap D X
    pub proof H mpub parsed p g q i source sem ctx.1 ctx.2.1 hsource ha hsem hn ctx.2.2.2.1 ctx.2.2.2.2
  have ha0 : Array.index_usize p.alpha 0#usize = .ok (Relation.arrayAt p.alpha ⟨0, by scalar_tac⟩) :=
    Relation.array_index_at p.alpha 0#usize (by scalar_tac)
  have ha1 : Array.index_usize p.alpha 1#usize = .ok (Relation.arrayAt p.alpha ⟨1, by scalar_tac⟩) :=
    Relation.array_index_at p.alpha 1#usize (by scalar_tac)
  obtain ⟨c0, c1, hb0, hb1, ca0, ca1, cc, dp0, dp1, da0, da1, dc⟩ :=
    hrel v (Relation.arrayAt p.alpha ⟨0, by scalar_tac⟩) (Relation.arrayAt p.alpha ⟨1, by scalar_tac⟩) hv_rel ha0 ha1
  obtain ⟨hbnd1, hbnd0⟩ := (Relation.boundaries_direct_eval i.data).mp boundaries
  obtain ⟨claim0, hclaim0, cclaim0, eclaim0⟩ := relation_round_converse v.round0 c0 hb0
    (Relation.arrayAt p.alpha ⟨0, by scalar_tac⟩) p.claim ca0 cc 0#usize (by
      rw [← dp0, dc]; exact hbnd0)
  obtain ⟨claim1, hclaim1, cclaim1, eclaim1⟩ := relation_round_converse v.round1 c1 hb1
    (Relation.arrayAt p.alpha ⟨1, by scalar_tac⟩) claim0 ca1 cclaim0 1#usize (by
      rw [← dp1, eclaim0, ← dp0, ← da0]; exact hbnd1)
  have eclaim1' : absE claim1 = i.data.p1.eval i.data.alpha1 := by
    have ev1 := eclaim1.trans (Relation.polynomial_eval_field_agrees (OpeningPolynomialView.polynomial c1)
      (absE (Relation.arrayAt p.alpha ⟨1, by scalar_tac⟩))).symm
    simpa only [dp1, da1] using ev1
  -- 5. Final sumcheck
  have hoff_cert : verifier.candidate.one_tx.format.OFF_CERTIFICATE = .ok 55431#usize := by
    rw [verifier.candidate.one_tx.format.OFF_CERTIFICATE, Parser.packed_slot_offset]
  let certificate := Parser.byteSlice proof 55431 384
  have hcert_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) proof
      { start := 55431#usize } = .ok certificate := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Slice.length, UScalar.le_equiv, show (55431#usize).val = 55431 from rfl,
      show 55431 ≤ proof.val.length by omega, ite_true]
    congr 1; apply Slice.ext; simp [certificate, Parser.byteSlice, hplen]
  have hcert : CertificateSlice proof certificate := ⟨55431#usize, hoff_cert, hcert_idx⟩
  obtain ⟨estate, _⟩ := Messages.context_saved_state_rho ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx
  have hfm_cells := FinalRows.context_final_message_cells D X pub proof H mpub parsed p g q i ctx v hv_rel
  have hfm_canon : finalMessageCanonical v.final_message := by
    have ev := FinalRows.relation_view_final proof v hplen hv_rel
    have hd := FinalRows.context_matching_read_final D X pub proof H mpub parsed p g q i ctx
    obtain ⟨c, hc⟩ := Messages.erased_entry D X mpub (codecModelBytes proof) parsed H 33 31 (by omega)
    rw [Messages.early_bytes D X mpub (codecModelBytes proof) parsed H
      (Messages.parsed_row_bounds _ _ ctx.2.1) 31 (by omega) (by omega)] at hc
    rw [Messages.take33_transcript40] at hd
    have he : (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 33))[31]? =
        some (.payload ⟨rowBytes (Messages.storedView (codecModelBytes proof) parsed) 31,
          Messages.parsed_row_bounds _ _ ctx.2.1 31 (by omega) (by omega)⟩, c) := by
      simp only [typedRows, List.getElem?_mapIdx, hc, Option.map_some, restore]; rfl
    simp only [LiteralOpeningStages.readAt, he, Option.bind_some, LiteralTranscript.valid,
      ne_eq, show ¬(31 : Nat) = 0 by decide, show ¬(31 : Nat) = 2 by decide,
      show ¬(31 : Nat) = 30 by decide, show (31 : Nat) < 33 by decide,
      not_false_eq_true, true_and, ite_true, LiteralTranscript.erase] at hd
    have em : codecModelBytes v.final_message = slice (codecModelBytes proof) 8007 2048 := by
      rw [ev]; exact Parser.modelBytes_byteSlice proof 8007 2048
    have hd' : OpeningRecordCodec.decode .final (framed (codecModelBytes v.final_message)) = some i.data.f := by
      simpa only [rowBytes, Messages.storedView, show ¬(31 : Nat) < 27 by decide,
        show ¬(31 : Nat) = 27 by decide, show ¬(31 : Nat) = 28 by decide,
        show ¬(31 : Nat) = 29 by decide, show ¬(31 : Nat) = 30 by decide,
        ite_false, ite_true, OraclePortCompactDraft.framed, Messages.le32_public, LengthFrameCodec.frame, em] using hd
    have henc : SelectedFieldSequenceCodec.encodeWide i.data.f = codecModelBytes v.final_message :=
      opening_payload_bytes .final _ i.data.f hd'
    have hdw : SelectedFieldSequenceCodec.decodeWide 64 (codecModelBytes v.final_message) = some i.data.f := by
      rw [← henc]; exact SelectedFieldSequenceCodec.decodeWide_encode i.data.f
    have hcells := ((SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ _).mp hdw).2
    intro j
    have hj : FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell v.final_message j.val)) =
        some (i.data.f j) := by
      simpa only [codecModelBytes, finalMessageCell, Slice.from_val, List.slice, Nat.add_sub_cancel_left,
        List.map_take, List.map_drop] using hcells j
    rw [hj]; exact Option.some_ne_none _
  have hvar : p.variant = transport.Variant.S2 := by
    have hpath := (Parser.packed_buffered_path_iff ContractNe proof source).mp hsource
    obtain ⟨_, _, _, _, _, _, semantic, y1, _, _, _, _, _, _, hview, _⟩ := hpath
    have hv_s2 := wide_view_variant proof semantic y1 source.1 hview
    have hpn := prepared_new_split (dig H) sem source.1 ()
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)
    rw [hpn] at hn
    obtain ⟨r, _, hn⟩ := Relation.bind_ok_inv _ _ _ hn
    cases r with
    | Err e => simp at hn
    | Ok s =>
      unfold preparedFinish at hn
      obtain ⟨g', _, hn⟩ := Relation.bind_ok_inv _ _ _ hn
      obtain ⟨rc, _, hn⟩ := Relation.bind_ok_inv _ _ _ hn
      cases rc with
      | Err e => simp at hn
      | Ok cl =>
        have ep := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hn)).1
        rw [← ep]; exact hv_s2
  have hwts := hweights_proved ContractNe ContractUnwrap D X pub proof H mpub parsed p g q i ctx
  obtain ⟨m33, lam33, st33, fclaim, frhs, rounds, hrlen, hrow33, hdec33, hfclaim, hfrhs, hrows, hcheck⟩ := finalPart
  obtain ⟨raw33, m33', c33, hraw33, hrow33', _, hobs33⟩ :=
    FinalRows.context_claims_row D X pub proof H mpub parsed p g q i ctx claim1 sums.rhs2 cclaim1 crhs2 eclaim1' erhs2
  have hraw33_eq : raw33 = codecClaimsBytes claim1 sums.rhs2 :=
    Result.ok_injective (hraw33.symm.trans (claims_bytes_returns claim1 sums.rhs2))
  subst raw33
  obtain ⟨lam_nat, hlam_nat, _, elam_nat⟩ := final_round_scalar_refines H i.state32
    verifier.candidate.one_tx.ROW_CLAIMS (by simp [verifier.candidate.one_tx.ROW_CLAIMS])
    (Array.to_slice (codecClaimsBytes claim1 sums.rhs2))
  have hlam33 := hlam_nat
  simp only [verifier.candidate.one_tx.ROW_CLAIMS] at hlam33
  have hobs_nat : FinalRows.observed H (bytesOf i.state32) 33#u8
      (Array.to_slice (codecClaimsBytes claim1 sums.rhs2)) =
      .ok (TranscriptView.Value.ordinary
        (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact (absQM31 lam_nat)),
        (finalRoundDuplex H i.state32 verifier.candidate.one_tx.ROW_CLAIMS
          (Array.to_slice (codecClaimsBytes claim1 sums.rhs2))).2) := by
    simp only [FinalRows.observed, FinalRows.resumed, transcript.Transcript.resume, bind_tc_eq, bind_ok,
      hlam33, FinalRows.state_roundtrip, verifier.candidate.one_tx.ROW_CLAIMS]
  have hc33_eq : c33 = (TranscriptView.Value.ordinary
      (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact (absQM31 lam_nat)),
      (finalRoundDuplex H i.state32 verifier.candidate.one_tx.ROW_CLAIMS
        (Array.to_slice (codecClaimsBytes claim1 sums.rhs2))).2) :=
    Result.ok_injective (hobs33.symm.trans hobs_nat)
  have hrow_same := Option.some.inj (hrow33.symm.trans hrow33')
  have hchal_same : (TranscriptView.Value.ordinary lam33, st33) = c33 := congrArg Prod.snd hrow_same
  rw [hc33_eq] at hchal_same
  have hlam33_eq : lam33 = algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
      (R0P.SemSource.qm31Sample (finalRoundDuplex H i.state32 verifier.candidate.one_tx.ROW_CLAIMS
        (Array.to_slice (codecClaimsBytes claim1 sums.rhs2))).1) := by
    rw [← elam_nat]
    exact TranscriptView.Value.ordinary.inj (congrArg Prod.fst hchal_same)
  have hst34 : FinalRows.causalState D X mpub (codecModelBytes proof) parsed H 34 =
      (finalRoundDuplex H i.state32 verifier.candidate.one_tx.ROW_CLAIMS
        (Array.to_slice (codecClaimsBytes claim1 sums.rhs2))).2 := by
    have hcs := FinalRows.causal_state_of_entry D X mpub (codecModelBytes proof) parsed H q
      33 (by omega) (.payload m33') c33 hrow33'
    rw [hc33_eq] at hcs
    exact hcs
  obtain ⟨fstate, hsched⟩ := final_schedule_of_model D X pub proof H mpub parsed p g q i ctx
    certificate hcert rounds hrlen hrows
  rw [hst34] at hsched
  have qsame : (fun j : Fin 22 => (⟨(p.queries.val.getD j.val 0#u32).val, hqLt j⟩ : Fin 262144)) = q := by
    funext j; exact Fin.ext (hqVal j)
  have hcheck' : AspisAcceptance.FinalCheck LiteralOpeningView.eK rounds (absE claim1) (absE sums.rhs2)
      (R0P.SemSource.qm31Sample (finalRoundDuplex H i.state32 verifier.candidate.one_tx.ROW_CLAIMS
        (Array.to_slice (codecClaimsBytes claim1 sums.rhs2))).1)
      (absQM31 p.rho) i.data (fun j => ⟨(p.queries.val.getD j.val 0#u32).val, hqLt j⟩) := by
    rw [qsame, er, eclaim1', erhs2, ← hfclaim, ← hfrhs]
    simpa only [hlam33_eq, SelectedChallengeMap.rhoOf, QuadraticAlgebra.algebraMap_re] using hcheck
  have hfinal_ok := final_sumcheck_converse H i.state32 p estate v.final_message certificate
    claim1 sums.rhs2 cclaim1 crhs2 geometry hgeom hqLt cr i.data hfm_cells hfm_canon can.1
    csem cz can.2.2 can.2.1 hwts rounds fstate hsched hcheck'
  -- 6. Merged Merkle
  obtain ⟨qNative, hdecN, hqNative, _⟩ :=
    Merkle.context_native_merkle ContractNe ContractMap ContractAny D X pub proof H mpub parsed p g q i ctx
  have eqN : qNative = q := Option.some.inj (hdecN.symm.trans hqId)
  subst qNative
  obtain ⟨hr0, hr1⟩ := Merkle.context_model_roots ContractNe D X pub proof H mpub parsed p g q i ctx
  have hwire : parsed.wire = proof.val.map byteOf :=
    (AspisOneTx.parseSummed_header _ _ ctx.2.1).2
  have hmerkle_ok := merkle_all_converse ContractAny H proof parsed p q
    hwire hqNative hr0 hr1 authenticated
  have hjoin_merkle : Parser.joinMerkle (dig H) pub proof () .NONE p = .ok (.Ok ()) := by
    rw [Merkle.joinMerkle_folded_root pub proof H parsed p hwire (by omega), hmerkle_ok, bind_ok]
  -- 7. Chain all stages of joinGeometry
  unfold Parser.joinGeometry Parser.joinFolds Parser.joinFoldTest Parser.joinRelation0
    Parser.joinRelation1 Parser.joinFinal
  simp! only [verifier.candidate.one_tx.Hook.note, hgeomQ,
    Parser.offset_openings, Parser.packed_off_nodes,
    hopen_idx, hsums, hfold_ne, hv_rel, ha0, hclaim0, ha1,
    hclaim1, hoff_cert, hcert_idx, hfinal_ok, hjoin_merkle,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, Bool.false_eq_true, ite_false]

#check @relation_view_converse
#print axioms relation_view_converse
#check @final_schedule_of_model
#print axioms final_schedule_of_model
#check @joinGeometry_converse
#print axioms joinGeometry_converse
end AspisBlitzRustConvW6
end
