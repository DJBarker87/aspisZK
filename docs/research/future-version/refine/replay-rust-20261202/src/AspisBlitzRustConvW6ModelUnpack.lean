import AspisBlitzRustConvW5Caller
import AspisDigSemanticRecordState

/-! Stage 1A of the assembly: unpack `ModelAccepts D H input` on an `InputImage`
into the exact model-verifier components (guard, reached parse, queries, Merkle,
input, arithmetic `verifyS`), construct the allocated parser cut (`parse_packed_shape`,
`canonical_scan`, `prepare_packed` = `preparePackedAfterPrefix`) under the proposed
25,015-byte allocation row, and construct `r1_wire.Prefix.validated_record` for
every semantic/circle row `row < 27`. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW6
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join
open AspisRefine.Semantic AspisRefine.SemanticTranscript
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustConv AspisBlitzRustConvW4 AspisBlitzRustConvW5

/-- Unpack model acceptance on an `InputImage` into the exact components of
`AspisOneTx.dV_aspis` on the causal transcript `Messages.transcript`. -/
theorem model_accepts_details
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State) (input : Input)
    (himg : InputImage pub proof input)
    (haccept : Transport.ModelAccepts D H input) :
    ∃ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) ∧
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
      let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
      OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧
      tr.rounds.length = 40 ∧
      ∃ q i,
        AspisOneTx.parseReachedS (codecModelBytes proof) tr = some parsed ∧
        queries (AspisOneTx.take33 tr) = some q ∧
        (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true ∧
        OraclePortStoredDecisionDraftC4.input parsed q (AspisOneTx.take33 tr) = some i ∧
        AspisOneTx.verifyS (typedRows parsed q tr) i = true := by
  obtain ⟨mpub, parsed, hpub, hp, hstored, hstmt, hsame⟩ := himg
  have haccept' : Transport.ModelAccepts D H
      { stored := codecModelBytes proof, statement := mpub,
        proof := Messages.msgsOf D X mpub (codecModelBytes proof) parsed H } :=
    (Join.model_accepts_off33 D H input _ hstored hstmt (fun j hj => by
      dsimp only
      rw [Messages.msgsOf_off33 D X mpub (codecModelBytes proof) parsed H j hj]
      exact hsame j hj)).mp haccept
  unfold Transport.ModelAccepts AspisR33.HitMass.verifier at haccept'
  rw [AspisR33.Decision.verifier_eval] at haccept'
  dsimp only at haccept'
  rw [AspisR33.Correspondence.decision_eq] at haccept'
  change (eval H (AspisOneTx.dV_aspis (codecModelBytes proof)
    (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) _)).2 = true at haccept'
  unfold AspisOneTx.dV_aspis at haccept'
  split at haccept'
  · rename_i hguard
    cases hpr : AspisOneTx.parseReachedS (codecModelBytes proof)
        (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) with
    | none => simp [hpr, eval] at haccept'
    | some p =>
      rw [hpr] at haccept'
      have ep : p = parsed := Option.some.inj ((AspisOneTx.parsedS _ _ p hpr).1.symm.trans hp)
      subst p
      cases hq : queries (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) with
      | none => simp [hq, eval] at haccept'
      | some q =>
        rw [hq] at haccept'
        simp only [eval_bind, eval] at haccept'
        cases hmerkle : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 with
        | false => simp [hmerkle] at haccept'
        | true =>
          rw [hmerkle, Bool.true_and] at haccept'
          unfold AspisOneTx.arithmeticS at haccept'
          cases hi : OraclePortStoredDecisionDraftC4.input parsed q
              (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) with
          | none => simp [hi] at haccept'
          | some i =>
            rw [hi] at haccept'
            exact ⟨mpub, parsed, hpub, hp, hguard.1, hguard.2, q, i, hpr, hq, hmerkle, hi, haccept'⟩
  · simp [eval] at haccept'

/-- From `parseSummed`, construct header/scan acceptance and the allocated
parser cut for `prepare_packed` under the proposed 25,015-byte allocation row. -/
theorem parseSummed_source_cut
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (alloc : ProposedVerifierTryReserveExactSuccess25015)
    (proof : Slice U8) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed) :
    verifier.candidate.one_tx.parse_packed_shape proof = .ok (.Ok ()) ∧
    verifier.candidate.canonical_scan proof = .ok (.Ok ()) ∧
    ∃ scratch source,
      aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8 = .ok (.Ok scratch) ∧
      Parser.packedAllocatedParsePath proof scratch source ∧
      Parser.abstractPackedParsed proof source = parsed ∧
      ∀ (H : Bytes → State) (pub : Join.Public) (g : Array aspis_core.field.wide_exact.WideExact 29#usize),
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE g =
          Parser.preparePackedAfterPrefix (dig H) pub () .NONE g source := by
  obtain ⟨scratch, hscratch, _⟩ := filled_success 25015 alloc ContractReserve
    .byte core.marker.CopyU8 14759#usize 0#u8 rfl (by decide)
  have hp' : AspisOneTx.parseSummed (Parser.modelBytes proof) = some parsed := hp
  obtain ⟨source, hcut, habs⟩ := (Parser.allocated_cut_parse_iff ContractNe proof scratch
    (Parser.filled_scratch_length scratch hscratch) parsed).mpr hp'
  refine ⟨hcut.1, hcut.2.1, scratch, source, hscratch, hcut, habs, ?_⟩
  intro H pub g
  exact Parser.prepare_packed_allocated_cut (dig H) pub proof () .NONE g scratch source hscratch hcut

/-- Every semantic/circle row `row < 27` succeeds in `r1_wire.Prefix.validated_record`
and returns `⟨row, recordAt p row⟩`. -/
theorem validated_record_converse (p : r1_wire.Prefix) (row : U8) (hrow : row.val < 27) :
    r1_wire.Prefix.validated_record p row = .ok (.Ok ⟨row, recordAt p row⟩) := by
  unfold r1_wire.Prefix.validated_record r1_wire.Prefix.record
  simp only [lift, bind_ok]
  have hlt : ¬ (row ≥ 27#u8) := by scalar_tac
  rw [ite_eq_right hlt]
  have hcast : (UScalar.cast .Usize row).val = row.val := by scalar_tac
  have hidx : Array.index_usize p.records (UScalar.cast .Usize row) = .ok (recordAt p row) := by
    unfold Array.index_usize recordAt
    have hl : row.val < p.records.val.length := by simpa using hrow
    have hget : p.records.val[row.val]? = some (p.records.val[row.val]'hl) :=
      List.getElem?_eq_getElem hl
    simp only [Array.getElem?_Usize_eq, hcast, hget, Option.getD_some]
  simp only [hidx, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

#check @model_accepts_details
#print axioms model_accepts_details
#check @parseSummed_source_cut
#print axioms parseSummed_source_cut
#check @validated_record_converse
#print axioms validated_record_converse
end AspisBlitzRustConvW6
end
