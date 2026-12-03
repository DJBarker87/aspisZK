import AspisBlitzRustConvW6Tail
import AspisBlitzRustConvW6Claims
import AspisBlitzRustConvW9Emit

/-! Target 4: Full verifier converse assembly (`verify_hooked_converse_of_semantic`),
`ConverseOffFilter` with `Bad' = False`, and `rust_model_verdict_eq_off_of_semantic`
from the proved W6 stages (`W6ModelUnpack`, `W6Claims`, `W6Prepared`, `W6Tail`),
reducing the entire open `ConverseOffFilter` residual to two exact, small named
sub-residuals: `SemanticVerifyUnobservedConverse` (joining the already-proved
begin/rounds/claims/circle converses across `verify_finish_unobserved`) and the
oracle-free `EmitResultSucceeds` (adapter result emission after verification). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW12
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Relation AspisRefine.Messages
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustConv AspisBlitzRustConvW4 AspisBlitzRustConvW5 AspisBlitzRustConvW6
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

/-- Named open sub-residual (not assumed, not adopted): constructing
`r1_semantic.verify_unobserved` success from the model guard, equation endpoint,
and the two named owner proposals. Rows 0-14 (`W4Begin`), rows 15-24 (`W5Rounds`),
row 25 `claims` (`W6Claims`), and circle rows 25/26 (`W4Semantic`) are already proved;
only the remaining `verify_finish_unobserved` arithmetic / `EqualCirclePoints` join
stays inside this named residual. -/
def SemanticVerifyUnobservedConverse (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) : Prop :=
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
  AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  AspisContracts.TrustedStd.rangeClone →
  ProposedVerifierTryReserveExactSuccess25015 →
  ProposedClaimsBoxArray3Success →
  ∀ (H : Bytes → State) (pub : Join.Public) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (parsed : Parsed) (source : verifier.View × r1_wire.Prefix)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs),
    PublicPre pub →
    Semantic.absPublic pub = .ok (some mpub) →
    AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
    Parser.packedBufferedParsePath proof source →
    Parser.abstractPackedParsed proof source = parsed →
    let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) →
    queries (AspisOneTx.take33 tr) = some q →
    OraclePortStoredDecisionDraftC4.input parsed q (AspisOneTx.take33 tr) = some i →
    AspisOneTx.verifyS (typedRows parsed q tr) i = true →
    ∃ sem, r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem)

/-- Named open oracle-free sub-residual: every statement accepted by the adapter's
validator succeeds in `r1_pool_adapter.emit_result`. -/
def EmitResultSucceeds : Prop :=
  ∀ s : Statement,
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1 s =
      .ok (.Ok ()) →
    ∃ out, r1_pool_adapter.emit_result s = .ok (.Ok out)

/-- Full `verify_hooked` converse assembled from `W6ModelUnpack`, `W6Prepared`,
`W6Tail`, and the named semantic sub-residual. -/
theorem verify_hooked_converse_of_semantic
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : ProposedVerifierTryReserveExactSuccess25015)
    (box3 : ProposedClaimsBoxArray3Success)
    (hsem_conv : SemanticVerifyUnobservedConverse D X)
    (c : EntryContext) (H : Bytes → State)
    (pub : Join.Public) (proof : Slice U8) (input : Input)
    (hpre : PublicPre pub)
    (himg : InputImage pub proof input)
    (hnbad : ¬ Bad D X c H input)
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
    parseSummed_source_cut ContractNe ContractReserve alloc proof parsed hp
  have hbuf : Parser.packedBufferedParsePath proof source :=
    Parser.allocated_cut_buffered proof scratch source hcut
  obtain ⟨sem, hsem⟩ := hsem_conv ContractNe ContractMap ContractUnwrap ContractReserve ContractClone
    alloc box3 H pub mpub proof parsed source q i hpre hpub hp hbuf habs hguard hq hi hverifyS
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
  have hgeom_ok := joinGeometry_converse ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve alloc D X pub proof H mpub parsed p g q i ctx hmerkle hclean hverifyS
  rw [Parser.verify_hooked_stages]
  unfold Parser.verifyHookedStages Parser.joinScan Parser.joinPrepare
  simp! only [hshape, hscan, verifier.candidate.one_tx.Hook.note, hprep_ok, hgeom_ok,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, uncurry]

/-- If the oracle-free preflight `callerInputs c` produces `(s, pub, proof)`, then
running `entry next` on `c` returns `next s pub proof`. -/
theorem entry_of_callerInputs {α : Type}
    (next : Statement → Join.Public → Slice U8 → Result (core.result.Result α solana_program_error.ProgramError))
    (c : EntryContext) (s : Statement) (pub : Join.Public) (proof : Slice U8) (out : α)
    (hci : callerInputs c = .ok (.Ok (s, pub, proof)))
    (hnext : next s pub proof = .ok (.Ok out)) :
    entry next c.program_id c.accounts c.data c.current_slot = .ok (.Ok out) := by
  unfold callerInputs entry at hci
  dsimp only at hci
  unfold entry
  dsimp only
  split at hci
  · simp at hci
  · rename_i h1
    rw [ite_eq_right h1]
    rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨magic, hmagic, hci⟩ := hci
    rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨request, hrequest, hci⟩ := hci
    rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨bad, hbad, hci⟩ := hci
    rw [hmagic, bind_ok, hrequest, bind_ok, hbad, bind_ok]
    split at hci
    · simp at hci
    · rename_i h2
      rw [ite_eq_right h2]
      rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨validated, hvalidated, hci⟩ := hci
      rw [hvalidated, bind_ok]
      cases validated with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at hci
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err, bind_ok] at hci ⊢
        rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨a0, ha0, hci⟩ := hci
        rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨pdr, hpdr, hci⟩ := hci
        rw [ha0, bind_ok, hpdr, bind_ok]
        cases pdr with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.result.Result.map_err,
          r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
          r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
          bind_ok, Result.ok.injEq, reduceCtorEq] at hci
        | Ok proof_data =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err, bind_ok] at hci ⊢
          rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨a6, ha6, hci⟩ := hci
          rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨cr, hcr, hci⟩ := hci
          rw [ha6, bind_ok, hcr, bind_ok]
          cases cr with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.result.Result.map_err,
            r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
            r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
            bind_ok, Result.ok.injEq, reduceCtorEq] at hci
          | Ok checkpoint_data =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err, bind_ok] at hci ⊢
            rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨start, hstart, hci⟩ := hci
            rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨endopt, hend, hci⟩ := hci
            rw [hstart, bind_ok, hend, bind_ok]
            cases endopt with
            | none => simp at hci
            | some stop =>
              dsimp only at hci ⊢
              split at hci
              · simp at hci
              · rename_i h3
                rw [ite_eq_right h3]
                rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨valid, hvalid, hci⟩ := hci
                rw [hvalid, bind_ok]
                cases valid with
                | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, core.result.Result.map_err,
                  r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
                  r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
                  bind_ok, Result.ok.injEq, reduceCtorEq] at hci
                | Ok u =>
                  cases u
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err, bind_ok] at hci ⊢
                  rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨n, hn, hci⟩ := hci
                  rw [hn, bind_ok]
                  split at hci
                  · simp at hci
                  · rename_i h4
                    rw [ite_eq_right h4]
                    rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨pub', hpub', hci⟩ := hci
                    rw [Parser.bind_eq_ok_iff] at hci; obtain ⟨proof', hproof', hci⟩ := hci
                    rw [hpub', bind_ok, hproof', bind_ok]
                    have heq := core.result.Result.Ok.inj (Result.ok_injective hci)
                    obtain ⟨rfl, h2'⟩ := Prod.mk.inj heq
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
                    exact hnext

/-- `ConverseOffFilter` (with `Bad' = False`) reduced to the two named proposals
and the two small named sub-residuals (`SemanticVerifyUnobservedConverse` and `EmitResultSucceeds`). -/
theorem converseOffFilter_of_semantic
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (box3 : ProposedClaimsBoxArray3Success)
    (hsem_conv : SemanticVerifyUnobservedConverse D X) :
    ConverseOffFilter D X callerFilter (callerImage d) (fun _ _ => False) := by
  intro ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone alloc
    c H _ himg hnbad _ hmodel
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
  have hvh := verify_hooked_converse_of_semantic D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone alloc box3 hsem_conv c H pub proof (callerImage d c)
    hpre hinput_img hnbad hmodel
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

/-- Verdict equality off `callerFilter` and `Stage2.Bad`, with NO `Bad'` event,
under the six adopted rows, the two named owner proposals, and the two small
named sub-residuals (`SemanticVerifyUnobservedConverse`, `EmitResultSucceeds`). -/
theorem rust_model_verdict_eq_off_of_semantic
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : ProposedVerifierTryReserveExactSuccess25015)
    (box3 : ProposedClaimsBoxArray3Success)
    (hsem_conv : SemanticVerifyUnobservedConverse D X)
    (c : EntryContext) (H : Bytes → State)
    (hS : callerFilter c = false) (hb : ¬ Bad D X c H (callerImage d c)) :
    rustVerdict H c = (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (callerImage d c))).2 :=
  rust_model_verdict_eq_off_of_converse D X callerFilter (callerImage d) (fun _ _ => False)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone alloc
    (converseOffFilter_of_semantic D X d box3 hsem_conv)
    c H hS (callerImage_spec d c hS) hb not_false

#check @SemanticVerifyUnobservedConverse
#check @EmitResultSucceeds
#check @verify_hooked_converse_of_semantic
#print axioms verify_hooked_converse_of_semantic
#check @converseOffFilter_of_semantic
#print axioms converseOffFilter_of_semantic
#check @rust_model_verdict_eq_off_of_semantic
#print axioms rust_model_verdict_eq_off_of_semantic
end AspisBlitzRustConvW12
end
