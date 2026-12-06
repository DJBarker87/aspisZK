import AspisBlitzRustCleanFinal

/-! From a model-accepted run to acceptance by the emitted Rust verifier (used by
`AspisBlitzRustNV.rust_verifier_nonvacuous_real`; taken unchanged from AspisBlitzRustCleanNonVac).
Proves:
1. `entryImage_of_positive_contracts`: positive contracts for the opaque entry externals
   (`OptionSliceU8EqPositive`, `ValidateAsq8Positive`) plus the 7-account / 688+55815-byte
   layout and `InputImage` imply `EntryImage c input`.
2. `rustVerdict_true_of_model_accepted`: any accepted model run on an input in `EntryImage c`
   with `EntryTransitionConsistent c`, no Merkle leaf duplicate collision (`¬ Bad`), distinct
   circle points (`¬ CirclePointsCoincide`), the six adopted library rows, and the two positive
   runtime contracts (`VerifierSevenAllocsOK`, `ClaimsBoxOK`) satisfies
   `RustAccepts c H input ∧ rustVerdict H c = true`.
All positive contracts live ONLY as explicit hypotheses of these non-vacuity theorems; none
enter `rust_campaign_soundness_final`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustClean
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConv AspisBlitzRustConvW4 AspisBlitzRustConvW5
open AspisBlitzRustConvW14 AspisBlitzRustConvW15 AspisBlitzRustBad
open AspisBlitzRustFinal AspisBlitzRustAlloc
attribute [local instance] Classical.propDecidable

/-- Positive contract for `Option::<&[u8]>::eq` reflexivity (used by `entry` to check the
4-byte request magic prefix). Stated ONLY as a hypothesis of non-vacuity. -/
def OptionSliceU8EqPositive : Prop :=
  ∀ s : Slice U8,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))
      (some s) (some s) = .ok true

/-- Positive contract for `r1_pool_adapter.owned.validate_asq8` on entry context `c`
(bundling the opaque Solana entry externals `Pubkey.create_program_address`, `Pubkey.eq`,
`Pubkey.new_from_array`, `Pubkey.to_bytes`, `Pubkey.as_ref`, `bpf_loader_upgradeable.id`,
`Slice.first`, `Str.as_bytes`, `Slice.eq`). Stated ONLY as a hypothesis of non-vacuity. -/
def ValidateAsq8Positive (c : EntryContext) (val : r1_pool_adapter.ValidatedAsqa) : Prop :=
  r1_pool_adapter.owned.validate_asq8 c.program_id c.accounts c.data c.current_slot = .ok (.Ok val)

/-- Entry-preflight bridge: under `OptionSliceU8EqPositive` and `ValidateAsq8Positive`,
the 7-account / 688+55815-byte entry layout plus statement validation and `InputImage`
yields `EntryImage c input`. -/
theorem entryImage_of_positive_contracts
    (c : EntryContext) (val : r1_pool_adapter.ValidatedAsqa)
    (pub : Join.Public) (proof : Slice U8) (input : Input)
    (oa0 oa6 : r1_pool_adapter.owned.OwnedAccount) (acc0Data acc6Data : Slice U8)
    (hOptEq : OptionSliceU8EqPositive)
    (hValAsq8 : ValidateAsq8Positive c val)
    (hAccLen : c.accounts.val.length = 7)
    (hMagic : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) c.data
      { «end» := 4#usize } = .ok (some (Array.to_slice
        aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC)))
    (hAcc0 : Slice.index_usize c.accounts 0#usize = .ok oa0)
    (hAcc0Data : r1_pool_adapter.owned.OwnedAccount.data oa0 = .ok (.Ok acc0Data))
    (hAcc6 : Slice.index_usize c.accounts 6#usize = .ok oa6)
    (hAcc6Data : r1_pool_adapter.owned.OwnedAccount.data oa6 = .ok (.Ok acc6Data))
    (hProofLen : val.proof_length = 55815#usize)
    (hAcc0Len : acc0Data.val.length = 56503)
    (hProofSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      acc0Data { start := 688#usize, «end» := 56503#usize } = .ok proof)
    (hValidStmt : aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      val.statement = .ok (.Ok ()))
    (hSemPub : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public
      val.statement = .ok pub)
    (hImg : InputImage pub proof input) :
    EntryImage c input := by
  refine ⟨val.statement, pub, proof, ?_, hImg⟩
  unfold ValidateAsq8Positive at hValAsq8
  unfold entry
  dsimp only
  have hlen7 : Slice.len c.accounts = 7#usize := by
    apply UScalar.val_eq_imp
    simpa [Slice.len] using hAccLen
  have hidx_magic : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC () =
      .ok (Array.to_slice
        aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC) := by
    simp! only [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
      core.slice.index.SliceIndexRangeFullSlice.index]
  have hne_magic : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      (some (Array.to_slice
        aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC))
      (some (Array.to_slice
        aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC)) =
      .ok false := by
    change (do let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq
                 (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))
                 (some (Array.to_slice
                   aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC))
                 (some (Array.to_slice
                   aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC))
               Result.ok (!b)) = .ok false
    rw [hOptEq]
    simp only [bind_tc_eq, bind_ok]
    rfl
  have hAfterstate :
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = .ok 688#usize := by
    rw [aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES,
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES]
    exact Parser.usize_add_result _ _ _ (by decide)
  have hadd : Usize.checked_add 688#usize 55815#usize = some 56503#usize :=
    AspisRefine.Messages.checked_add_small 688#usize 55815#usize (by scalar_tac)
  have hlen0 : Slice.len acc0Data = 56503#usize := by
    apply UScalar.val_eq_imp
    simpa [Slice.len] using hAcc0Len
  simp! only [hlen7, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hMagic, bind_tc_eq, pure_tc_eq, bind_ok, hidx_magic, hne_magic, hValAsq8,
    core.result.Result.Insts.CoreOpsTry.branch,
    hAcc0, hAcc0Data, hAcc6, hAcc6Data,
    hAfterstate, hProofLen, hadd, lift,
    hlen0, hValidStmt, core.result.Result.map_err,
    Parser.packed_proof_bytes, hSemPub, hProofSlice]

/-- Non-vacuity reduction: any accepted model run on an input in `EntryImage c` with
consistent transition, no Merkle leaf duplicate collision, distinct circle points,
the six adopted library rows, and the two positive runtime contracts (`VerifierSevenAllocsOK`,
`ClaimsBoxOK`) is accepted by the emitted Rust verifier (`rustVerdict H c = true`). -/
theorem rustVerdict_true_of_model_accepted
    (D : LiteralByteProtocol.Decoder)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hAlloc : VerifierSevenAllocsOK)
    (hBox : ClaimsBoxOK)
    (c : EntryContext) (H : Bytes → State) (input : Input)
    (himg : EntryImage c input)
    (hcons : EntryTransitionConsistent c)
    (hnbad : ¬ Bad D (AspisRows40.Protocol.protocol D).extract c H input)
    (hncoinc : ¬ AspisBlitzRustBad.CirclePointsCoincide H input)
    (hmodel : Transport.ModelAccepts D H input) :
    RustAccepts c H input ∧ rustVerdict H c = true := by
  let X := (AspisRows40.Protocol.protocol D).extract
  obtain ⟨s, pub, proof, hci, hinput_img⟩ := himg
  have hF1 : callerFilter c = false := by
    unfold callerFilter
    exact decide_eq_false (not_not.mpr ⟨input, ⟨s, pub, proof, hci, hinput_img⟩⟩)
  obtain ⟨s', pub', proof', hvalid, hsem_pub, hpair⟩ :=
    entry_success (fun s pub proof => .ok (.Ok (s, pub, proof)))
      c.program_id c.accounts c.data c.current_slot (s, pub, proof) hci
  have heq : (s', pub', proof') = (s, pub, proof) :=
    core.result.Result.Ok.inj (Result.ok_injective hpair)
  have hs_eq : s' = s := (Prod.mk.inj heq).1
  have hpub_eq : pub' = pub := (Prod.mk.inj (Prod.mk.inj heq).2).1
  rw [hs_eq] at hvalid hsem_pub
  rw [hpub_eq] at hsem_pub
  have hpre : PublicPre pub := ⟨s, hvalid, hsem_pub⟩
  have hcons_pub : ∀ sp,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = .ok sp →
      TransitionConsistent sp := fun sp hsp => hcons s pub proof sp hci hsp
  have hncoinc_at : ∀ source, Parser.packedBufferedParsePath proof source →
      ¬ CirclePointsCoincideAt H pub source.2 := by
    intro source hbuf hco
    have hco_img : CirclePointsCoincide H (callerImage input c) :=
      circlePointsCoincide_of_w15 ContractNe ContractUnwrap input c H hF1
        ⟨s, pub, proof, source, hci, hbuf, hco⟩
    obtain ⟨s2, pub2, proof2, hci2, hinput_img2⟩ := callerImage_spec input c hF1
    have e2 : (Result.ok (core.result.Result.Ok (s, pub, proof)) :
        Result (core.result.Result CallerInputs solana_program_error.ProgramError)) =
        Result.ok (core.result.Result.Ok (s2, pub2, proof2)) := hci.symm.trans hci2
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at e2
    obtain ⟨_, rfl, rfl⟩ := e2
    obtain ⟨mpub1, _, hpub1, _, hst1, hstmt1, _⟩ := hinput_img
    obtain ⟨mpub2, _, hpub2, _, hst2, hstmt2, _⟩ := hinput_img2
    have hmp : mpub2 = mpub1 := Option.some.inj (Result.ok_injective (hpub2.symm.trans hpub1))
    have hst : (callerImage input c).stored = input.stored := hst2.trans hst1.symm
    have hstm : (callerImage input c).statement = input.statement := by
      rw [hstmt2, hmp, ← hstmt1]
    apply hncoinc
    unfold AspisBlitzRustBad.CirclePointsCoincide at hco_img ⊢
    rw [hst, hstm] at hco_img
    exact hco_img
  have hvh := verify_hooked_converse_off_clean D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone hAlloc hBox c H pub proof input
    hpre hcons_pub hinput_img hnbad hncoinc_at hmodel
  obtain ⟨out, hout⟩ := AspisBlitzRustConvW9.emit_result_converse ContractNe s hvalid
  have hfin : finish (dig H) s pub proof = .ok (.Ok out) := by
    unfold finish verifier.candidate.one_tx.verify_unobserved
    simp! only [hvh, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_eq, bind_ok, hout]
  have hcap : captureFinish (dig H) s pub proof = .ok (.Ok (s, pub, proof, out)) := by
    simp only [captureFinish, hfin, bind_ok]
  have hobs : observed (dig H) c = .ok (.Ok (s, pub, proof, out)) :=
    AspisBlitzRustConvW12.entry_of_callerInputs (captureFinish (dig H)) c s pub proof
      (s, pub, proof, out) hci hcap
  have hacc : RustAccepts c H input := ⟨(s, pub, proof, out), hobs, hinput_img⟩
  refine ⟨hacc, ?_⟩
  rw [rustVerdict_image c H input ⟨s, pub, proof, hci, hinput_img⟩]
  exact decide_eq_true hacc

#print axioms rustVerdict_true_of_model_accepted

end AspisBlitzRustClean
end
