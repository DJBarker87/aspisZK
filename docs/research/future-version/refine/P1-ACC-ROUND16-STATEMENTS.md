# Round 16 — declarations and printed statements

## AspisPaymentConcrete.lean

docs/research/future-version/lean/refine/AspisPaymentConcrete.lean:30
```lean
theorem accounts_transport (dc : DataCells) (lc : LamportCells)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) :
    (accountsToVerifier dc lc accounts).val = accounts.val.map (accountToVerifier dc lc)
```

docs/research/future-version/lean/refine/AspisPaymentConcrete.lean:35
```lean
theorem account_transport (dc : DataCells) (lc : LamportCells)
    (a : AspisX2.solana_account_info.AccountInfo) :
    (accountToVerifier dc lc a).key = a.key ∧
    (accountToVerifier dc lc a).owner = a.owner ∧
    (accountToVerifier dc lc a).is_signer = a.is_signer ∧
    (accountToVerifier dc lc a).is_writable = a.is_writable ∧
    (accountToVerifier dc lc a).executable = a.executable ∧
    (accountToVerifier dc lc a).rent_epoch = a.rent_epoch ∧
    (accountToVerifier dc lc a).data = dc a.data ∧
    (accountToVerifier dc lc a).lamports = lc a.lamports
```

docs/research/future-version/lean/refine/AspisPaymentConcrete.lean:61
```lean
theorem cpi_entry_projection (dc : DataCells) (lc : LamportCells)
    (infos : Slice AspisX2.solana_account_info.AccountInfo) :
    (paymentCpiEntry dc lc infos).val = (infos.val.take 7).map (fun a =>
      { accountToVerifier dc lc a with is_signer := false, is_writable := false })
```

docs/research/future-version/lean/refine/AspisPaymentConcrete.lean:86
```lean
theorem concrete_of_execution (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (bytes : Array U8 792#usize) (resultData : alloc.vec.Vec U8)
    (hp : AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc accounts)
      instruction.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc accounts)
      instruction.data.slice = .ok (.Ok ()))
    (visible : resultData.slice.val = bytes.val) :
    ConcreteVerifierAccepts dc lc instruction accounts (some (instruction.program_id,resultData))
```

docs/research/future-version/lean/refine/AspisPaymentConcrete.lean:101
```lean
theorem concrete_stage2 (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) (returned : AspisX2.InvocationReturnData)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ bytes, AspisX1.r1_pool_adapter.owned.stage2 instruction.program_id
      (paymentCpiEntry dc lc accounts) instruction.data.slice = .ok (.Ok bytes)
```

Exact compiler stdout (every hypothesis printed):
```text
AspisRefine.Payment.concrete_of_execution : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (instruction : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo)
  (bytes : Aeneas.Std.Array.{0} Aeneas.Std.U8 792#usize) (resultData : Aeneas.Std.alloc.vec.Vec.{0} Aeneas.Std.U8)
  (hp :
    Eq.{1}
      (AspisX1.r1_pool_adapter.process instruction.program_id (AspisRefine.Payment.paymentCpiEntry dc lc accounts)
        (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data))
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} (Option.some.{0} bytes))))
  (h :
    Eq.{1}
      (AspisX1.process_r1_cost_probe_instruction instruction.program_id
        (AspisRefine.Payment.paymentCpiEntry dc lc accounts) (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data))
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())))
  (visible : Eq.{1} ↑(Aeneas.Std.alloc.vec.Vec.slice.{0} resultData) ↑bytes),
  AspisRefine.Payment.ConcreteVerifierAccepts dc lc instruction accounts
    (Option.some.{0} (Prod.mk.{0, 0} instruction.program_id resultData))
'AspisRefine.Payment.accounts_transport' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_pubkey.Pubkey,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1}]
'AspisRefine.Payment.cpi_entry_projection' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_pubkey.Pubkey,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1}]
'AspisRefine.Payment.account_transport' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1}]
'AspisRefine.Payment.concrete_of_execution' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
'AspisRefine.Payment.concrete_stage2' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]

```

## AspisPaymentJoin.lean

docs/research/future-version/lean/refine/AspisPaymentJoin.lean:39
```lean
theorem payment_join {R : Type}
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (H : Bytes → State) (digest : AspisContracts.RuntimeSha256Value.digest H)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan created runtime1 runtime2 verified master image
      b selected metas infos sent returned common statement,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      (((ConcreteVerifierAccepts dc lc) {program_id := selected,accounts := metas,data := sent}
        infos (some (selected,returned)) ∧
        ∃ owned current, ∃ (bytes : Array U8 792#usize),
          paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned,current) ∧
          AspisX1.r1_pool_adapter.owned.stage2_owned selected owned sent.slice current = .ok (.Ok bytes) ∧
          ∃ input, AspisRefine.Stage2.RustAccepts ⟨selected,owned,sent.slice,current⟩ H input ∧
            (Transport.ModelAccepts D H input ∨ AspisRefine.Stage2.Bad D X ⟨selected,owned,sent.slice,current⟩ H input)) ∧
        (∃ owned slot, ∃ (bytes : Array U8 792#usize) (resultData : alloc.vec.Vec U8),
    ∃ request validated pub proofData proofSlice,
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned,slot) ∧
      AspisX1.r1_pool_adapter.owned.stage2_owned selected owned sent.slice slot = .ok (.Ok bytes) ∧
      (some (selected,returned) : AspisX2.InvocationReturnData) = some (selected,resultData) ∧ resultData.slice.val = bytes.val ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 sent.slice = .ok (.Ok request) ∧
      AspisX1.r1_pool_adapter.owned.validate_asq8 selected owned sent.slice slot = .ok (.Ok validated) ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      AspisRefine.Adapter.semanticPayout pub = AspisRefine.Adapter.requestStatement request ∧
      Aeneas.Std.core.slice.index.Slice.index (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 (AspisRefine.Adapter.statementResult validated.statement) = .ok (.Ok bytes) ∧
      AspisX1.set_return_data_v1 (Array.to_slice bytes) = .ok () ∧ bytes.val.length = 792)) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan) ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok image ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
      (∀ p, plan = some p → ∃ pub,
        statement = .Withdrawal common pub ∧
        solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
        p.amount.val = pub.amount.val ∧
        ∃ (tokens : Slice solana_account_info.AccountInfo)
          (vs ds : Slice U8 × vault.LegacyTokenAccountV1),
          vault.parse_legacy_token_account_v1 vs.1 = .ok (.Ok vs.2) ∧
          vault.parse_legacy_token_account_v1 ds.1 = .ok (.Ok ds.2) ∧
          vs.2.amount.val + pub.amount.val = p.vault_before.val ∧
          ds.2.amount.val = p.destination_before.val + pub.amount.val ∧
          vault.validate_exact_withdrawal_delta_v1 tokens p vs.1 ds.1 = .ok (.Ok ()))
```

Exact compiler stdout (every hypothesis printed):
```text
AspisRefine.Payment.payment_join : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
  (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap) (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
  (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
  (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
  (ContractClone : AspisContracts.TrustedStd.rangeClone) {R : Type} (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (inst : AspisX2.processor.PoolCpiRuntimeV1.{0} R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime runtimeOut : R) (host hostOut : AspisX2.pair_forest.SolanaPairForestTerminalHostV1)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (digest : AspisContracts.RuntimeSha256Value.digest H)
  (h :
    Eq.{1}
      (AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1.{0, 0} inst
        AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1 program
        accounts data slot rent runtime host)
      (Aeneas.Std.Result.ok.{0}
        (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) (Prod.mk.{0, 0} runtimeOut hostOut)))),
  ∃ inputs layout marker plan created runtime1 runtime2 verified master image b selected metas infos sent returned
    common statement,
    Eq.{1} (AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} inputs)) ∧
      Eq.{1} (AspisRefine.Pool.payoutEncode inputs.request (AspisRefine.Pool.requestPayout inputs.request))
          (Option.some.{0} b) ∧
        Eq.{1} (AspisRefine.Pool.payoutDecode b) (Option.some.{0} (AspisRefine.Pool.requestPayout inputs.request)) ∧
          Eq.{1} ↑(Aeneas.Std.alloc.vec.Vec.slice.{0} sent) ↑b ∧
            ((AspisRefine.Payment.ConcreteVerifierAccepts dc lc
                    { program_id := selected, accounts := metas, data := sent } infos
                    (Option.some.{0} (Prod.mk.{0, 0} selected returned)) ∧
                  ∃ owned current bytes,
                    Eq.{1} (AspisRefine.Payment.paymentOwnedEntry (AspisRefine.Payment.paymentCpiEntry dc lc infos))
                        (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} owned current)) ∧
                      Eq.{1}
                          (AspisX1.r1_pool_adapter.owned.stage2_owned selected owned
                            (Aeneas.Std.alloc.vec.Vec.slice.{0} sent) current)
                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
                        ∃ input,
                          AspisRefine.Stage2.RustAccepts
                              { program_id := selected, accounts := owned,
                                data := Aeneas.Std.alloc.vec.Vec.slice.{0} sent, current_slot := current }
                              H input ∧
                            (AspisRefine.Transport.ModelAccepts D H input ∨
                              AspisRefine.Stage2.Bad D X
                                { program_id := selected, accounts := owned,
                                  data := Aeneas.Std.alloc.vec.Vec.slice.{0} sent, current_slot := current }
                                H input)) ∧
                ∃ owned slot bytes resultData request validated pub proofData proofSlice,
                  Eq.{1} (AspisRefine.Payment.paymentOwnedEntry (AspisRefine.Payment.paymentCpiEntry dc lc infos))
                      (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} owned slot)) ∧
                    Eq.{1}
                        (AspisX1.r1_pool_adapter.owned.stage2_owned selected owned
                          (Aeneas.Std.alloc.vec.Vec.slice.{0} sent) slot)
                        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
                      Eq.{1} (Option.some.{0} (Prod.mk.{0, 0} selected returned))
                          (Option.some.{0} (Prod.mk.{0, 0} selected resultData)) ∧
                        Eq.{1} ↑(Aeneas.Std.alloc.vec.Vec.slice.{0} resultData) ↑bytes ∧
                          Eq.{1}
                              (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
                                (Aeneas.Std.alloc.vec.Vec.slice.{0} sent))
                              (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} request)) ∧
                            Eq.{1}
                                (AspisX1.r1_pool_adapter.owned.validate_asq8 selected owned
                                  (Aeneas.Std.alloc.vec.Vec.slice.{0} sent) slot)
                                (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} validated)) ∧
                              Eq.{1} validated.statement.semantic_public (Aeneas.Std.Result.ok.{0} pub) ∧
                                Eq.{1} (AspisRefine.Adapter.semanticPayout pub)
                                    (AspisRefine.Adapter.requestStatement request) ∧
                                  Eq.{1}
                                      (Aeneas.Std.core.slice.index.Slice.index.{0, 0, 0}
                                        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.{0} Aeneas.Std.U8)
                                        proofData (Aeneas.Std.core.ops.range.Range.mk.{0} 688#usize 56503#usize))
                                      (Aeneas.Std.Result.ok.{0} proofSlice) ∧
                                    Eq.{1}
                                        (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
                                          AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice ())
                                        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
                                      Eq.{1}
                                          (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1
                                            (AspisRefine.Adapter.statementResult validated.statement))
                                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
                                        Eq.{1} (AspisX1.set_return_data_v1 (Aeneas.Std.Array.to_slice.{0} bytes))
                                            (Aeneas.Std.Result.ok.{0} ()) ∧
                                          Eq.{1} (List.length.{0} ↑bytes) 792) ∧
              Eq.{1} (AspisRefine.Pool.terminalStatement common inputs.request.public)
                  (Aeneas.Std.Result.ok.{0} statement) ∧
                Eq.{1}
                    (AspisX2.pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master
                      inputs.request layout.token_start inputs.hints)
                    (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} plan)) ∧
                  Eq.{1}
                      (AspisX2.pair_forest.settle_terminal_withdrawal_v1.{0} inst runtime1 accounts master
                        layout.token_start plan)
                      (Aeneas.Std.Result.ok.{0}
                        (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) runtime2)) ∧
                    Eq.{1} (AspisX2.nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker)
                        (Aeneas.Std.Result.ok.{0} image) ∧
                      Eq.{1}
                          (AspisX2.pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image
                            created)
                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
                        ∀ (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1),
                          Eq.{1} plan (Option.some.{0} p) →
                            ∃ pub,
                              Eq.{1} statement
                                  (AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.Withdrawal
                                    common pub) ∧
                                Eq.{1} (AspisX2.solana_pubkey.Pubkey.new_from_array pub.destination_token_account)
                                    (Aeneas.Std.Result.ok.{0} p.destination) ∧
                                  Eq.{1} ↑p.amount ↑pub.amount ∧
                                    ∃ tokens vs ds,
                                      Eq.{1} (AspisX2.vault.parse_legacy_token_account_v1 vs.1)
                                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} vs.2)) ∧
                                        Eq.{1} (AspisX2.vault.parse_legacy_token_account_v1 ds.1)
                                            (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ds.2)) ∧
                                          Eq.{1} (HAdd.hAdd.{0, 0, 0} ↑vs.2.amount ↑pub.amount) ↑p.vault_before ∧
                                            Eq.{1} (↑ds.2.amount)
                                                (HAdd.hAdd.{0, 0, 0} ↑p.destination_before ↑pub.amount) ∧
                                              Eq.{1}
                                                (AspisX2.vault.validate_exact_withdrawal_delta_v1 tokens p vs.1 ds.1)
                                                (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()))
'AspisRefine.Payment.payment_join' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.Ref.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX2.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX2.core.bool.Bool.then_some.{u_1},
 AspisX2.core.option.Option.as_ref.{u_1},
 AspisX2.core.option.Option.unwrap_or_default.{u_1},
 AspisX2.core.result.Result.is_err.{u_1, u_2},
 AspisX2.core.result.Result.is_ok_and.{u_1, u_2, u_3},
 AspisX2.core.result.Result.ok.{u_1, u_2},
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]

```

## AspisPaymentProcess.lean

docs/research/future-version/lean/refine/AspisPaymentProcess.lean:15
```lean
theorem payment_process_final_step
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (fallback : PoolV1PairForestMasterV1)
    (sharedIdentity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (sharedHints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (createExecute : SignedCopyOneSemantics) (createPost : SignedInvocationPostState)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (verifierPost : InvocationPostState)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response) verifierPost)
    (execute : SignedCopyTwoSemantics) (settlementPost : SignedInvocationPostState)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : ∀ state, AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
      (physicalPostData settlementPost state))
    (frame : AspisContracts.RuntimeCpi.poolFrame execute settlementPost)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (directoryPolicy : ∀ inputs master vh,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) →
      Slice.index_usize accounts 0#usize = .ok master →
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh →
      DirectoryPolicyAt sharedIdentity
        (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
        sharedHints (fun _ => vh) master.key)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ∀ pub, inputs.request.public = .Withdrawal pub →
      ∃ p vh layout ready created rt1 rt2 verified image markerAccount payer system markerSeeds planned
        afterMarker b selected vm vi sent returned common statement,
      ∃ (infos : Array solana_account_info.AccountInfo 5#usize), ∃ seeds v d la pa pw le settleTokens back poolBytes,
        pair_forest.prepare_terminal_marker_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program accounts inputs rent runtime = .ok (.Ok (layout,ready,some p,created),rt1) ∧
        pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
        processor.create_pair_forest_nullifier_marker_if_needed_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          runtime program master markerSeeds markerAccount payer system planned rent =
            .ok (.Ok (ready,created),rt1) ∧
        markerSeeds = terminalMarkerSeeds inputs ∧
        Slice.index_usize accounts layout.payer_index = .ok payer ∧
        Slice.index_usize accounts layout.system_program_index = .ok system ∧
        MarkerStage createExecute createPost unsignedPost program master markerAccount payer system
          markerSeeds created before afterMarker ∧
        payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
        payoutDecode b = some (requestPayout inputs.request) ∧ sent.slice.val = b.val ∧
        (ConcreteVerifierAccepts dc lc) {program_id := selected, accounts := vm, data := sent} vi
          (some (selected,returned)) ∧
        verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker = afterMarker ∧
        terminalStatement common inputs.request.public = .ok statement ∧
        aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
          statement verified.authenticated.value = .ok (.Ok ()) ∧
        pair_forest.verify_terminal_v1
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          program accounts inputs layout slot () = .ok (.Ok verified,()) ∧
        pair_forest.settle_terminal_withdrawal_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          rt1 accounts master layout.token_start (some p) = .ok (.Ok (),rt2) ∧
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
          solana_account_info.AccountInfo) accounts
          {start := layout.token_start, «end» := Usize.wrapping_add layout.token_start 5#usize} = .ok settleTokens ∧
        vault.exact_withdrawal_transfer_account_infos_v1 settleTokens = .ok (.Ok infos,back) ∧
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok poolBytes ∧
        seeds = terminalSettlementSeeds poolBytes p ∧
        execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
        nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
        pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
        Slice.index_usize accounts 2#usize = .ok la ∧
        (∃ pi pe, Slice.index_usize accounts pi = .ok pa ∧ (pi.val = 3 ∨ pi.val = 4) ∧
          pair_forest.terminal_page_write_v1 layout.page la.key inputs.lane.tree.root
            verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe)) ∧
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok le ∧
        account_write.write_account_data_v1 la 0#usize le (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
        pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()) ∧
        account_write.write_account_data_v1 markerAccount 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice image) = .ok (.Ok ()) ∧
        Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
        let preCpi := verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker
        let afterSettlement := settlementPost p.instruction (Array.to_slice infos) seeds preCpi
        let final := terminalWritePost writePost la pa markerAccount le verified image pw afterSettlement
        preCpi p.vault = before p.vault ∧ preCpi p.destination = before p.destination ∧
        (∀ n, created = some n → n.val = (afterSettlement markerAccount.key).copied_data.deref.val.length) ∧
        (∀ key, key ≠ la.key → key ≠ pa.key → key ≠ markerAccount.key → final key = afterSettlement key) ∧
        AspisPayout.step (fixedPoolIds program sharedIdentity sharedHints)
          (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
          (fun _ => physicalWorld final) id = some (physicalWorld final)
```

Exact compiler stdout (every hypothesis printed):
```text
AspisRefine.Payment.payment_process_final_step : ∀ (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
  (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (before : AspisX2.PhysicalAccountState)
  (borrow :
    AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key =>
      Aeneas.Std.alloc.vec.Vec.deref.{0} (before key).copied_data)
  (fallback : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
  (sharedIdentity : solana_pubkey.Pubkey → AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
  (sharedHints : solana_pubkey.Pubkey → AspisX2.vault.VaultBumpHintsV1) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createPost : AspisX2.SignedInvocationPostState)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
  (unsignedPost :
    AspisX2.solana_instruction.Instruction →
      Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo →
        AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
  (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
  (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (verifierBoundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (verifierPost : AspisX2.InvocationPostState)
  (verifierFrame :
    AspisContracts.RuntimeCpi.poolInvokeFrame
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response) verifierPost)
  (execute : AspisX2.SignedCopyTwoSemantics) (settlementPost : AspisX2.SignedInvocationPostState)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (visibility :
    ∀ (state : AspisX2.PhysicalAccountState),
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
        (AspisRefine.Pool.physicalPostData settlementPost state))
  (frame : AspisContracts.RuntimeCpi.poolFrame execute settlementPost) (writePost : AspisX2.WriteDataPostState)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (directoryPolicy :
    ∀ (inputs : AspisX2.pair_forest.TerminalInputsV1) (master : AspisX2.solana_account_info.AccountInfo)
      (vh : AspisX2.vault.VaultBumpHintsV1),
      Eq.{1} (AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data)
          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} inputs)) →
        Eq.{1} (Aeneas.Std.Slice.index_usize.{0} accounts 0#usize) (Aeneas.Std.Result.ok.{0} master) →
          Eq.{1} inputs.hints.vault (Aeneas.Std.Result.ok.{0} vh) →
            AspisRefine.Pool.DirectoryPolicyAt sharedIdentity
              (fun key =>
                (AspisRefine.Pool.masterDirectory
                    (fun key => Aeneas.Std.alloc.vec.Vec.deref.{0} (before key).copied_data) fallback key).identity)
              sharedHints (fun x => vh) master.key)
  (h :
    Eq.{1}
      (AspisX2.pair_forest.process_pair_forest_terminal_v1.{0}
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 program accounts data slot
        rent runtime)
      (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) runtimeOut))),
  ∃ inputs master,
    Eq.{1} (AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} inputs)) ∧
      Eq.{1} (Aeneas.Std.Slice.index_usize.{0} accounts 0#usize) (Aeneas.Std.Result.ok.{0} master) ∧
        ∀ (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1),
          Eq.{1} inputs.request.public
              (AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub) →
            ∃ p vh layout ready created rt1 rt2 verified image markerAccount payer system markerSeeds planned
              afterMarker b selected vm vi sent returned common statement infos seeds v d la pa pw le settleTokens back
              poolBytes,
              Eq.{1}
                  (AspisX2.pair_forest.prepare_terminal_marker_v1.{0}
                    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 program accounts
                    inputs rent runtime)
                  (Aeneas.Std.Result.ok.{0}
                    (Prod.mk.{0, 0}
                      (Aeneas.Std.core.result.Result.Ok.{0, 0}
                        (Prod.mk.{0, 0} layout (Prod.mk.{0, 0} ready (Prod.mk.{0, 0} (Option.some.{0} p) created))))
                      rt1)) ∧
                Eq.{1} inputs.hints.vault (Aeneas.Std.Result.ok.{0} vh) ∧
                  Eq.{1}
                      (AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1.{0}
                        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 runtime
                        program master markerSeeds markerAccount payer system planned rent)
                      (Aeneas.Std.Result.ok.{0}
                        (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} (Prod.mk.{0, 0} ready created)) rt1)) ∧
                    Eq.{1} markerSeeds (AspisRefine.Pool.terminalMarkerSeeds inputs) ∧
                      Eq.{1} (Aeneas.Std.Slice.index_usize.{0} accounts layout.payer_index)
                          (Aeneas.Std.Result.ok.{0} payer) ∧
                        Eq.{1} (Aeneas.Std.Slice.index_usize.{0} accounts layout.system_program_index)
                            (Aeneas.Std.Result.ok.{0} system) ∧
                          AspisRefine.Pool.MarkerStage createExecute createPost unsignedPost program master
                              markerAccount payer system markerSeeds created before afterMarker ∧
                            Eq.{1}
                                (AspisRefine.Pool.payoutEncode inputs.request
                                  (AspisRefine.Pool.requestPayout inputs.request))
                                (Option.some.{0} b) ∧
                              Eq.{1} (AspisRefine.Pool.payoutDecode b)
                                  (Option.some.{0} (AspisRefine.Pool.requestPayout inputs.request)) ∧
                                Eq.{1} ↑(Aeneas.Std.alloc.vec.Vec.slice.{0} sent) ↑b ∧
                                  AspisRefine.Payment.ConcreteVerifierAccepts dc lc
                                      { program_id := selected, accounts := vm, data := sent } vi
                                      (Option.some.{0} (Prod.mk.{0, 0} selected returned)) ∧
                                    Eq.{1}
                                        (verifierPost { program_id := selected, accounts := vm, data := sent } vi
                                          afterMarker)
                                        afterMarker ∧
                                      Eq.{1} (AspisRefine.Pool.terminalStatement common inputs.request.public)
                                          (Aeneas.Std.Result.ok.{0} statement) ∧
                                        Eq.{1}
                                            (AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
                                              statement verified.authenticated.value)
                                            (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
                                          Eq.{1}
                                              (AspisX2.pair_forest.verify_terminal_v1.{0}
                                                AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
                                                program accounts inputs layout slot ())
                                              (Aeneas.Std.Result.ok.{0}
                                                (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} verified)
                                                  ())) ∧
                                            Eq.{1}
                                                (AspisX2.pair_forest.settle_terminal_withdrawal_v1.{0}
                                                  AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                                                  rt1 accounts master layout.token_start (Option.some.{0} p))
                                                (Aeneas.Std.Result.ok.{0}
                                                  (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ()) rt2)) ∧
                                              Eq.{1}
                                                  (Aeneas.Std.core.slice.index.Slice.index.{0, 0, 0}
                                                    (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.{0}
                                                      AspisX2.solana_account_info.AccountInfo)
                                                    accounts
                                                    (Aeneas.Std.core.ops.range.Range.mk.{0} layout.token_start
                                                      (layout.token_start.wrapping_add 5#usize)))
                                                  (Aeneas.Std.Result.ok.{0} settleTokens) ∧
                                                Eq.{1}
                                                    (AspisX2.vault.exact_withdrawal_transfer_account_infos_v1
                                                      settleTokens)
                                                    (Aeneas.Std.Result.ok.{0}
                                                      (Prod.mk.{0, 0} (Aeneas.Std.core.result.Result.Ok.{0, 0} infos)
                                                        back)) ∧
                                                  Eq.{1}
                                                      (solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
                                                        master.key)
                                                      (Aeneas.Std.Result.ok.{0} poolBytes) ∧
                                                    Eq.{1} seeds
                                                        (AspisRefine.Pool.terminalSettlementSeeds poolBytes p) ∧
                                                      Eq.{1}
                                                          (execute p.instruction (Aeneas.Std.Array.to_slice.{0} infos)
                                                            seeds 0#usize 2#usize)
                                                          (Aeneas.Std.Result.ok.{0}
                                                            (Aeneas.Std.core.result.Result.Ok.{0, 0}
                                                              (Prod.mk.{0, 0} v d))) ∧
                                                        Eq.{1}
                                                            (AspisX2.nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
                                                              ready)
                                                            (Aeneas.Std.Result.ok.{0} image) ∧
                                                          Eq.{1}
                                                              (AspisX2.pair_forest.write_terminal_accounts_v1 accounts
                                                                layout inputs.lane verified image created)
                                                              (Aeneas.Std.Result.ok.{0}
                                                                (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
                                                            Eq.{1} (Aeneas.Std.Slice.index_usize.{0} accounts 2#usize)
                                                                (Aeneas.Std.Result.ok.{0} la) ∧
                                                              (∃ pi pe,
                                                                  Eq.{1} (Aeneas.Std.Slice.index_usize.{0} accounts pi)
                                                                      (Aeneas.Std.Result.ok.{0} pa) ∧
                                                                    (Eq.{1} (↑pi) 3 ∨ Eq.{1} (↑pi) 4) ∧
                                                                      Eq.{1}
                                                                        (AspisX2.pair_forest.terminal_page_write_v1
                                                                          layout.page la.key inputs.lane.tree.root
                                                                          verified.authenticated.value.verified_afterstate)
                                                                        (Aeneas.Std.Result.ok.{0}
                                                                          (Prod.mk.{0, 0} pi (Prod.mk.{0, 0} pw pe)))) ∧
                                                                Eq.{1}
                                                                    AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
                                                                    (Aeneas.Std.Result.ok.{0} le) ∧
                                                                  Eq.{1}
                                                                      (AspisX2.account_write.write_account_data_v1 la
                                                                        0#usize le
                                                                        (Aeneas.Std.Array.to_slice.{0}
                                                                          verified.next_lane_image))
                                                                      (Aeneas.Std.Result.ok.{0}
                                                                        (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
                                                                    Eq.{1}
                                                                        (AspisX2.pair_forest.write_root_page_v1 pa pw)
                                                                        (Aeneas.Std.Result.ok.{0}
                                                                          (Aeneas.Std.core.result.Result.Ok.{0, 0}
                                                                            ())) ∧
                                                                      Eq.{1}
                                                                          (AspisX2.account_write.write_account_data_v1
                                                                            markerAccount 0#usize
                                                                            AspisX2.aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                                                                            (Aeneas.Std.Array.to_slice.{0} image))
                                                                          (Aeneas.Std.Result.ok.{0}
                                                                            (Aeneas.Std.core.result.Result.Ok.{0, 0}
                                                                              ())) ∧
                                                                        Eq.{1}
                                                                            (Aeneas.Std.Slice.index_usize.{0} accounts
                                                                              layout.marker_index)
                                                                            (Aeneas.Std.Result.ok.{0} markerAccount) ∧
                                                                          have preCpi :=
                                                                            verifierPost
                                                                              { program_id := selected, accounts := vm,
                                                                                data := sent }
                                                                              vi afterMarker;
                                                                          have afterSettlement :=
                                                                            settlementPost p.instruction
                                                                              (Aeneas.Std.Array.to_slice.{0} infos)
                                                                              seeds preCpi;
                                                                          have final :=
                                                                            AspisRefine.Pool.terminalWritePost writePost
                                                                              la pa markerAccount le verified image pw
                                                                              afterSettlement;
                                                                          Eq.{1} (preCpi p.vault) (before p.vault) ∧
                                                                            Eq.{1} (preCpi p.destination)
                                                                                (before p.destination) ∧
                                                                              (∀ (n : Aeneas.Std.Usize),
                                                                                  Eq.{1} created (Option.some.{0} n) →
                                                                                    Eq.{1} (↑n)
                                                                                      (List.length.{0}
                                                                                        ↑(Aeneas.Std.alloc.vec.Vec.deref.{0}
                                                                                            (afterSettlement
                                                                                                markerAccount.key).copied_data))) ∧
                                                                                (∀ (key : solana_pubkey.Pubkey),
                                                                                    Ne.{1} key la.key →
                                                                                      Ne.{1} key pa.key →
                                                                                        Ne.{1} key markerAccount.key →
                                                                                          Eq.{1} (final key)
                                                                                            (afterSettlement key)) ∧
                                                                                  Eq.{1}
                                                                                    (AspisPayout.step
                                                                                      (AspisRefine.Pool.fixedPoolIds
                                                                                        program sharedIdentity
                                                                                        sharedHints)
                                                                                      (AspisRefine.Pool.terminalWithdrawalRequest
                                                                                        master.key pub)
                                                                                      (AspisRefine.Pool.payoutPlan
                                                                                          p).keys
                                                                                      (AspisRefine.Pool.physicalWorld
                                                                                        before)
                                                                                      (fun x =>
                                                                                        AspisRefine.Pool.physicalWorld
                                                                                          final)
                                                                                      id.{1})
                                                                                    (Option.some.{0}
                                                                                      (AspisRefine.Pool.physicalWorld
                                                                                        final))
'AspisRefine.Payment.payment_process_final_step' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.Ref.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX2.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX2.core.bool.Bool.then_some.{u_1},
 AspisX2.core.option.Option.as_ref.{u_1},
 AspisX2.core.option.Option.unwrap_or_default.{u_1},
 AspisX2.core.result.Result.is_err.{u_1, u_2},
 AspisX2.core.result.Result.is_ok_and.{u_1, u_2, u_3},
 AspisX2.core.result.Result.ok.{u_1, u_2},
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]

```

## AspisPaymentResult.lean

docs/research/future-version/lean/refine/AspisPaymentResult.lean:12
```lean
theorem concrete_result (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) (returned : AspisX2.InvocationReturnData)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ owned slot, ∃ (bytes : Array U8 792#usize) (resultData : alloc.vec.Vec U8),
    ∃ request validated pub proofData proofSlice,
      paymentOwnedEntry (paymentCpiEntry dc lc accounts) = .ok (owned,slot) ∧
      r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice slot = .ok (.Ok bytes) ∧
      returned = some (instruction.program_id,resultData) ∧ resultData.slice.val = bytes.val ∧
      decode_pool_v1_pair_forest_terminal_request_v1 instruction.data.slice = .ok (.Ok request) ∧
      r1_pool_adapter.owned.validate_asq8 instruction.program_id owned instruction.data.slice slot = .ok (.Ok validated) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      semanticPayout pub = requestStatement request ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧ bytes.val.length = 792
```

docs/research/future-version/lean/refine/AspisPaymentResult.lean:40
```lean
theorem concrete_s2entry
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
    (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (returned : AspisX2.InvocationReturnData)
    (entry : ∀ i a, Slice.index_usize (paymentCpiEntry dc lc accounts) i = .ok a → AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ (bytes : Array U8 792#usize), ∃ owned current v pub proofSlice rawMaster master poolId,
      r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice current = .ok (.Ok bytes) ∧
      r1_pool_adapter.owned.validate_asq8 instruction.program_id owned instruction.data.slice current = .ok (.Ok v) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public v.statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      Slice.index_usize (paymentCpiEntry dc lc accounts) 1#usize = .ok rawMaster ∧
      decode_pool_v1_pair_forest_master_v1 (cellBytes rawMaster.data) = .ok (.Ok master) ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.key = .ok (semanticPayout pub).pool ∧
      master.identity.pool = (semanticPayout pub).pool ∧
      (semanticPayout pub).deployment = master.identity.deployment_domain ∧
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.owner = .ok poolId
```

Exact compiler stdout (every hypothesis printed):
```text
AspisRefine.Payment.concrete_s2entry : ∀
  (cellBytes :
    AspisX1.alloc.rc.Rc.{0} (AspisX1.core.cell.RefCell.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8)) →
      Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (refBytes : AspisX1.core.cell.Ref.{0} (Aeneas.Std.Slice.{0} Aeneas.Std.U8) → Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (borrow :
    AspisContracts.S2TrustedSdkBorrow.tryBorrowData AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
  (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes) (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
  (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
  (instruction : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo) (returned : AspisX2.InvocationReturnData)
  (entry :
    ∀ (i : Aeneas.Std.Usize) (a : AspisX1.solana_account_info.AccountInfo),
      Eq.{1} (Aeneas.Std.Slice.index_usize.{0} (AspisRefine.Payment.paymentCpiEntry dc lc accounts) i)
          (Aeneas.Std.Result.ok.{0} a) →
        AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a)
  (accepted : AspisRefine.Payment.ConcreteVerifierAccepts dc lc instruction accounts returned),
  ∃ bytes owned current v pub proofSlice rawMaster master poolId,
    Eq.{1}
        (AspisX1.r1_pool_adapter.owned.stage2_owned instruction.program_id owned
          (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data) current)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
      Eq.{1}
          (AspisX1.r1_pool_adapter.owned.validate_asq8 instruction.program_id owned
            (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data) current)
          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} v)) ∧
        Eq.{1} v.statement.semantic_public (Aeneas.Std.Result.ok.{0} pub) ∧
          Eq.{1}
              (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
                AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice ())
              (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
            Eq.{1} (Aeneas.Std.Slice.index_usize.{0} (AspisRefine.Payment.paymentCpiEntry dc lc accounts) 1#usize)
                (Aeneas.Std.Result.ok.{0} rawMaster) ∧
              Eq.{1}
                  (AspisX1.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
                    (cellBytes rawMaster.data))
                  (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} master)) ∧
                Eq.{1} (AspisX1.solana_pubkey.Pubkey.to_bytes rawMaster.key)
                    (Aeneas.Std.Result.ok.{0} (AspisRefine.Adapter.semanticPayout pub).pool) ∧
                  Eq.{1} master.identity.pool (AspisRefine.Adapter.semanticPayout pub).pool ∧
                    Eq.{1} (AspisRefine.Adapter.semanticPayout pub).deployment master.identity.deployment_domain ∧
                      Eq.{1} AspisX1.r1_pool_adapter.pool_program_id (Aeneas.Std.Result.ok.{0} poolId) ∧
                        Eq.{1} (AspisX1.solana_pubkey.Pubkey.to_bytes rawMaster.owner) (Aeneas.Std.Result.ok.{0} poolId)
'AspisRefine.Payment.concrete_s2entry' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Payment.concrete_result : ∀ (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
  (instruction : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo) (returned : AspisX2.InvocationReturnData)
  (accepted : AspisRefine.Payment.ConcreteVerifierAccepts dc lc instruction accounts returned),
  ∃ owned slot bytes resultData request validated pub proofData proofSlice,
    Eq.{1} (AspisRefine.Payment.paymentOwnedEntry (AspisRefine.Payment.paymentCpiEntry dc lc accounts))
        (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} owned slot)) ∧
      Eq.{1}
          (AspisX1.r1_pool_adapter.owned.stage2_owned instruction.program_id owned
            (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data) slot)
          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
        Eq.{1} returned (Option.some.{0} (Prod.mk.{0, 0} instruction.program_id resultData)) ∧
          Eq.{1} ↑(Aeneas.Std.alloc.vec.Vec.slice.{0} resultData) ↑bytes ∧
            Eq.{1}
                (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
                  (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data))
                (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} request)) ∧
              Eq.{1}
                  (AspisX1.r1_pool_adapter.owned.validate_asq8 instruction.program_id owned
                    (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data) slot)
                  (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} validated)) ∧
                Eq.{1} validated.statement.semantic_public (Aeneas.Std.Result.ok.{0} pub) ∧
                  Eq.{1} (AspisRefine.Adapter.semanticPayout pub) (AspisRefine.Adapter.requestStatement request) ∧
                    Eq.{1}
                        (Aeneas.Std.core.slice.index.Slice.index.{0, 0, 0}
                          (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.{0} Aeneas.Std.U8) proofData
                          (Aeneas.Std.core.ops.range.Range.mk.{0} 688#usize 56503#usize))
                        (Aeneas.Std.Result.ok.{0} proofSlice) ∧
                      Eq.{1}
                          (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
                            AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice ())
                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
                        Eq.{1}
                            (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1
                              (AspisRefine.Adapter.statementResult validated.statement))
                            (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
                          Eq.{1} (AspisX1.set_return_data_v1 (Aeneas.Std.Array.to_slice.{0} bytes))
                              (Aeneas.Std.Result.ok.{0} ()) ∧
                            Eq.{1} (List.length.{0} ↑bytes) 792
'AspisRefine.Payment.concrete_result' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]

```

## AspisPaymentSnapshot.lean

docs/research/future-version/lean/refine/AspisPaymentSnapshot.lean:46
```lean
theorem stage2_snapshot (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned slot, paymentOwnedEntry accounts = .ok (owned,slot) ∧
      r1_pool_adapter.owned.stage2_owned program owned data slot = .ok (.Ok bytes)
```

Exact compiler stdout (every hypothesis printed):
```text
/home/dombarker/project-offloads/future-version-20261111/p0/acc/src-r16/AspisPaymentSnapshot.lean:84:19: warning: This simp argument is unused:
  lift

Hint: Omit it from the simp argument list.
  [apply] simp only [bind_ok] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/acc/src-r16/AspisPaymentSnapshot.lean:84:24: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [lift] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/acc/src-r16/AspisPaymentSnapshot.lean:90:19: warning: This simp argument is unused:
  lift

Hint: Omit it from the simp argument list.
  [apply] simp only [bind_ok] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/acc/src-r16/AspisPaymentSnapshot.lean:90:24: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [lift] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.Payment.stage2_snapshot : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice.{0} AspisX1.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (bytes : Aeneas.Std.Array.{0} Aeneas.Std.U8 792#usize)
  (h :
    Eq.{1} (AspisX1.r1_pool_adapter.owned.stage2 program accounts data)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes))),
  ∃ owned slot,
    Eq.{1} (AspisRefine.Payment.paymentOwnedEntry accounts) (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} owned slot)) ∧
      Eq.{1} (AspisX1.r1_pool_adapter.owned.stage2_owned program owned data slot)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes))
'AspisRefine.Payment.stage2_snapshot' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.str.Str.as_bytes,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]

```

## AspisPaymentTransport.lean

docs/research/future-version/lean/refine/AspisPaymentTransport.lean:34
```lean
theorem concrete_acceptance_transport (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (returned : AspisX2.InvocationReturnData) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ owned slot, ∃ (bytes : Array U8 792#usize),
      paymentOwnedEntry (paymentCpiEntry dc lc accounts) = .ok (owned,slot) ∧
      r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice slot = .ok (.Ok bytes) ∧
      ∃ input, RustAccepts ⟨instruction.program_id,owned,instruction.data.slice,slot⟩ H input ∧
        (Transport.ModelAccepts D H input ∨ Bad D X ⟨instruction.program_id,owned,instruction.data.slice,slot⟩ H input)
```

Exact compiler stdout (every hypothesis printed):
```text
AspisRefine.Payment.concrete_acceptance_transport : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
  (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap) (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
  (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
  (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
  (ContractClone : AspisContracts.TrustedStd.rangeClone) (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (instruction : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice.{0} AspisX2.solana_account_info.AccountInfo) (returned : AspisX2.InvocationReturnData)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (runtime : AspisContracts.RuntimeSha256Value.digest H)
  (accepted : AspisRefine.Payment.ConcreteVerifierAccepts dc lc instruction accounts returned),
  ∃ owned slot bytes,
    Eq.{1} (AspisRefine.Payment.paymentOwnedEntry (AspisRefine.Payment.paymentCpiEntry dc lc accounts))
        (Aeneas.Std.Result.ok.{0} (Prod.mk.{0, 0} owned slot)) ∧
      Eq.{1}
          (AspisX1.r1_pool_adapter.owned.stage2_owned instruction.program_id owned
            (Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data) slot)
          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
        ∃ input,
          AspisRefine.Stage2.RustAccepts
              { program_id := instruction.program_id, accounts := owned,
                data := Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data, current_slot := slot }
              H input ∧
            (AspisRefine.Transport.ModelAccepts D H input ∨
              AspisRefine.Stage2.Bad D X
                { program_id := instruction.program_id, accounts := owned,
                  data := Aeneas.Std.alloc.vec.Vec.slice.{0} instruction.data, current_slot := slot }
                H input)
'AspisRefine.Payment.concrete_acceptance_transport' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc.{u_1},
 AspisX2.core.cell.RefCell.{u_1},
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]

```
