# STATE round 9 — compiler output

Status: target not yet established. RuntimeAtomic6 is a named **unadopted** hypothesis with the owner, unused here.

The all-handler marker-preservation theorem is not delivered.

## AspisStateSeededMarker9 — STATE1-r9-seeded-03

```text
AspisRefine.State.Fold9.marker_address_is_seeded9 : ∀ (program master : solana_pubkey.Pubkey)
  (encoding seed : Aeneas.Std.Array Aeneas.Std.U8 32#usize) (address : solana_pubkey.Pubkey)
  (h :
    AspisX2.nullifier.pool_v1_pair_forest_nullifier_marker_address program master encoding =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (address, seed))),
  ∃ text,
    AspisX2.solana_pubkey.Pubkey.create_with_seed master text program =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok address)
'AspisRefine.State.Fold9.marker_address_is_seeded9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]
```

## AspisStateSystemSigner9 — STATE1-r9-signer-04

```text
AspisStateSystemSigner9.lean:79:19: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateSystemSigner9.lean:82:15: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp only [Aeneas.Std.lift, bind_ok] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateSystemSigner9.lean:86:21: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateSystemSigner9.lean:90:17: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp only [bind_ok] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.State.Fold9.payer_requires_signer9 : ∀ (payer system : AspisX2.solana_account_info.AccountInfo)
  (accepted :
    AspisX2.processor.require_payer_and_system_program payer system =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  payer.is_signer = Bool.true
AspisRefine.State.Fold9.refreshed_payer_requires_signer9 : ∀ (payer system : AspisX2.solana_account_info.AccountInfo)
  (owner : solana_pubkey.Pubkey)
  (accepted :
    AspisX2.processor.require_payer_owner_and_system_program_v1 payer owner system =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  payer.is_signer = Bool.true
AspisRefine.State.Fold9.nonsigner_cannot_pay9 : ∀ (payer system : AspisX2.solana_account_info.AccountInfo)
  (nonsigner : payer.is_signer = Bool.false),
  AspisX2.processor.require_payer_and_system_program payer system ≠
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
@AspisRefine.State.Fold9.terminal_computed_payer_signer9 : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent) (runtime after : R)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1) (created : Option Aeneas.Std.Usize)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (computed :
    AspisRefine.Pool.Combined30.prepareTrace inst program accounts inputs rent runtime initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), after), out)),
  ∃ payer system,
    accounts.index_usize layout.payer_index = Aeneas.Std.Result.ok payer ∧
      accounts.index_usize layout.system_program_index = Aeneas.Std.Result.ok system ∧ payer.is_signer = Bool.true
'AspisRefine.State.Fold9.payer_requires_signer9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.State.Fold9.refreshed_payer_requires_signer9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.State.Fold9.nonsigner_cannot_pay9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.State.Fold9.terminal_computed_payer_signer9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## AspisStateTerminalBounds9 — STATE1-r9-terminal-12

```text
AspisStateTerminalBounds9.lean:229:65: warning: This simp argument is unused:
  fl

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value, Aeneas.Std.lift, bind_ok, hla,
    hpage, hpa, hma', hll, hpl, hml, hle, fp, fm, wl, wm, Bool.true_eq_false, ite_true] at stage

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:229:68: warning: This simp argument is unused:
  fp

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value, Aeneas.Std.lift, bind_ok, hla,
    hpage, hpa, hma', hll, hpl, hml, hle, fl, fm, wl, wm, Bool.true_eq_false, ite_true] at stage

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:229:71: warning: This simp argument is unused:
  fm

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value, Aeneas.Std.lift, bind_ok, hla,
    hpage, hpa, hma', hll, hpl, hml, hle, fl, fp, wl, wm, Bool.true_eq_false, ite_true] at stage

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:229:74: warning: This simp argument is unused:
  wl

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value, Aeneas.Std.lift, bind_ok, hla,
    hpage, hpa, hma', hll, hpl, hml, hle, fl, fp, fm, wm, Bool.true_eq_false, ite_true] at stage

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:229:77: warning: This simp argument is unused:
  wm

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value, Aeneas.Std.lift, bind_ok, hla,
    hpage, hpa, hma', hll, hpl, hml, hle, fl, fp, fm, wl, Bool.true_eq_false, ite_true] at stage

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:230:6: warning: This simp argument is unused:
  Bool.true_eq_false

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value, Aeneas.Std.lift, bind_ok, hla,
    hpage, hpa, hma', hll, hpl, hml, hle, fl, fp, fm, wl, wm, ite_true] at stage

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:230:25: warning: This simp argument is unused:
  ite_true

Hint: Omit it from the simp argument list.
  [apply] simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value, Aeneas.Std.lift, bind_ok, hla,
    hpage, hpa, hma', hll, hpl, hml, hle, fl, fp, fm, wl, wm, Bool.true_eq_false] at stage

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:239:17: warning: This simp argument is unused:
  Aeneas.Std.lift

Hint: Omit it from the simp argument list.
  [apply] simp only [Result.ok.injEq] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:239:33: warning: This simp argument is unused:
  Result.ok.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [Aeneas.Std.lift] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateTerminalBounds9.lean:236:10: warning: Unused tactic linter: `casesm* _ × _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
def AspisRefine.State.Fold9.AllWriteBounds9 : {R : Type} →
  (u : AspisX2.InvocationPostState) →
    (s : AspisX2.SignedInvocationPostState) →
      (v : AspisX2.InvocationPostState) →
        (post : AspisX2.WriteDataPostState) →
          (before : AspisX2.PhysicalAccountState) → (log : List (AspisRefine.Pool.Combined30.Entry R)) → Prop :=
fun {R} u s v post before log =>
  ∀ (prior tail : List (AspisRefine.Pool.Combined30.Entry R)) (a : AspisX2.solana_account_info.AccountInfo)
    (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
    (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
    log = prior ++ AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer :: tail →
      answer = Aeneas.Std.core.result.Result.Ok () ∧
        ↑start ≤ ↑stop ∧
          ↑stop - ↑start = (↑bytes).length ∧
            ↑stop ≤ (↑(AspisRefine.Pool.Faithful31.fold u s v post before prior a.key).copied_data.deref).length ∧
              AspisX2.account_write.write_account_data_v1 a start stop bytes =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
AspisRefine.State.Fold9.terminal_computed_write_bounds9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  (invoke : AspisX2.InvocationSemantics) (verifier : AspisX2.InvocationPostState)
  (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier) (execute : AspisX2.SignedCopyTwoSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (frame : AspisContracts.RuntimeCpi.poolFrame execute signed) (writePost : AspisX2.WriteDataPostState)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run solana program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  ∃ inputs layout verified image created prior suffix,
    AspisRefine.Pool.Combined30.terminalWrites accounts layout inputs.lane verified image created prior =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out) ∧
      out = prior ++ suffix ∧
        (prior.all fun e => !e.isWrite) = Bool.true ∧
          AspisRefine.State.Fold9.CheckedWrites9 writePost
              (AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost before prior) suffix ∧
            AspisRefine.State.Fold9.AllWriteBounds9 unsigned signed verifier writePost before out
'AspisRefine.State.Fold9.checked_suffix_bounds9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Fold9.terminal_computed_write_bounds9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
```

## AspisStateTokenExtraction9 — STATE1-r9-token-03

```text
AspisStateTokenExtraction9.lean:95:76: warning: This simp argument is unused:
  Array.make

Hint: Omit it from the simp argument list.
  [apply] simp [instructionWritable, alloc.slice.Slice.into_vec, Array.to_slice]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.State.Fold9.deposit_plan_tokens9 : ∀ (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (program pool : solana_pubkey.Pubkey) (identity : AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (amount : Aeneas.Std.U32)
  (p : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p)),
  ∃ source vaultAccount,
    accounts.index_usize 1#usize = Aeneas.Std.Result.ok source ∧
      accounts.index_usize 3#usize = Aeneas.Std.Result.ok vaultAccount ∧
        AspisRefine.State.Fold9.ReadToken9 source ∧
          AspisRefine.State.Fold9.ReadToken9 vaultAccount ∧
            ∀ (key : solana_pubkey.Pubkey),
              AspisX2.instructionWritable p.instruction key ↔ key = source.key ∨ key = vaultAccount.key
AspisRefine.State.Fold9.withdrawal_plan_tokens9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (program pool destination : solana_pubkey.Pubkey)
  (identity : AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (amount : Aeneas.Std.U32)
  (hints : Option AspisX2.vault.VaultBumpHintsV1) (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity accounts destination amount
        hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p)),
  ∃ vaultAccount destAccount,
    accounts.index_usize 1#usize = Aeneas.Std.Result.ok vaultAccount ∧
      accounts.index_usize 2#usize = Aeneas.Std.Result.ok destAccount ∧
        AspisRefine.State.Fold9.ReadToken9 vaultAccount ∧
          AspisRefine.State.Fold9.ReadToken9 destAccount ∧
            ∀ (key : solana_pubkey.Pubkey),
              AspisX2.instructionWritable p.instruction key ↔ key = vaultAccount.key ∨ key = destAccount.key
AspisRefine.State.Fold9.deposit_plan_marker_frame9 : ∀ (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (state : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (state key).copied_data.deref)
  (program pool : solana_pubkey.Pubkey) (identity : AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (amount : Aeneas.Std.U32)
  (p : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p))
  (key : solana_pubkey.Pubkey),
  AspisRefine.State.Fold8.ExistingMarker8 program state key → ¬AspisX2.instructionWritable p.instruction key
'AspisRefine.State.Fold9.read_token_not_marker9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Fold9.deposit_five_values9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
'AspisRefine.State.Fold9.deposit_plan_tokens9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Fold9.withdrawal_plan_tokens9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Fold9.deposit_plan_marker_frame9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## AspisStateTokenLogs9 — STATE1-r9-tokenlogs-02

```text
@AspisRefine.State.Fold9.deposit_computed_token_indices9 : ∀ {R : Type}
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (r after : R) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyDepositTransferPlanV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (computed :
    AspisRefine.State.Log5.settle_deposit_transfer_v1Trace inst r accounts start p initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  ∃ mint source authority vaultAccount program sourceAfter vaultAfter,
    accounts.index_usize (start.wrapping_add 1#usize) = Aeneas.Std.Result.ok source ∧
      accounts.index_usize (start.wrapping_add 3#usize) = Aeneas.Std.Result.ok vaultAccount ∧
        inst.invoke_copy_two_v1 r p.instruction
              (Aeneas.Std.Array.make 5#usize [source, mint, vaultAccount, authority, program] ⋯).to_slice 0#usize
              2#usize =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (sourceAfter, vaultAfter), after) ∧
          out =
            initial ++
              [AspisRefine.Pool.Combined30.Entry.pool
                  (AspisRefine.Pool.Logged28.CallRecord.invoke_copy_two_v1 r after p.instruction
                    (Aeneas.Std.Array.make 5#usize [source, mint, vaultAccount, authority, program] ⋯).to_slice 0#usize
                    2#usize (Aeneas.Std.core.result.Result.Ok (sourceAfter, vaultAfter)))]
@AspisRefine.State.Fold9.withdrawal_computed_token_indices9 : ∀ {R : Type}
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (r after : R) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (computed :
    AspisRefine.Pool.Combined30.settleTrace inst r accounts master start (Option.some p) initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  ∃ mint vaultAccount destination authority program poolBytes vaultAfter destAfter,
    accounts.index_usize (start.wrapping_add 1#usize) = Aeneas.Std.Result.ok vaultAccount ∧
      accounts.index_usize (start.wrapping_add 2#usize) = Aeneas.Std.Result.ok destination ∧
        inst.invoke_signed_copy_two_v1 r p.instruction
              (Aeneas.Std.Array.make 5#usize [vaultAccount, mint, destination, authority, program] ⋯).to_slice
              (AspisRefine.Pool.terminalSettlementSeeds poolBytes p) 0#usize 2#usize =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (vaultAfter, destAfter), after) ∧
          out =
            initial ++
              [AspisRefine.Pool.Combined30.Entry.pool
                  (AspisRefine.Pool.Logged28.CallRecord.invoke_signed_copy_two_v1 r after p.instruction
                    (Aeneas.Std.Array.make 5#usize [vaultAccount, mint, destination, authority, program] ⋯).to_slice
                    (AspisRefine.Pool.terminalSettlementSeeds poolBytes p) 0#usize 2#usize
                    (Aeneas.Std.core.result.Result.Ok (vaultAfter, destAfter)))]
'AspisRefine.State.Fold9.deposit_infos_order9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
'AspisRefine.State.Fold9.deposit_calls_exact9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
'AspisRefine.State.Fold9.deposit_computed_token_indices9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
'AspisRefine.State.Fold9.withdrawal_computed_token_indices9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
```

## AspisStateTokenStage9 — STATE1-r9-tokenstage-02

```text
AspisStateTokenStage9.lean:63:21: warning: This simp argument is unused:
  core.result.Result.Insts.CoreOpsTry.branch

Hint: Omit it from the simp argument list.
  [apply] simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.State.Fold9.deposit_root_tokens9 : ∀ (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.DepositInputsV1) (start count : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_deposit_transfer_v1 program accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p)),
  ∃ source vaultAccount,
    accounts.index_usize (start.wrapping_add 1#usize) = Aeneas.Std.Result.ok source ∧
      accounts.index_usize (start.wrapping_add 3#usize) = Aeneas.Std.Result.ok vaultAccount ∧
        AspisRefine.State.Fold9.ReadToken9 source ∧
          AspisRefine.State.Fold9.ReadToken9 vaultAccount ∧
            ∀ (key : solana_pubkey.Pubkey),
              AspisX2.instructionWritable p.instruction key ↔ key = source.key ∨ key = vaultAccount.key
AspisRefine.State.Fold9.withdrawal_root_tokens9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (masterAccount : AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (start : Aeneas.Std.Usize) (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some p))),
  ∃ vaultAccount destAccount,
    accounts.index_usize (start.wrapping_add 1#usize) = Aeneas.Std.Result.ok vaultAccount ∧
      accounts.index_usize (start.wrapping_add 2#usize) = Aeneas.Std.Result.ok destAccount ∧
        AspisRefine.State.Fold9.ReadToken9 vaultAccount ∧
          AspisRefine.State.Fold9.ReadToken9 destAccount ∧
            ∀ (key : solana_pubkey.Pubkey),
              AspisX2.instructionWritable p.instruction key ↔ key = vaultAccount.key ∨ key = destAccount.key
AspisRefine.State.Fold9.deposit_root_writable_exclusion9 : ∀
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (entry : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (entry key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.DepositInputsV1) (start count : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyDepositTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_deposit_transfer_v1 program accounts inputs start count =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok p))
  (key : solana_pubkey.Pubkey),
  AspisRefine.State.Fold8.ExistingMarker8 program entry key → ¬AspisX2.instructionWritable p.instruction key
AspisRefine.State.Fold9.withdrawal_root_writable_exclusion9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (entry : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (entry key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (masterAccount : AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (start : Aeneas.Std.Usize) (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some p)))
  (key : solana_pubkey.Pubkey),
  AspisRefine.State.Fold8.ExistingMarker8 program entry key → ¬AspisX2.instructionWritable p.instruction key
'AspisRefine.State.Fold9.deposit_root_tokens9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Fold9.withdrawal_root_tokens9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Fold9.deposit_root_writable_exclusion9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.Fold9.withdrawal_root_writable_exclusion9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

## AspisStateWriteBounds9 — STATE1-r9-bounds-03

```text
AspisStateWriteBounds9.lean:92:51: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [root_prefix_sizes.2, Aeneas.Std.lift] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateWriteBounds9.lean:103:51: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [root_prefix_sizes.1, Aeneas.Std.lift] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateWriteBounds9.lean:119:33: warning: This simp argument is unused:
  bind_ok

Hint: Omit it from the simp argument list.
  [apply] simp only [Aeneas.Std.lift] at h

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisStateWriteBounds9.lean:97:10: warning: Unused tactic linter: `casesm* Unit` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
AspisStateWriteBounds9.lean:108:10: warning: Unused tactic linter: `casesm* Unit` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
@AspisRefine.State.Fold9.checked_write_predecessor9 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (post : AspisX2.WriteDataPostState)
  (before : AspisX2.PhysicalAccountState) (prior suffix : List (AspisRefine.Pool.Combined30.Entry R))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (checked :
    AspisRefine.State.Fold9.CheckedWrites9 post before
      (prior ++ AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer :: suffix)),
  answer = Aeneas.Std.core.result.Result.Ok () ∧
    ↑start ≤ ↑stop ∧
      ↑stop - ↑start = (↑bytes).length ∧
        ↑stop ≤ (↑(AspisRefine.Pool.Faithful31.fold u s v post before prior a.key).copied_data.deref).length ∧
          AspisX2.account_write.write_account_data_v1 a start stop bytes =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
@AspisRefine.State.Fold9.rootWrites_checked9 : ∀ {R : Type} (post : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post) (before : AspisX2.PhysicalAccountState)
  (page : AspisX2.solana_account_info.AccountInfo) (pw : AspisX2.pair_forest.RootPageWriteV1) (len : Aeneas.Std.Usize)
  (length : ↑len = (↑(before page.key).copied_data.deref).length)
  (fit : AspisX2.pair_forest.root_page_write_fits_v1 pw len = Aeneas.Std.Result.ok Bool.true)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (h :
    AspisRefine.Pool.Combined30.rootWrites page pw initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ suffix, out = initial ++ suffix ∧ AspisRefine.State.Fold9.CheckedWrites9 post before suffix
'AspisRefine.State.Fold9.checked_singleton9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Fold9.checked_writes_fields9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Fold9.checked_write_predecessor9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.Fold9.rootWrites_checked9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
```
