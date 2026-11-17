# Round 17: full theorem statements and open rows

Source signatures are authoritative for binder names. Every theorem below was audited by AspisPaymentRound17Audit on X20. Open Prop definitions are targets, not hypotheses of those theorems.

## docs/research/future-version/lean/refine/AspisPaymentCodecDomain.lean

docs/research/future-version/lean/refine/AspisPaymentCodecDomain.lean:19

```lean
theorem verifier_request_size :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok 320#usize
```

docs/research/future-version/lean/refine/AspisPaymentCodecDomain.lean:29

```lean
theorem request_off_length (b : Slice U8) (h : Slice.len b ≠ 320#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
    mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b)
```

## docs/research/future-version/lean/refine/AspisPaymentCodecTypes.lean

docs/research/future-version/lean/refine/AspisPaymentCodecTypes.lean:173

```lean
def RequestCodecAgreement : Prop := ∀ b : Slice U8,
  AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
  mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
    (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b)
```

docs/research/future-version/lean/refine/AspisPaymentCodecTypes.lean:181

```lean
def ResultCodecAgreement : Prop :=
  ∀ (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize),
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b) →
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice b) =
      .ok (.Ok (poolPoolV1PairForestTerminalResultV1 r))
```

docs/research/future-version/lean/refine/AspisPaymentCodecTypes.lean:188

```lean
theorem withdrawal_fields
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) :
    (poolPoolV1WithdrawalPublicV1 p).amount = p.amount ∧
    (poolPoolV1WithdrawalPublicV1 p).destination_token_account = p.destination_token_account ∧
    (poolPoolV1WithdrawalPublicV1 p).pool = p.pool ∧
    (poolPoolV1WithdrawalPublicV1 p).deployment_domain = p.deployment_domain
```

docs/research/future-version/lean/refine/AspisPaymentCodecTypes.lean:196

```lean
theorem result_fields
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1) :
    (poolPoolV1PairForestTerminalResultV1 r).nullifier = r.nullifier ∧
    (poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_frontier = r.verified_afterstate.next_frontier ∧
    (poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_root = r.verified_afterstate.next_root ∧
    (poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_pair_index = r.verified_afterstate.next_pair_index
```

## docs/research/future-version/lean/refine/AspisPaymentCpiCall.lean

docs/research/future-version/lean/refine/AspisPaymentCpiCall.lean:23

```lean
theorem payment_cpi_call {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registryAccounts : Slice solana_account_info.AccountInfo)
    (verifierProgram : solana_account_info.AccountInfo)
    (verifierCheckpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registryAccounts verifierProgram verifierCheckpoint runtime =
        .ok (.Ok authenticated, runtimeOut)) :
    ∃ r0 r1 vc returnedProgram returnedData nextRuntime,
      Slice.index_usize registryAccounts 0#usize = .ok r0 ∧
      Slice.index_usize registryAccounts 1#usize = .ok r1 ∧
      Slice.index_usize verifierCheckpoint 0#usize = .ok vc ∧
      inst.invoke_for_return_data_v1 runtime
        {program_id
```

docs/research/future-version/lean/refine/AspisPaymentCpiCall.lean:93

```lean
theorem payment_meta_entry (dc : DataCells) (lc : LamportCells)
    (p m c l r0 r1 vc vp : solana_account_info.AccountInfo) :
    (paymentCpiEntry dc lc (paymentInfos p m c l r0 r1 vc vp)).val.map
      (fun a => (a.key,a.is_signer,a.is_writable)) =
    (paymentMetas p m c l r0 r1 vc).slice.val.map
      (fun a => (a.pubkey,a.is_signer,a.is_writable)) ∧
    (paymentCpiEntry dc lc (paymentInfos p m c l r0 r1 vc vp)).val.length = 7
```

## docs/research/future-version/lean/refine/AspisPaymentIdentity.lean

docs/research/future-version/lean/refine/AspisPaymentIdentity.lean:10

```lean
theorem supported_loader_cases
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (owner : solana_pubkey.Pubkey)
    (h : pair_forest_dispatch.supported_loader owner = .ok true) :
    (∃ loader, solana_sdk_ids.bpf_loader.id = .ok loader ∧ owner = loader) ∨
    (∃ loader, solana_sdk_ids.bpf_loader_upgradeable.id = .ok loader ∧ owner = loader) ∨
    (∃ loader, solana_sdk_ids.loader_v4.id = .ok loader ∧ owner = loader)
```

docs/research/future-version/lean/refine/AspisPaymentIdentity.lean:37

```lean
theorem verifier_program_checks
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (selected : solana_pubkey.Pubkey)
    (h : pair_forest_dispatch.require_verifier_program account selected = .ok (.Ok ())) :
    account.key = selected ∧ account.executable = true ∧
    account.is_signer = false ∧ account.is_writable = false ∧
    pair_forest_dispatch.supported_loader account.owner = .ok true
```

## docs/research/future-version/lean/refine/AspisPaymentReturnCell.lean

docs/research/future-version/lean/refine/AspisPaymentReturnCell.lean:21

```lean
theorem observe_last (priorWrites : ReturnWrites) (w : ReturnWrite) :
    observeWrites (priorWrites ++ [w]) = observeWrite w
```

docs/research/future-version/lean/refine/AspisPaymentReturnCell.lean:25

```lean
theorem observe_empty : observeWrites [] = none
```

docs/research/future-version/lean/refine/AspisPaymentReturnCell.lean:27

```lean
theorem observe_last_empty (priorWrites : ReturnWrites) (program : solana_pubkey.Pubkey)
    (data : alloc.vec.Vec U8) (h : data.slice.val = []) :
    observeWrites (priorWrites ++ [(program,data)]) = none
```

docs/research/future-version/lean/refine/AspisPaymentReturnCell.lean:35

```lean
theorem payment_return_shape (priorWrites : ReturnWrites) (program : solana_pubkey.Pubkey)
    (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (hbytes : data.slice.val = bytes.val) :
    observeWrites (priorWrites ++ [(program,data)]) = some (program,data) ∧
    data.slice.val.length = 792 ∧ data.slice.val.length ≤ 1024
```

## docs/research/future-version/lean/refine/AspisPaymentReturnTrace.lean

docs/research/future-version/lean/refine/AspisPaymentReturnTrace.lean:31

```lean
theorem source_trace_of_bytes (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX1.solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : AspisX1.r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    sourceReturnTrace program accounts data =
      .ok (.Ok [(program,alloc.slice.Slice.into_vec (Array.to_slice bytes))])
```

docs/research/future-version/lean/refine/AspisPaymentReturnTrace.lean:44

```lean
theorem payment_form5_write
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX1.solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : AspisX1.r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ returned : alloc.vec.Vec U8,
      returned.slice.val = bytes.val ∧
      setWrites program (Array.to_slice bytes) = .ok [(program,returned)]
```

docs/research/future-version/lean/refine/AspisPaymentReturnTrace.lean:67

```lean
theorem payment_return_from_trace
    (writes : InvocationWrites)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (priorWrites : ReturnWrites) (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (trace : writes instruction infos = .ok (.Ok (priorWrites ++ [(instruction.program_id,data)])))
    (hbytes : data.slice.val = bytes.val) :
    AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
      .ok (.Ok (some (instruction.program_id,data)))
```

docs/research/future-version/lean/refine/AspisPaymentReturnTrace.lean:84

```lean
theorem payment_runtime_graph (dc : DataCells) (lc : LamportCells)
    (writes : InvocationWrites)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (priorWrites : ReturnWrites) (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (hp : AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok ()))
    (trace : writes instruction infos = .ok (.Ok (priorWrites ++ [(instruction.program_id,data)])))
    (hbytes : data.slice.val = bytes.val) :
    AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
      .ok (.Ok (some (instruction.program_id,data))) ∧
    ConcreteVerifierAccepts dc lc instruction infos (some (instruction.program_id,data)) ∧
    AspisX1.set_return_data_v1 (Array.to_slice bytes) = .ok ()
```

docs/research/future-version/lean/refine/AspisPaymentReturnTrace.lean:107

```lean
theorem payment_runtime_from_forms (dc : DataCells) (lc : LamportCells)
    (writes : InvocationWrites)
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (priorWrites : ReturnWrites) (bytes : Array U8 792#usize)
    (hp : AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok ()))
    (suffix : writes instruction infos = do
      let ws ← setWrites instruction.program_id (Array.to_slice bytes)
      .ok (.Ok (priorWrites ++ ws))) :
    ∃ data, data.slice.val = bytes.val ∧
      AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
        .ok (.Ok (some (instruction.program_id,data))) ∧
      ConcreteVerifierAccepts dc lc instruction infos (some (instruction.program_id,data))
```

## docs/research/future-version/lean/refine/AspisPaymentRound17Audit.lean

## docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:19

```lean
def PaymentCall (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo) : Prop :=
  ∃ p m c l r0 r1 vc vp,
    ix.accounts = paymentMetas p m c l r0 r1 vc ∧
    infos = paymentInfos p m c l r0 r1 vc vp ∧
    ∃ (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
      (bytes : Array U8 320#usize),
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request =
        .ok (.Ok bytes) ∧ ix.data.slice.val = bytes.val

abbrev ValidatorEntry := AspisX2.solana_instruction.Instruction →
  Slice AspisX2.solana_account_info.AccountInfo →
  Result (solana_pubkey.Pubkey × Slice AspisX1.solana_account_info.AccountInfo × Slice U8)
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:40

```lean
def EntryReconstruction (dc : DataCells) (lc : LamportCells)
    (enter : ValidatorEntry) : Prop :=
  ∀ ix infos returned, PaymentCall ix infos →
    AspisX2.account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok returned) →
    enter ix infos = .ok (ix.program_id,paymentCpiEntry dc lc infos,ix.data.slice)
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:48

```lean
def EntryBorrowDomain (dc : DataCells) (lc : LamportCells) : Prop :=
  ∀ ix infos, PaymentCall ix infos →
    ∀ i a, Slice.index_usize (paymentCpiEntry dc lc infos) i = .ok a →
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:57

```lean
def ReturnLast (dc : DataCells) (lc : LamportCells)
    (selected : solana_pubkey.Pubkey) (writes : InvocationWrites) : Prop :=
  ∀ ix infos (bytes : Array U8 792#usize), PaymentCall ix infos → ix.program_id = selected →
    AspisX1.r1_pool_adapter.process ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok (some bytes)) →
    AspisX1.process_r1_cost_probe_instruction ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok ()) →
    ∃ priorWrites data, data.slice.val = bytes.val ∧
      writes ix infos = .ok (.Ok (priorWrites ++ [(ix.program_id,data)]))
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:71

```lean
def SetterSuffix (dc : DataCells) (lc : LamportCells)
    (selected : solana_pubkey.Pubkey) (writes : InvocationWrites)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites) : Prop :=
  ∀ ix infos (bytes : Array U8 792#usize), PaymentCall ix infos → ix.program_id = selected →
    AspisX1.r1_pool_adapter.process ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok (some bytes)) →
    AspisX1.process_r1_cost_probe_instruction ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok ()) →
    ∃ priorWrites, writes ix infos = do
      let ws ← setWrites ix.program_id (Array.to_slice bytes)
      .ok (.Ok (priorWrites ++ ws))
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:86

```lean
def VerifierImageAt (imageHash : solana_pubkey.Pubkey → U64 → String)
    (selected : solana_pubkey.Pubkey) (slot : U64) : Prop :=
  imageHash selected slot =
    "ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9"

abbrev ValidatorExecution := solana_pubkey.Pubkey →
  Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
  Result (core.result.Result Unit AspisX1.solana_program_error.ProgramError)
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:98

```lean
def PinnedExecution (selected : solana_pubkey.Pubkey)
    (execute : ValidatorExecution) : Prop :=
  ∀ accounts data, execute selected accounts data =
    AspisX1.process_r1_cost_probe_instruction selected accounts data
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:107

```lean
def VerifierUpgradeAuthority
    (authorityAt : solana_pubkey.Pubkey → U64 → Option solana_pubkey.Pubkey)
    (trusted : solana_pubkey.Pubkey → Bool) (selected : solana_pubkey.Pubkey) : Prop :=
  ∀ slot, authorityAt selected slot = none ∨
    ∃ key, authorityAt selected slot = some key ∧ trusted key = true
```

docs/research/future-version/lean/refine/AspisPaymentRuntimeTargets.lean:116

```lean
def FilteredBoundaryAt (dc : DataCells) (lc : LamportCells)
    (selected : solana_pubkey.Pubkey) (response : AspisX2.InvocationSemantics) : Prop :=
  ∀ ix infos, PaymentCall ix infos → ix.program_id = selected →
    AspisX2.account_write.invoke_for_return_data_v1 ix infos =
      AspisRefine.Pool.verifierInvocation (ConcreteVerifierAccepts dc lc) response ix infos none
```

## docs/research/future-version/lean/refine/contracts/RuntimeCpi_RuntimeReturnData_paymentWrites.lean

## docs/research/future-version/lean/refine/contracts/RuntimeReturnData_paymentSetWrite.lean

## Full compiler statement and axiom audit

```text
AspisRefine.Payment.Codecs.withdrawal_fields : ∀
  (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1),
  (AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p).amount = p.amount ∧
    (AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p).destination_token_account =
        p.destination_token_account ∧
      (AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p).pool = p.pool ∧
        (AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p).deployment_domain = p.deployment_domain
'AspisRefine.Payment.Codecs.withdrawal_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Payment.Codecs.result_fields : ∀
  (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1),
  (AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalResultV1 r).nullifier = r.nullifier ∧
    (AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_frontier =
        r.verified_afterstate.next_frontier ∧
      (AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_root =
          r.verified_afterstate.next_root ∧
        (AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalResultV1 r).verified_afterstate.next_pair_index =
          r.verified_afterstate.next_pair_index
'AspisRefine.Payment.Codecs.result_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Payment.Codecs.verifier_request_size : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES =
  Aeneas.Std.Result.ok 320#usize
'AspisRefine.Payment.Codecs.verifier_request_size' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.Payment.Codecs.request_off_length : ∀ (b : Aeneas.Std.Slice Aeneas.Std.U8) (h : b.len ≠ 320#usize),
  AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
    AspisRefine.Payment.Codecs.mapDecoded AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b)
'AspisRefine.Payment.Codecs.request_off_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
@AspisRefine.Payment.payment_cpi_call : ∀ {R : Type} (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (inst : AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
  (plan : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (registryAccounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifierProgram : AspisX2.solana_account_info.AccountInfo)
  (verifierCheckpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (runtime runtimeOut : R)
  (authenticated : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1)
  (h :
    AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof master checkpoint lane
        registryAccounts verifierProgram verifierCheckpoint runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok authenticated, runtimeOut)),
  ∃ r0 r1 vc returnedProgram returnedData nextRuntime,
    registryAccounts.index_usize 0#usize = Aeneas.Std.Result.ok r0 ∧
      registryAccounts.index_usize 1#usize = Aeneas.Std.Result.ok r1 ∧
        verifierCheckpoint.index_usize 0#usize = Aeneas.Std.Result.ok vc ∧
          inst.invoke_for_return_data_v1 runtime
              { program_id := plan.selected_verifier,
                accounts := AspisRefine.Payment.paymentMetas proof master checkpoint lane r0 r1 vc,
                data := plan.request_bytes }
              (AspisRefine.Payment.paymentInfos proof master checkpoint lane r0 r1 vc verifierProgram) =
            Aeneas.Std.Result.ok
              (Aeneas.Std.core.result.Result.Ok (Option.some (returnedProgram, returnedData)), nextRuntime)
'AspisRefine.Payment.payment_cpi_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
AspisRefine.Payment.payment_meta_entry : ∀ (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
  (p m c l r0 r1 vc vp : AspisX2.solana_account_info.AccountInfo),
  List.map (fun a => (a.key, a.is_signer, a.is_writable))
        ↑(AspisRefine.Payment.paymentCpiEntry dc lc (AspisRefine.Payment.paymentInfos p m c l r0 r1 vc vp)) =
      List.map (fun a => (a.pubkey, a.is_signer, a.is_writable))
        ↑(AspisRefine.Payment.paymentMetas p m c l r0 r1 vc).slice ∧
    (↑(AspisRefine.Payment.paymentCpiEntry dc lc (AspisRefine.Payment.paymentInfos p m c l r0 r1 vc vp))).length = 7
'AspisRefine.Payment.payment_meta_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.RefCell,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Payment.observe_last : ∀ (priorWrites : AspisRefine.Payment.ReturnWrites)
  (w : AspisRefine.Payment.ReturnWrite),
  AspisRefine.Payment.observeWrites (priorWrites ++ [w]) = AspisRefine.Payment.observeWrite w
'AspisRefine.Payment.observe_last' depends on axioms: [propext, Quot.sound, solana_pubkey.Pubkey]
AspisRefine.Payment.observe_empty : AspisRefine.Payment.observeWrites [] = Option.none
'AspisRefine.Payment.observe_empty' depends on axioms: [propext, solana_pubkey.Pubkey]
AspisRefine.Payment.observe_last_empty : ∀ (priorWrites : AspisRefine.Payment.ReturnWrites)
  (program : solana_pubkey.Pubkey) (data : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (h : ↑data.slice = []),
  AspisRefine.Payment.observeWrites (priorWrites ++ [(program, data)]) = Option.none
'AspisRefine.Payment.observe_last_empty' depends on axioms: [propext, Quot.sound, solana_pubkey.Pubkey]
AspisRefine.Payment.payment_return_shape : ∀ (priorWrites : AspisRefine.Payment.ReturnWrites)
  (program : solana_pubkey.Pubkey) (bytes : Aeneas.Std.Array Aeneas.Std.U8 792#usize)
  (data : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (hbytes : ↑data.slice = ↑bytes),
  AspisRefine.Payment.observeWrites (priorWrites ++ [(program, data)]) = Option.some (program, data) ∧
    (↑data.slice).length = 792 ∧ (↑data.slice).length ≤ 1024
'AspisRefine.Payment.payment_return_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.Payment.source_trace_of_bytes : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX1.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (bytes : Aeneas.Std.Array Aeneas.Std.U8 792#usize)
  (hp :
    AspisX1.r1_pool_adapter.process program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some bytes)))
  (h :
    AspisX1.process_r1_cost_probe_instruction program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisRefine.Payment.sourceReturnTrace program accounts data =
    Aeneas.Std.Result.ok
      (Aeneas.Std.core.result.Result.Ok [(program, Aeneas.Std.alloc.slice.Slice.into_vec bytes.to_slice)])
'AspisRefine.Payment.source_trace_of_bytes' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisRefine.Payment.payment_form5_write : ∀
  (setWrites :
    solana_pubkey.Pubkey → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result AspisRefine.Payment.ReturnWrites)
  (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX1.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (bytes : Aeneas.Std.Array Aeneas.Std.U8 792#usize)
  (hp :
    AspisX1.r1_pool_adapter.process program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some bytes)))
  (h :
    AspisX1.process_r1_cost_probe_instruction program accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  ∃ returned, ↑returned.slice = ↑bytes ∧ setWrites program bytes.to_slice = Aeneas.Std.Result.ok [(program, returned)]
'AspisRefine.Payment.payment_form5_write' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisRefine.Payment.payment_return_from_trace : ∀ (writes : AspisRefine.Payment.InvocationWrites)
  (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
  (instruction : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (priorWrites : AspisRefine.Payment.ReturnWrites)
  (bytes : Aeneas.Std.Array Aeneas.Std.U8 792#usize) (data : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
  (trace :
    writes instruction infos =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (priorWrites ++ [(instruction.program_id, data)])))
  (hbytes : ↑data.slice = ↑bytes),
  AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (instruction.program_id, data)))
'AspisRefine.Payment.payment_return_from_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Payment.payment_runtime_graph : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (writes : AspisRefine.Payment.InvocationWrites)
  (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
  (instruction : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (priorWrites : AspisRefine.Payment.ReturnWrites)
  (bytes : Aeneas.Std.Array Aeneas.Std.U8 792#usize) (data : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
  (hp :
    AspisX1.r1_pool_adapter.process instruction.program_id (AspisRefine.Payment.paymentCpiEntry dc lc infos)
        instruction.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some bytes)))
  (h :
    AspisX1.process_r1_cost_probe_instruction instruction.program_id (AspisRefine.Payment.paymentCpiEntry dc lc infos)
        instruction.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (trace :
    writes instruction infos =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (priorWrites ++ [(instruction.program_id, data)])))
  (hbytes : ↑data.slice = ↑bytes),
  AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (instruction.program_id, data))) ∧
    AspisRefine.Payment.ConcreteVerifierAccepts dc lc instruction infos (Option.some (instruction.program_id, data)) ∧
      AspisX1.set_return_data_v1 bytes.to_slice = Aeneas.Std.Result.ok ()
'AspisRefine.Payment.payment_runtime_graph' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisRefine.Payment.payment_runtime_from_forms : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (writes : AspisRefine.Payment.InvocationWrites)
  (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
  (setWrites :
    solana_pubkey.Pubkey → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result AspisRefine.Payment.ReturnWrites)
  (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
  (instruction : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (priorWrites : AspisRefine.Payment.ReturnWrites)
  (bytes : Aeneas.Std.Array Aeneas.Std.U8 792#usize)
  (hp :
    AspisX1.r1_pool_adapter.process instruction.program_id (AspisRefine.Payment.paymentCpiEntry dc lc infos)
        instruction.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some bytes)))
  (h :
    AspisX1.process_r1_cost_probe_instruction instruction.program_id (AspisRefine.Payment.paymentCpiEntry dc lc infos)
        instruction.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (suffix :
    writes instruction infos = do
      let ws ← setWrites instruction.program_id bytes.to_slice
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (priorWrites ++ ws))),
  ∃ data,
    ↑data.slice = ↑bytes ∧
      AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (instruction.program_id, data))) ∧
        AspisRefine.Payment.ConcreteVerifierAccepts dc lc instruction infos (Option.some (instruction.program_id, data))
'AspisRefine.Payment.payment_runtime_from_forms' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisRefine.Payment.supported_loader_cases : ∀ (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (owner : solana_pubkey.Pubkey)
  (h : AspisX2.pair_forest_dispatch.supported_loader owner = Aeneas.Std.Result.ok Bool.true),
  (∃ loader, AspisX2.solana_sdk_ids.bpf_loader.id = Aeneas.Std.Result.ok loader ∧ owner = loader) ∨
    (∃ loader, solana_sdk_ids.bpf_loader_upgradeable.id = Aeneas.Std.Result.ok loader ∧ owner = loader) ∨
      ∃ loader, AspisX2.solana_sdk_ids.loader_v4.id = Aeneas.Std.Result.ok loader ∧ owner = loader
'AspisRefine.Payment.supported_loader_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
AspisRefine.Payment.verifier_program_checks : ∀ (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (account : AspisX2.solana_account_info.AccountInfo) (selected : solana_pubkey.Pubkey)
  (h :
    AspisX2.pair_forest_dispatch.require_verifier_program account selected =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  account.key = selected ∧
    account.executable = Bool.true ∧
      account.is_signer = Bool.false ∧
        account.is_writable = Bool.false ∧
          AspisX2.pair_forest_dispatch.supported_loader account.owner = Aeneas.Std.Result.ok Bool.true
'AspisRefine.Payment.verifier_program_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites : (writes : AspisRefine.Payment.InvocationWrites) → Prop
'AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisContracts.RuntimeReturnData.paymentSetWrite : (setWrites :
    solana_pubkey.Pubkey → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result AspisRefine.Payment.ReturnWrites) →
  Prop
'AspisContracts.RuntimeReturnData.paymentSetWrite' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Quot.sound,
 solana_pubkey.Pubkey]
```
