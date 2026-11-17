# P1-ACC round 27: formal bridge obstruction

Status: target not yet established. The requested operational source-to-validator
bridge was not delivered. This record reports an obstruction in the current
formal premises, not a complete refinement or an on-chain counterexample.

## Statements, classification and limits

- `successful_observation_erased_body27`: `lean/refine/AspisHandlerBridgeObstruction27.lean:21`.
- `occurrence25_with_erased_committed_source27`: `lean/refine/AspisHandlerBridgeObstruction27.lean:41`.
- `erased_transaction_no_settlement27`: `lean/refine/AspisHandlerBridgeObstruction27.lean:66`.

All three are model/countermodel theorems. None is a local source-function
refinement, a complete pinned refinement, or a composed security result.

`successful_observation_erased_body27` constructs a finite successful invoke
sequence with one attempt under the total successful round-26 interpreter.
The independent body `.atom s.accounts s.accounts` has zero children. This
example does not assert that the supplied body evaluates that sequence.

`occurrence25_with_erased_committed_source27` preserves any supplied successful
pinned source call, obtains HandlerSuccess19 for it, and exhibits the exact
round-24 committed erased transaction alongside a proved occurrence25
satisfier. The source premise is conditional: no new successful pinned input
or deployed trace is constructed. The erased transaction is admitted by the
abstract TransactionRealisation21 relation with True interpretations, exactly
as in round 24; it is not asserted to be a real validator execution.

`erased_transaction_no_settlement27` proves the erased transaction has no
settlementPayout22 occurrence for any indices, statement, amount, destination,
vault or validation predicates. It is unconditional in source success.

Full fresh #check and #print axioms output (P1-ACC-r27-obstruction-1):

```text
AspisHandlerBridgeObstruction27.lean:92:4: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp [directCalls22] at hcpi

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
AspisRefine.Payment.successful_observation_erased_body27 : ∀ (read : AspisRefine.Occurrence25.Reads)
  (caller : solana_pubkey.Pubkey) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (s : AspisRefine.Occurrence25.State),
  AspisContracts.RuntimeCpi.occurrence25 (fun x x_1 x_2 x_3 => True) read (AspisRefine.Occurrence25.enteringStep read) ∧
    ∃ outs endCursor after,
      AspisRefine.Occurrence25.Sequence (AspisRefine.Occurrence25.enteringStep read) [0] 0 s
          [AspisRefine.Occurrence25.Operation.invoke
              { caller := caller, instruction := ix, infos := infos, method := AspisRefine.Occurrence25.Method.invoke }]
          outs endCursor after ∧
        (AspisRefine.Occurrence25.attempts outs).length = 1 ∧
          (AspisRefine.Payment.directCalls22 (AspisRefine.Payment.Execution21.atom s.accounts s.accounts)).length = 0
'AspisRefine.Payment.successful_observation_erased_body27' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Payment.occurrence25_with_erased_committed_source27 : ∀ (read : AspisRefine.Occurrence25.Reads)
  (r : AspisRefine.Payment.PaymentRun19) (ix : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (b a s : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (source :
    AspisRefine.Payment.SourceCall21 r (AspisRefine.Payment.Execution21.call ix accounts signers b a Bool.true body)),
  AspisContracts.RuntimeCpi.occurrence25 (fun x x_1 x_2 x_3 => True) read (AspisRefine.Occurrence25.enteringStep read) ∧
    AspisRefine.Payment.HandlerSuccess19 r ∧
      AspisRefine.Payment.TransactionRealisation21 (fun x x_1 => True) (fun x x_1 x_2 x_3 x_4 x_5 x_6 => True)
          (fun x x_1 x_2 x_3 => True) r (AspisRefine.Payment.erasedTransaction24 ix accounts signers s) ∧
        (AspisRefine.Payment.erasedTransaction24 ix accounts signers s).committed = Bool.true ∧
          ∀ (ri ci : ℕ) (cpi : AspisRefine.Payment.Execution21),
            ¬∃ rootIx rootAccounts rootSigners rb ra childBody,
                (AspisRefine.Payment.erasedTransaction24 ix accounts signers s).instructions[ri]? =
                    Option.some
                      (AspisRefine.Payment.Execution21.call rootIx rootAccounts rootSigners rb ra Bool.true childBody) ∧
                  (AspisRefine.Payment.directCalls22 childBody)[ci]? = Option.some cpi
'AspisRefine.Payment.occurrence25_with_erased_committed_source27' depends on axioms: [propext,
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
AspisRefine.Payment.erased_transaction_no_settlement27 : ∀
  (atom : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (invoke :
    AspisX2.solana_instruction.Instruction →
      Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
        List solana_pubkey.Pubkey →
          AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Bool → AspisRefine.Payment.Execution21 → Prop)
  (rollback :
    AspisX2.PhysicalAccountState →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (r : AspisRefine.Payment.PaymentRun19) (ix : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (s : AspisX2.PhysicalAccountState) (statement : AspisR1.LiteralTranscript.Public) (vault : solana_pubkey.Pubkey)
  (ri ci : ℕ) (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
  (x : AspisR1.LiteralTranscript.Public) (amount : ℕ) (destination : AspisRefine.Adapter.Address),
  ¬AspisRefine.Payment.settlementPayout22 atom invoke rollback (fun x => r)
      (fun x => AspisRefine.Payment.erasedTransaction24 ix accounts signers s) (fun x => statement) (fun x => vault) ri
      ci H x amount destination
'AspisRefine.Payment.erased_transaction_no_settlement27' depends on axioms: [propext,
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

## Every hypothesis and input

- `read`, `caller`, `ix`, `infos`, `s`: arbitrary interpreter data. No behavior
  hypothesis. `enteringStep` has a nonempty all-operations domain and is total;
  its occurrence25 property is proved in accepted round 26. The constructed
  primitive succeeds. No empty-domain or failed-call argument is used.
- `r`, source-root instruction/accounts/signers/endpoints/body: data of the
  successful root being considered. `source : SourceCall21 r (.call ... true
  body)` selects precisely the successful source domain already named by the
  brief. It contains the pinned emitted handler equation. It says nothing
  about this body's immediate children (SourceCall21's existing definition).
- `atom`, `invoke`, `rollback`: arbitrary predicates in the existing event's
  signature; no validity assumption is made in the no-settlement theorem.
- Remaining run, statement, vault, indices, oracle H, amount and destination
  arguments are arbitrary event data, with constant run/transaction functions
  explicitly displayed in the statement. They do not encode attribution.

No additional behavioral precondition, PlatformWord64, new trust adoption,
whole-handler child-list equality, settlement attribution, or generic Sequence
hypothesis was added. The actual source/evaluator/validator correspondence
was not supplied by a renamed field or callback.

## Why the requested discharge cannot be claimed from these premises

The formal contract at contracts/RuntimeCpi_occurrence25.lean:260 quantifies
only over Reached, Reads and Step. Reached and Step have no PaymentRun19,
Transaction21, validator-root body, or primitive emitted-result argument.
Conforms gives faithful endpoints for an observed attempt, but does not relate
its frame body to a source operational evaluation. Sequence composes supplied
observations and likewise has no independent validator-root argument.
SourceCall21 ignores the root body. Thus the current formal conjunction admits
the erased tree for every supplied successful source run, even with the
nonvacuous successful occurrence interpreter. The second theorem is that exact
conditional countermodel. The first shows why merely adding a generic Sequence
premise would not identify the independently supplied body either.

For any supplied successful source root, this gives a countermodel to
identifying its independently supplied validator body from the current
abstract premises. Existence of a successful pinned input is not proved here.
It does NOT refute the intended statement restricted to an independently
specified actual source/validator evaluator, and does not prove that such an
evaluator cannot be defined and refined. In particular, comments describing
Step as actual execution cannot substitute for its missing formal instance.

The existing AspisPoolHandlerExactCalls, AspisPoolSeedCreationTrace and
AspisPoolSettlementPath statements yield source call equations. Those facts
remain valid on r when the validator body is erased: changing the independent
body does not change the emitted pure evaluation or any of those equations.
Their source hashes and accepted receipts are in ROUND27-INPUTS. No model or
pinned emission was changed to make this countermodel possible.

The brief's stop-and-report rule is applied to this universal implication;
no claimed erased-tree exclusion, source-settlement transport, or revised
probability theorem is substituted for the requested bridge.

The next concrete work is to define the independent concrete source-operation
and validator evaluation interface, bind its primitive outcomes to the pinned
Solana runtime and verifier-host calls, then prove by source control flow that
this evaluator produces the root body. An evaluator derivation may encode
local operational rules, but must not assume the whole-handler child sequence
or settlement attribution as a field. This record does not claim that work.

## Probability theorem: before and after

No attribution conjunct was discharged from settlementPayout22. The original
produced_settlement_without_extraction_bound23 is unchanged, before = after:
same producer, event, carriers, root/CPI indices, query budget and loss terms.
Adding an unused occurrence25 hypothesis would not establish the requested
result, so no such restatement was made. The full original #check is reproduced
below from accepted X20 receipt P1-ACC-r23-bound-1 (source hash freshly verified
in ROUND27-INPUTS). This is reused evidence, not a fresh compilation.

```text
AspisRefine.Payment.produced_settlement_without_extraction_bound23 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
  (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap) (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
  (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
  (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
  (ContractClone : AspisContracts.TrustedStd.rangeClone) (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (fallback : AspisRefine.Stage2.EntryContext)
  (defaultInput : AspisR1.OraclePortStoredExperimentC4.Input)
  (A :
    AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
      (AspisRefine.Payment.PaymentRun19 × AspisRefine.Payment.Transaction21))
  (Q : ℕ)
  (hq :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H A).1.length ≤ Q)
  (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x : AspisR1.LiteralTranscript.Public)
  (amount : ℕ) (destination : AspisRefine.Adapter.Address)
  (atom : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (invoke :
    AspisX2.solana_instruction.Instruction →
      Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
        List solana_pubkey.Pubkey →
          AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Bool → AspisRefine.Payment.Execution21 → Prop)
  (rollback :
    AspisX2.PhysicalAccountState →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (rootIndex cpiIndex : ℕ) (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (enter : AspisRefine.Payment.Targets.ValidatorEntry)
  (entryReconstruction : AspisRefine.Payment.Targets.EntryReconstruction dc lc enter)
  (entryBorrowDomain : AspisRefine.Payment.Targets.EntryBorrowDomain dc lc)
  (execute : AspisRefine.Payment.Targets.ValidatorExecution)
  (pinnedExecution :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.PinnedExecution
        (AspisRefine.Payment.runContext19 dc lc ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H)
            fallback).program_id
        execute)
  (writes : AspisRefine.Payment.InvocationWrites)
  (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
  (setWrites :
    solana_pubkey.Pubkey → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result AspisRefine.Payment.ReturnWrites)
  (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
  (setterSuffix :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.SetterSuffix dc lc
        (AspisRefine.Payment.runContext19 dc lc ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H)
            fallback).program_id
        writes setWrites)
  (imageHash : solana_pubkey.Pubkey → Aeneas.Std.U64 → String)
  (idImage :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
          (fun H =>
            (AspisRefine.Payment.contextInput23 defaultInput
                (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                  fallback)).statement)
          vault rootIndex cpiIndex H x amount destination →
        AspisRefine.Payment.Targets.VerifierImageAt imageHash
          (AspisRefine.Payment.runContext19 dc lc ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H)
              fallback).program_id
          ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H).slot)
  (computeUnits : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → ℕ) (computeBudget : ℕ)
  (cu :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
          (fun H =>
            (AspisRefine.Payment.contextInput23 defaultInput
                (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                  fallback)).statement)
          vault rootIndex cpiIndex H x amount destination →
        computeUnits H ≤ computeBudget)
  (runtimeDigest :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
          (fun H =>
            (AspisRefine.Payment.contextInput23 defaultInput
                (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                  fallback)).statement)
          vault rootIndex cpiIndex H x amount destination →
        AspisContracts.RuntimeSha256Value.digest H),
  (AspisV8R19.OracleResampling.mean fun H =>
      AspisV8R19.OracleResampling.mean fun coins =>
        AspisV8R19.CausalFirstHitUnionBound.indicator
          (AspisRefine.Payment.payWithoutExtraction19
            (AspisRefine.Payment.settlementPayout22 atom invoke rollback
              (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
              (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
              (fun H =>
                (AspisRefine.Payment.contextInput23 defaultInput
                    (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                      fallback)).statement)
              vault rootIndex cpiIndex)
            D (AspisRefine.Payment.producingProver23 dc lc fallback defaultInput A)
            (AspisRefine.Extension.extendWith
              (AspisRefine.LengthDomain.domain
                (AspisRefine.LengthDomain.lengthLimit
                  (AspisRefine.Payment.producingProver23 dc lc fallback defaultInput A)))
              H g)
            x amount destination coins)) ≤
    AspisR1.BinCombinedMerkleCollision.kappa (Q + 1111) +
            (↑Q * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1 / 2 ^ 126 +
        1 / 2 ^ 454 +
      AspisRefine.Payment.poolJoinLoss19
```

## Validation

One fresh focused compile: AspisHandlerBridgeObstruction27, receipt
P1-ACC-r27-obstruction-1, exit 0, wall 0:01.79, peak RSS 4667880 KiB, swaps 0.
Exact command, source revision/hash, X20 LEAN_PATH, cap, admission, cgroup peak
and full outputs are in P1-ACC-ROUND27-COMPILES.json. The launch checked HOLD
absent and used FV_CAP_G=8 fv_slot.sh, -j1 -M7000 -DElab.async=false;
MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. Only one lane scope ran.
No unchanged compile, full manifest, runtime suite or package replay ran.
One inherited unnecessarySimpa-style warning is recorded; no proof failure.

P1-ACC-ROUND27-EXTERNALS.json audits every printed axiom by exact name against
accepted pinned external mappings: PASS, no unmapped declaration or unapproved
axiom. External symbols in the inherited source/event types remain opaque;
no behavior of an external is inferred without a contract. No new behavior
contract is assumed here. Every external is listed with its trust row.

All five pin/environment hashes were freshly checked; unchanged dependency
receipts and source hashes are in P1-ACC-ROUND27-INPUTS.json. The acc X20 overlay
was reused by reference, with no retired objects or object-tree copying.

Out of scope: per-CPI physical effects (round 28, for STATE), native history,
and POOL-VAULT-CONFIG21. No change to RuntimeCpi-Occurrence25 adoption status,
Rust, emitted Lean, Aeneas/library, keys, accounts or chain state.

Status: target not yet established.
