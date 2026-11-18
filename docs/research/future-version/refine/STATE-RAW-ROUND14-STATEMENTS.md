# STATE-RAW round 14 — ASQ8 classification completeness: full statements, contracts and proofs

All new elaborated theorem signatures, expanded target predicates, actual source selection and SDK bytes boundary:

```text
AspisRefine.State.RawSpend13.payment_nullifier_total14 : ∀
  (payment : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1),
  ∃ nf, payment.nullifier = Aeneas.Std.Result.ok nf
AspisRefine.State.RawSpend13.terminal_classification14 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run solana pool accounts data slot rent () [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), ()), out)),
  ∃ inputs layout account nf,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout) ∧
        accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok account ∧
          inputs.request.public.nullifier = Aeneas.Std.Result.ok nf
AspisRefine.State.RawSpend13.successful_asq8_is_spend14 : ∀
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (program : ix.program_id = pool) (tag : List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8]),
  ∃ key nf,
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf
'AspisRefine.State.RawSpend13.payment_nullifier_total14' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawSpend13.terminal_classification14' depends on axioms: [propext,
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
'AspisRefine.State.RawSpend13.successful_asq8_is_spend14' depends on axioms: [propext,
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
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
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
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

## Source and axiom ledger

### AspisStateRawClassification14.lean

Source `docs/research/future-version/lean/refine/AspisStateRawClassification14.lean`, SHA256 `4c3797ae5aa68f97d6f771a29af049f5a68453981e87d77a6e0339cfef489776`, attempt `STATE-RAW-r14-AspisStateRawClassification14-1795004032756121000`.

Declarations: `payment_nullifier_total14` :14, `terminal_classification14` :23, `successful_asq8_is_spend14` :51.

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpend13

/-! ASQ8 classification on the unchanged raw Execution21 carrier. Source
success is obtained from RuntimePoolOutcome3, not from a Spend1 premise.
Both constructors of the actual payment enum are covered. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open RawDesign1
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The emitted payment accessor is total on both actual request kinds. -/
theorem payment_nullifier_total14
    (payment : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) :
    ∃ nf : Nullifier1,
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier payment = .ok nf := by
  cases payment <;> exact ⟨_,rfl⟩

/-- Successful terminal source forces the loader and planner to succeed and
selects an actual marker account. No owner/borrow/address hypothesis is needed
for classification; those are retained by the separate admission theorems. -/
theorem terminal_classification14
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent () [] = .ok ((.Ok (),()),out)) :
    ∃ inputs layout account nf,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf := by
  have simulation := run_simulation solana pool accounts data slot rent () []
  unfold Projects at simulation
  rw [h] at simulation
  simp only [bind_ok] at simulation
  have plain : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent () = .ok (.Ok (),()) := simulation.symm
  obtain ⟨hostOut,hhost⟩ := terminal_process_call solana pool accounts data slot rent () () plain
  obtain ⟨inputs,layout,marker,plan,created,rt1,rt2,host1,verified,master,image,
    load,prepare,verify,masterIndex,settle,encoded,write⟩ :=
    terminal_handler_calls solana _ pool accounts data slot rent () () () hostOut hhost
  have planned := prepare_layout_call solana pool accounts inputs rent () rt1 layout marker plan created prepare
  obtain ⟨laneAccount,pageAccount,account,pageWrite,laneEnd,laneIndex,index,rest⟩ :=
    terminal_write_boundaries accounts layout inputs.lane verified image created write
  obtain ⟨nf,nullifier⟩ := payment_nullifier_total14 inputs.request.public
  exact ⟨inputs,layout,account,nf,load,planned,index,nullifier⟩

/-- CLASSIFICATION COMPLETENESS: every successful raw Pool ASQ8 call is a
Spend1, with its source-loaded request, actual selected key and nullifier.
The sole runtime premise is the adopted same-frame compiler instance. -/
theorem successful_asq8_is_spend14
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8]) :
    ∃ key nf, Spend1 pool (.call ix accounts signers before after true body) key nf := by
  obtain ⟨source,log,computed⟩ := outcome program rfl
  obtain ⟨slot,rent,terminal⟩ := RawPool8.terminal_dispatch8 sliceEq pool accounts ix.data.slice log computed tag
  obtain ⟨inputs,layout,account,nf,load,planned,index,nullifier⟩ :=
    terminal_classification14 pool accounts ix.data.slice slot rent log terminal
  exact ⟨account.key,nf,program,tag,inputs,layout,account,load,nullifier,planned,index,rfl⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @payment_nullifier_total14
#check @terminal_classification14
#check @successful_asq8_is_spend14
#print axioms payment_nullifier_total14
#print axioms terminal_classification14
#print axioms successful_asq8_is_spend14
end AspisRefine.State.RawSpend13
end
```
