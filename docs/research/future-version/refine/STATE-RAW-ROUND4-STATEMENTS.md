# STATE-RAW round 4 — full compiled statements and audits

## AspisStateRawPoolOutcome4.lean

Attempt `STATE-RAW-r4-AspisStateRawPoolOutcome4-1794987965720655000`, SHA256 `409357700398b00f67393c643a46b007273a3e0f42450cbbea4a504b196ad68e`.

```text
def AspisContracts.RuntimePoolOutcome3 : (pool : solana_pubkey.Pubkey) → AspisRefine.Payment.Execution21 → Prop :=
fun pool x =>
  match x with
  | AspisRefine.Payment.Execution21.call ix accounts signers before tentative success body =>
    ix.program_id = pool →
      success = Bool.true →
        AspisX2.processor.process_instruction pool accounts ix.data.slice =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
          ∃ log,
            AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log)
  | x => True
AspisRefine.State.RawPoolOutcome4.outcome_satisfier4 : ∀ (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (source :
    AspisX2.processor.process_instruction pool accounts ix.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisContracts.RuntimePoolOutcome3 pool
    (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
AspisRefine.State.RawPoolOutcome4.failed_satisfier4 : ∀ (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21),
  AspisContracts.RuntimePoolOutcome3 pool
    (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.false body)
AspisRefine.State.RawPoolOutcome4.gap_inapplicable4 : ∀ (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (program : ix.program_id = pool)
  (data : ix.data.slice = AspisRefine.State.RawOccurrenceGap3.emptyData3)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21),
  ¬AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
AspisRefine.State.RawPoolOutcome4.nested_special_case4 : ∀ (pool : solana_pubkey.Pubkey) (height top : Aeneas.Std.Usize)
  (root : AspisRefine.Payment.Execution21) (outcome : AspisContracts.RuntimePoolOutcome3 pool root),
  AspisContracts.RuntimePoolNestedOutcome15 pool height top root
'AspisRefine.State.RawPoolOutcome4.outcome_satisfier4' depends on axioms: [propext,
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
'AspisRefine.State.RawPoolOutcome4.failed_satisfier4' depends on axioms: [propext,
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
'AspisRefine.State.RawPoolOutcome4.gap_inapplicable4' depends on axioms: [propext,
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
'AspisRefine.State.RawPoolOutcome4.nested_special_case4' depends on axioms: [propext,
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

Exact source (including every hypothesis and proof):

```lean
import AspisStateRawOccurrenceGap3
import RuntimePoolNestedOutcome15

/-! STATE-RAW round 4. Single raw execution carrier; no observation transport. -/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Combined30

/-- INSTANCE of the ADOPTED compiler/translation class (owner, 10 November:
AllocatorABICompilerSourceToELF plus emission fidelity F1/F2, Pool ELF measured
by F2). Classification: STATE-RAW-20261118.md, round-3 lead ruling, following
VAULT-CONS-20261117.md's classification of RuntimePoolNestedOutcome15.
Not a new trust request. At EVERY height, a successful raw Pool call executes
the emitted processor on THIS call's accounts and instruction bytes. Its log
is computed by processTrace5, exactly the computation indexed by the adopted
RuntimeFaithfulPool6 endpoint formula. No endpoint, preservation, raw-child/log
bijection, read snapshot, or primitive interpretation is included in this row.
Those retain their separate adopted boundaries. Failed calls impose no clause. -/
def _root_.AspisContracts.RuntimePoolOutcome3
    (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = pool → success = true →
      processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ()) ∧
      ∃ log, AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
        .ok (.Ok (),log)
  | _ => True
end AspisX2

namespace AspisRefine.State.RawPoolOutcome4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31

/-- Successful structural satisfier, conditional on an actual emitted success.
No synthetic successful processor evaluation is invented. Body and physical
endpoints are unrestricted by this outcome-only compiler instance. -/
theorem outcome_satisfier4 (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21)
    (source : processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ())) :
    AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body) := by
  intro _ _
  exact ⟨source,Log5.process_success_logged pool accounts ix.data.slice source⟩

/-- Unconditional failed-call satisfier; includes aborts and rejected prefixes. -/
theorem failed_satisfier4 (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21) :
    AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after false body) := by
  intro _ impossible
  cases impossible

/-- The round-3 same-frame empty-input witness violates this compiler instance.
Thus same_frame_gap3 cannot supply a counterinterpretation after this instance
is required, independently of endpoint/owner/completeness interpretations. -/
theorem gap_inapplicable4 (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (data : ix.data.slice = RawOccurrenceGap3.emptyData3)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21) :
    ¬ AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body) := by
  intro row
  have source := (row program rfl).1
  rw [data] at source
  exact RawOccurrenceGap3.empty_source_rejected3 pool accounts source

/-- RuntimePoolNestedOutcome15 is the nested restriction of the all-height
compiler instance: project source success and add its existing height guards.
The general instance also supplies the computed log; the narrow one needs
only success. No height equality or rejected-run endpoint is assumed. -/
theorem nested_special_case4 (pool : solana_pubkey.Pubkey) (height top : Usize)
    (root : Execution21) (outcome : AspisContracts.RuntimePoolOutcome3 pool root) :
    AspisContracts.RuntimePoolNestedOutcome15 pool height top root := by
  cases root with
  | atom _ _ => trivial
  | seq _ _ => trivial
  | call ix accounts signers before after success body =>
    intro program _ _ _ committed
    exact (outcome program committed).1

set_option pp.fullNames true
set_option pp.piBinderNames true
#print AspisContracts.RuntimePoolOutcome3
#check @outcome_satisfier4
#check @failed_satisfier4
#check @gap_inapplicable4
#check @nested_special_case4
#print axioms outcome_satisfier4
#print axioms failed_satisfier4
#print axioms gap_inapplicable4
#print axioms nested_special_case4
end AspisRefine.State.RawPoolOutcome4
end
```

## AspisStateRawSource4.lean

Attempt `STATE-RAW-r4-AspisStateRawSource4-1794988270239947000`, SHA256 `17f1abf73c8fb5f1121afe64fded0caf26f83b14337796313078fcc6c60e2cb0`.

```text
AspisRefine.State.RawSource4.process_source4 : ∀ (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (computed :
    AspisRefine.State.Log5.processTrace5 pool accounts data [] =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log)),
  ∃ kind, AspisRefine.Pool.VaultConfig.Write6.SourceLog solana pool accounts kind log
'AspisRefine.State.RawSource4.process_source4' depends on axioms: [propext,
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

Exact source (including every hypothesis and proof):

```lean
import AspisStateRawPoolOutcome4
import AspisVaultRootAccounting16

/-! Dispatcher facts for the source computation selected by the raw outcome.
No independently supplied handler-success or SourceLog premise. -/
noncomputable section
namespace AspisRefine.State.RawSource4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 VaultCons.Hybrid16 VaultConfig
open AspisRefine.State.Log5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The SAME successful computed processor log belongs to one of the four
emitted handlers. This is source inversion, not an all-handler preservation
assertion or an assumed ComputedRoot16 package. -/
theorem process_source4 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 pool accounts data [] = .ok (.Ok (),log)) :
    ∃ kind, Write6.SourceLog solana pool accounts kind log := by
  unfold processTrace5 at computed
  trace_steps computed
  all_goals
    have he := Result.ok_injective computed
    cases he
    have dispatch : dispatchTrace5 pool accounts data [] = .ok (.Ok (.Ok ()),log) := by
      assumption
    unfold dispatchTrace5 at dispatch
    trace_steps dispatch
    all_goals
      have he := Result.ok_injective dispatch
      try casesm* _ × _
      cases he
      try casesm* Unit
      first
      | exact ⟨.initialize,.«initialize» data _ _ _ _ (by assumption)⟩
      | exact ⟨.checkpoint,.checkpoint data _ _ _ _ (by assumption)⟩
      | exact ⟨.deposit,.deposit data _ _ _ _ (by assumption)⟩
      | exact ⟨.terminal,.terminal data _ _ _ _ _ (by assumption)⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @process_source4
#print axioms process_source4
end AspisRefine.State.RawSource4
end
```

## AspisStateRawOccurrence4.lean

Attempt `STATE-RAW-r4-AspisStateRawOccurrence4-1794988286814248000`, SHA256 `286f6cf01a55ed88130538ea3e6e451115045707da43617306e368ae9dbabc88`.

```text
@AspisRefine.State.RawOccurrence4.pool_position4 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (before : AspisX2.PhysicalAccountState) (prior tail : List (AspisRefine.Pool.Combined30.Entry R))
  (call : AspisRefine.Pool.Logged28.CallRecord R),
  AspisRefine.Pool.Faithful31.fold u s v w before (prior ++ AspisRefine.Pool.Combined30.Entry.pool call :: tail) =
    AspisRefine.Pool.Faithful31.fold u s v w
      (AspisRefine.Pool.Faithful31.poolEffect u s (AspisRefine.Pool.Faithful31.fold u s v w before prior) call) tail
AspisRefine.State.RawOccurrence4.frame_reads4 : ∀ (ix : AspisX2.solana_instruction.Instruction)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (owner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo)
  (passed : accounts.index_usize i = Aeneas.Std.Result.ok account)
  (guard : AspisX2.core.cell.Ref (Aeneas.Std.Slice Aeneas.Std.U8))
  (release :
    Aeneas.Std.core.result.Result (AspisX2.core.cell.Ref (Aeneas.Std.Slice Aeneas.Std.U8))
        AspisX2.solana_program_error.ProgramError →
      Unit)
  (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (read : account.try_borrow_data = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok guard, release))
  (deref : AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = Aeneas.Std.Result.ok bytes),
  account.owner = (before account.key).copied_owner ∧ bytes = (before account.key).copied_data.deref
AspisRefine.State.RawOccurrence4.system_position4 : ∀ (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (before : AspisX2.PhysicalAccountState)
  (prior tail : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (call : AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (_computed :
    AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
      Aeneas.Std.Result.ok
        (Aeneas.Std.core.result.Result.Ok (), prior ++ AspisRefine.Pool.Combined30.Entry.pool call :: tail))
  (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
  (funding :
    AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call (AspisRefine.Pool.Faithful31.fold u s v w before prior))
  (payer target key : solana_pubkey.Pubkey) (config : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config Bool.true)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call)
  (marker : AspisRefine.State.Fold8.ExistingMarker8 pool (AspisRefine.Pool.Faithful31.fold u s v w before prior) key),
  payer ≠ key ∧
    (AspisRefine.Pool.Faithful31.poolEffect u s (AspisRefine.Pool.Faithful31.fold u s v w before prior) call
            key).copied_owner =
        (AspisRefine.Pool.Faithful31.fold u s v w before prior key).copied_owner ∧
      (↑(AspisRefine.Pool.Faithful31.poolEffect u s (AspisRefine.Pool.Faithful31.fold u s v w before prior) call
                    key).copied_data.deref).length =
          (↑(AspisRefine.Pool.Faithful31.fold u s v w before prior key).copied_data.deref).length ∧
        (AspisRefine.Pool.Faithful31.poolEffect u s (AspisRefine.Pool.Faithful31.fold u s v w before prior) call
                key).copied_data =
            (AspisRefine.Pool.Faithful31.fold u s v w before prior key).copied_data ∧
          (key ≠ target →
            AspisRefine.Pool.Faithful31.poolEffect u s (AspisRefine.Pool.Faithful31.fold u s v w before prior) call
                key =
              AspisRefine.Pool.Faithful31.fold u s v w before prior key)
AspisRefine.State.RawOccurrence4.f2_same_frame4 : ∀ (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6) (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6)
  (ix : AspisX2.solana_instruction.Instruction) (program : ix.program_id = pool)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21)
  (complete :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState)
  (faithful :
    AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (owner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
  (funding :
    ∀ (prior : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
      (call : AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1)
      (tail : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1)),
      AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
          Aeneas.Std.Result.ok
            (Aeneas.Std.core.result.Result.Ok (), prior ++ AspisRefine.Pool.Combined30.Entry.pool call :: tail) →
        AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call
          (AspisRefine.Pool.Faithful31.fold u s v w before prior)),
  exec ix before = Option.some after ∧
    AspisX2.processor.process_instruction pool accounts ix.data.slice =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
      AspisRefine.State.Fold8.EntryOwner8 accounts before ∧
        (∀ (i : Aeneas.Std.Usize) (account : AspisX2.solana_account_info.AccountInfo),
            accounts.index_usize i = Aeneas.Std.Result.ok account →
              ∀ (guard : AspisX2.core.cell.Ref (Aeneas.Std.Slice Aeneas.Std.U8))
                (release :
                  Aeneas.Std.core.result.Result (AspisX2.core.cell.Ref (Aeneas.Std.Slice Aeneas.Std.U8))
                      AspisX2.solana_program_error.ProgramError →
                    Unit)
                (bytes : Aeneas.Std.Slice Aeneas.Std.U8),
                account.try_borrow_data = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok guard, release) →
                  AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = Aeneas.Std.Result.ok bytes →
                    bytes = (before account.key).copied_data.deref) ∧
          (∀ (plan : AspisX2.pair_forest.InitializePlanV1),
              AspisX2.pair_forest.plan_initialize_accounts_v1 pool accounts =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok plan) →
                ∃ mint account,
                  accounts.index_usize 9#usize = Aeneas.Std.Result.ok mint ∧
                    accounts.index_usize 10#usize = Aeneas.Std.Result.ok account ∧
                      ¬AspisRefine.State.Fold8.ExistingMarker8 pool before account.key) ∧
            ∃ log,
              AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), log) ∧
                (∃ kind,
                    AspisRefine.Pool.VaultConfig.Write6.SourceLog
                      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts
                      kind log) ∧
                  after = AspisRefine.Pool.Faithful31.fold u s v w before log ∧
                    ∀ (prior : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
                      (call : AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1)
                      (tail : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1)),
                      log = prior ++ AspisRefine.Pool.Combined30.Entry.pool call :: tail →
                        ∀ (payer target key : solana_pubkey.Pubkey) (config : Bool),
                          AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config
                              Bool.true →
                            AspisRefine.Pool.VaultConfig.System5.success call →
                              AspisRefine.State.Fold8.ExistingMarker8 pool
                                  (AspisRefine.Pool.Faithful31.fold u s v w before prior) key →
                                payer ≠ key ∧
                                  AspisX2.systemConfig5
                                        (AspisRefine.Pool.Faithful31.poolEffect u s
                                          (AspisRefine.Pool.Faithful31.fold u s v w before prior) call key) =
                                      AspisX2.systemConfig5
                                        (AspisRefine.Pool.Faithful31.fold u s v w before prior key) ∧
                                    (key ≠ target →
                                      AspisRefine.Pool.Faithful31.poolEffect u s
                                          (AspisRefine.Pool.Faithful31.fold u s v w before prior) call key =
                                        AspisRefine.Pool.Faithful31.fold u s v w before prior key)
'AspisRefine.State.RawOccurrence4.pool_position4' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawOccurrence4.frame_reads4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawOccurrence4.system_position4' depends on axioms: [propext,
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
'AspisRefine.State.RawOccurrence4.f2_same_frame4' depends on axioms: [propext,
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

Exact source (including every hypothesis and proof):

```lean
import AspisStateRawSource4
import AspisStateSystemFunding11
import AspisStateEntryOwner11

/-! STATE-RAW F2: instantiate source/SDK/runtime boundaries on one raw frame.
The successful Pool scope is summarized once by its computed endpoint fold.
System predecessors are prefixes of THAT computed log, never a separately
supplied observation history or guessed raw-child list. Prefix boundary
instances below are the adopted funding-owner row at those exact states.
F3--F9 (bounds, old-marker induction, codec/address joins) are not assumed. -/
noncomputable section
namespace AspisRefine.State.RawOccurrence4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 VaultConfig VaultCons.Trace6

/-- This exact source-log position's predecessor and successor are obtained by
folding the original scope entry and prefix. No root-entry substitution at the
System boundary. The suffix starts at poolEffect on that same predecessor. -/
theorem pool_position4 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (before : PhysicalAccountState)
    (prior tail : List (Entry R)) (call : CallRecord R) :
    fold u s v w before (prior ++ .pool call :: tail) =
      fold u s v w (poolEffect u s (fold u s v w before prior) call) tail := by
  simp only [fold,List.foldl_append,List.foldl_cons,effect]

/-- Input/read correspondence at the selected raw frame. EntryOwner is applied
at the actual accounts index, and the SDK read boundary at root.pre. This is
an entry-snapshot statement, not a stale-handle equation after a CPI. -/
theorem frame_reads4 (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (owner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (i : Usize) (account : solana_account_info.AccountInfo)
    (passed : Slice.index_usize accounts i = .ok account)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (read : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release))
    (deref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    account.owner = (before account.key).copied_owner ∧
      bytes = (before account.key).copied_data.deref :=
  ⟨(owner i account passed).symm,borrow account guard release bytes read deref⟩

/-- SAME-occurrence System application. The only source selectors are the
actual computed log, its positional split and the successful builder/invoke
observations. ExistingMarker is a LOCAL induction domain at that predecessor,
not an all-prefix preservation hypothesis. Full AccountCopy equality retains
its source freshness side condition; owner/data/length need no target exclusion. -/
theorem system_position4
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (before : PhysicalAccountState)
    (prior tail : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (call : CallRecord processor.SolanaPoolCpiRuntimeV1)
    (_computed : Log5.processTrace5 pool accounts ix.data.slice [] =
      .ok (.Ok (),prior ++ .pool call :: tail))
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
    (funding : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call (fold u s v w before prior))
    (payer target key : solana_pubkey.Pubkey) (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call)
    (marker : Fold8.ExistingMarker8 pool (fold u s v w before prior) key) :
    payer ≠ key ∧
    (poolEffect u s (fold u s v w before prior) call key).copied_owner =
      (fold u s v w before prior key).copied_owner ∧
    (poolEffect u s (fold u s v w before prior) call key).copied_data.deref.val.length =
      (fold u s v w before prior key).copied_data.deref.val.length ∧
    (poolEffect u s (fold u s v w before prior) call key).copied_data =
      (fold u s v w before prior key).copied_data ∧
    (key ≠ target → poolEffect u s (fold u s v w before prior) call key =
      fold u s v w before prior key) := by
  have fields := Funding11.system_marker_fields11 u s systemRow call _ pool system payer target key
    config true systemId built ok distinct marker
  exact ⟨Funding11.seeded_marker_payer_exclusion11 call _ funding pool system payer target key
    config systemId built ok distinct marker,fields.1,fields.2.1,fields.2.2,
    fun fresh => Funding11.system_funding_marker_unchanged11 u s systemRow call _ funding
      pool system payer target key config systemId built ok distinct marker fresh⟩

/-- F2 on a selected raw successful Pool frame, at any height. The accounts,
program and data are taken FROM the raw constructor; there are no independently
chosen source inputs or source-success premise. Completeness supplies raw exec;
RuntimePoolOutcome3 supplies emitted success/log computation; the unchanged
RuntimeFaithfulPool6 folds that very log. The adopted funding row is instantiated
only on matching computed source positions, with the same primitive meanings.
The read/owner and AS8I plan consequences below are separate projections of
adopted entry/SDK boundaries, not fields added to the outcome contract. -/
theorem f2_same_frame4
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (writes : Writes6) (exec : Exec6)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body))
    (owner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
    (funding : ∀ prior call tail,
      Log5.processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),prior ++ .pool call :: tail) →
      AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call (fold u s v w before prior)) :
    exec ix before = some after ∧
    processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ()) ∧
    Fold8.EntryOwner8 accounts before ∧
    (∀ i account, Slice.index_usize accounts i = .ok account →
      ∀ guard release bytes,
      solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release) →
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
      bytes = (before account.key).copied_data.deref) ∧
    (∀ plan, pair_forest.plan_initialize_accounts_v1 pool accounts = .ok (.Ok plan) →
      ∃ mint account,
      Slice.index_usize accounts 9#usize = .ok mint ∧
      Slice.index_usize accounts 10#usize = .ok account ∧
      ¬ Fold8.ExistingMarker8 pool before account.key) ∧
    ∃ log, Log5.processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      (∃ kind, Write6.SourceLog
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool accounts kind log) ∧
      after = fold u s v w before log ∧
      ∀ prior call tail, log = prior ++ .pool call :: tail →
      ∀ payer target key config,
      systemCall5 (instruction call) payer target config true → System5.success call →
      Fold8.ExistingMarker8 pool (fold u s v w before prior) key →
      payer ≠ key ∧
      systemConfig5 (poolEffect u s (fold u s v w before prior) call key) =
        systemConfig5 (fold u s v w before prior key) ∧
      (key ≠ target → poolEffect u s (fold u s v w before prior) call key =
        fold u s v w before prior key) := by
  obtain ⟨source,log,computed⟩ := outcome program rfl
  refine ⟨complete.2.1,source,Initialize11.entry_owner_compat11 accounts _ owner,?_,?_,
    log,computed,RawSource4.process_source4 pool accounts ix.data.slice log computed,
    faithful rfl log computed,?_⟩
  · intro _ account _ guard release bytes read deref
    exact borrow account guard release bytes read deref
  · intro plan planned
    exact Initialize11.initialize_root_vault_exclusion11 eqRow (.call ix accounts signers before after true body) borrow pool system
      systemId distinct accounts owner plan planned
  · intro prior call tail split payer target key config built ok marker
    have comp := computed
    rw [split] at comp
    obtain ⟨payerNe,ho,_,hd,whole⟩ := system_position4 pool system distinct ix accounts u s v w before
      prior tail call comp systemRow (funding prior call tail comp) payer target key config systemId built ok marker
    exact ⟨payerNe,Prod.ext ho hd,whole⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @pool_position4
#check @frame_reads4
#check @system_position4
#check @f2_same_frame4
#print axioms pool_position4
#print axioms frame_reads4
#print axioms system_position4
#print axioms f2_same_frame4
end AspisRefine.State.RawOccurrence4
end
```
