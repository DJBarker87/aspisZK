module
public import AspisX2.FunsExternal
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.width 100000
run_cmd do
  let env ← getEnv
  let names : List Name := [`core.cell.RefCell, `core.cell.Ref, `core.mem.maybe_uninit.MaybeUninit, `core.slice.iter.Chunks, `core.str.error.Utf8Error, `alloc.rc.Rc, `solana_pubkey.Pubkey, `solana_hash.Hash, `solana_rent.Rent, `Slice.Insts.CoreCmpPartialEqArray.ne, `Slice.Insts.CoreCmpPartialEqArray.eq, `Shared0Slice.Insts.CoreCmpPartialEqArray.eq, `Shared0Slice.Insts.CoreCmpPartialEqArray.ne, `core.array.Array.map, `core.array.Array.each_ref, `core.bool.Bool.then_some, `core.cell.Ref.Insts.CoreOpsDerefDeref.deref, `core.option.Option.as_ref, `core.option.Option.unwrap_or_default, `core.option.Option.Insts.CoreCmpPartialEqOption.eq, `core.result.Result.is_ok_and, `core.result.Result.is_err, `core.result.Result.ok, `core.result.Result.and_then, `core.slice.Slice.chunks, `core.str.converts.from_utf8, `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from, `alloc.vec.Vec.into_boxed_slice, `solana_account_info.AccountInfo.Insts.CoreCloneClone.clone, `solana_account_info.AccountInfo.impl.lamports, `solana_account_info.AccountInfo.data_len, `solana_account_info.AccountInfo.data_is_empty, `solana_account_info.AccountInfo.try_borrow_data, `solana_hash.Hash.to_bytes, `solana_instruction.account_meta.AccountMeta.new, `solana_instruction.account_meta.AccountMeta.new_readonly, `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT, `solana_program.program.invoke, `solana_program.program.invoke_signed, `solana_program.program.set_return_data, `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, `solana_pubkey.Pubkey.new_from_array, `solana_pubkey.Pubkey.from_str_const, `solana_pubkey.Pubkey.create_with_seed, `solana_pubkey.Pubkey.find_program_address, `solana_pubkey.Pubkey.create_program_address, `solana_pubkey.Pubkey.to_bytes, `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref, `solana_rent.Rent.minimum_balance, `solana_rent.Rent.is_exempt, `solana_sdk_ids.bpf_loader.id, `solana_sdk_ids.bpf_loader_upgradeable.id, `solana_sdk_ids.loader_v4.id, `solana_sdk_ids.native_loader.id, `solana_sdk_ids.system_program.id, `solana_sha256_hasher.hashv, `solana_system_interface.instruction.create_account, `solana_system_interface.instruction.create_account_with_seed, `solana_system_interface.instruction.assign, `solana_system_interface.instruction.assign_with_seed, `solana_system_interface.instruction.transfer, `solana_system_interface.instruction.allocate, `solana_system_interface.instruction.allocate_with_seed, `solana_clock.Clock.Insts.Solana_sysvarSysvar.get, `solana_rent.Rent.Insts.Solana_sysvarSysvar.get, `account_write.write_account_data_v1, `account_write.invoke_copy_v1, `account_write.invoke_copy_two_v1, `account_write.invoke_signed_copy_v1, `account_write.invoke_signed_copy_owner_and_account_v1, `account_write.invoke_signed_copy_two_v1, `account_write.invoke_for_return_data_v1, `processor.runtime_stack_height_v1]
  for n in names do
    let some ci := env.find? n | throwError "missing {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    let deps := ci.type.getUsedConstants.toList.map fun c =>
      let mod := match env.getModuleIdxFor? c with
        | some i => (env.header.moduleNames[i]!).toString
        | none => "CURRENT"
      Json.mkObj [("name", toJson c.toString), ("module", toJson mod)]
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty), ("expr", toJson (repr ci.type).pretty), ("deps", toJson deps)]
    logInfo m!"X19JSON {row.compress}"
