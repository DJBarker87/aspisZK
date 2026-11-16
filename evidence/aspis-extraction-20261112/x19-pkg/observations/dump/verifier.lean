module
public import AspisX1.FunsExternal
open Lean Elab Command Meta
set_option pp.fullNames true
set_option format.width 100000
run_cmd do
  let env ← getEnv
  let names : List Name := [`core.cell.RefCell, `core.cell.Ref, `core.str.error.Utf8Error, `alloc.collections.TryReserveError, `alloc.rc.Rc, `solana_pubkey.Pubkey, `solana_hash.Hash, `Slice.Insts.CoreCmpPartialEqArray.ne, `Slice.Insts.CoreCmpPartialEqArray.eq, `Shared0Slice.Insts.CoreCmpPartialEqArray.eq, `core.array.Array.map, `core.cell.Ref.Insts.CoreOpsDerefDeref.deref, `core.hint.black_box, `core.iter.traits.iterator.Iterator.any.default, `core.ops.range.Range.Insts.CoreCloneClone.clone, `core.option.OptionShared0T.copied, `core.option.Option.Insts.CoreCmpPartialEqOption.eq, `core.result.Result.unwrap_or_else, `core.result.Result.Insts.CoreCloneClone.clone, `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, `core.slice.Slice.first, `core.slice.Slice.starts_with, `core.str.converts.from_utf8, `core.str.Str.as_bytes, `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from, `alloc.vec.Vec.try_reserve_exact, `alloc.vec.Vec.into_boxed_slice, `solana_account_info.AccountInfo.try_lamports, `solana_account_info.AccountInfo.try_borrow_data, `solana_hash.Hash.to_bytes, `solana_msg.sol_log, `solana_program_error.ProgramError.Insts.CoreCloneClone.clone, `solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from, `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, `solana_pubkey.Pubkey.new_from_array, `solana_pubkey.Pubkey.create_with_seed, `solana_pubkey.Pubkey.create_program_address, `solana_pubkey.Pubkey.to_bytes, `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref, `solana_sdk_ids.bpf_loader_upgradeable.id, `solana_sha256_hasher.hashv, `solana_clock.Clock.Insts.Solana_sysvarSysvar.get, `r1_pool_adapter.write_lamports, `r1_pool_adapter.write_zero_data, `set_return_data_v1]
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
