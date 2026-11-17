import AspisStateRuntime6

/-! Status: target not yet established. The terminal instance is connected to
processor.process_instruction's computed trace by its actual source prefix
observations. No physical-state or marker-preservation fact is assumed. -/
noncomputable section
namespace AspisRefine.State.Runtime6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open Aeneas.Std.Result Log5

/-- Source-selected ASQ8 route. These are emitted primitive return values,
not a new runtime row or an assumed log equality. -/
theorem terminal_route_logs
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data empty magic : Slice U8) (height : Usize) (clock : solana_clock.Clock)
    (rent : solana_rent.Rent)
    (emptyResult : Array.to_slice (Std.Array.empty U8) = empty)
    (clear : solana_program.program.set_return_data empty = .ok ())
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (top : processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()))
    (long : ¬ Slice.len data < 4#usize)
    (magicResult : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      data { «end» := 4#usize } = .ok magic)
    (notI : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,56#u8,73#u8]) = .ok false)
    (notC : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,56#u8,67#u8]) = .ok false)
    (notD : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,56#u8,68#u8]) = .ok false)
    (isQ : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,81#u8,56#u8]) = .ok true)
    (clockResult : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
    (rentResult : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (okIsErr : core.result.Result.is_err
      (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError) = .ok false)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1)) :
    processTrace5 program accounts data [] = .ok (.Ok (),log) ↔
    run processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data clock.slot rent () [] = .ok ((.Ok (),()),log) := by
  unfold processTrace5 dispatchTrace5
  simp only [StateT.instMonad,Bind.bind,StateT.bind,StateT.pure,
    MonadLift.monadLift,liftM,MonadLiftT.monadLift,plain,
    emptyResult,clear,stack,top,magicResult,notI,notC,notD,isQ,clockResult,rentResult,
    Aeneas.Std.bind_ok,Aeneas.Std.lift,core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.uncurry,long,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      assumption
  · intro h
    simp only [h,Aeneas.Std.bind_ok,Aeneas.Std.uncurry,okIsErr,StateT.bind,plain,Bool.false_eq_true,Aeneas.Std.bind_tc_eq,↓reduceIte]

theorem terminal_processor_instance_eq31
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data empty magic : Slice U8) (height : Usize) (clock : solana_clock.Clock)
    (rent : solana_rent.Rent)
    (emptyResult : Array.to_slice (Std.Array.empty U8) = empty)
    (clear : solana_program.program.set_return_data empty = .ok ())
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (top : processor.require_transaction_level_invocation_v1 height = .ok (.Ok ()))
    (long : ¬ Slice.len data < 4#usize)
    (magicResult : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      data { «end» := 4#usize } = .ok magic)
    (notI : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,56#u8,73#u8]) = .ok false)
    (notC : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,56#u8,67#u8]) = .ok false)
    (notD : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,56#u8,68#u8]) = .ok false)
    (isQ : Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 magic
      (Array.make 4#usize [65#u8,83#u8,81#u8,56#u8]) = .ok true)
    (clockResult : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
    (rentResult : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
    (okIsErr : core.result.Result.is_err
      (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError) = .ok false)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState) (root : Execution21) :
    AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost root ↔
    AspisContracts.RuntimeFaithful31
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data clock.slot rent () unsigned signed verifier writePost root := by
  have route := terminal_route_logs program accounts data empty magic height clock rent
    emptyResult clear stack top long magicResult notI notC notD isQ clockResult rentResult okIsErr
  constructor
  · intro row committed after log success
    cases after
    exact row committed log ((route log).mpr success)
  · intro row committed log success
    exact row committed () log ((route log).mp success)

set_option pp.fullNames true
#check @terminal_route_logs
#print axioms terminal_route_logs
#check @terminal_processor_instance_eq31
#print axioms terminal_processor_instance_eq31
end AspisRefine.State.Runtime6
end
