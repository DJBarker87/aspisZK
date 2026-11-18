import AspisStateRawPoolOld8
import CoreArraySliceOps_poolSliceArrayEq

noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Actual ASQ8 bytes select the actual terminal computation on the SAME
raw data/accounts. No handler-success input or observation carrier is added. -/
theorem terminal_dispatch8 (eq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 pool accounts data [] = .ok (.Ok (),log))
    (tag : data.val.take 4 = [65#u8,83#u8,81#u8,56#u8]) :
    ∃ slot rent, run solana pool accounts data slot rent () [] = .ok ((.Ok (),()),log) := by
  unfold AspisContracts.CoreArraySliceOps.poolSliceArrayEq at eq
  have len : 4 ≤ data.val.length := by
    have length := congrArg List.length tag
    simp only [List.length_take,List.length_cons,List.length_nil] at length
    omega
  have magic : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      data { «end» := 4#usize } = .ok (Array.to_slice (Array.make 4#usize [65#u8,83#u8,81#u8,56#u8])) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Slice.len,Slice.length,UScalar.le_equiv,len,tag,Array.to_slice,Array.make]
  unfold processTrace5 at computed
  trace_steps computed
  all_goals
    have he := Result.ok_injective computed
    cases he
    have dispatch : dispatchTrace5 pool accounts data [] = .ok (.Ok (.Ok ()),log) := by assumption
    unfold dispatchTrace5 at dispatch
    simp only [magic,plain,StateT.bind,StateT.pure,bind_ok,eq] at dispatch
    simp only [Array.to_slice,Array.make,Slice.from_val,decide_true,decide_false,Bool.false_eq_true,
      ite_false,ite_true] at dispatch
    trace_steps dispatch
    all_goals
      have he := Result.ok_injective dispatch
      try casesm* _ × _
      cases he
      try casesm* Unit
      exact ⟨_,_,by assumption⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_dispatch8
#print axioms terminal_dispatch8
end AspisRefine.State.RawPool8
end
