import E2EHarvestAdapterMagic

set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G1
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

theorem process_payment_route (program : solana_pubkey.Pubkey)
    (ac : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (magic : data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])
    (run : process_r1_cost_probe_instruction program ac data = .ok (.Ok ())) :
    ∃ bytes, r1_pool_adapter.process program ac data = .ok (.Ok (some bytes)) := by
  have size := congrArg List.length magic
  rw [List.length_take] at size
  have len : 4 ≤ data.val.length := by simp only [List.length_cons, List.length_nil] at size; omega
  have nz : Slice.len data > 0#usize := by simp [Slice.len]; omega
  have head : Slice.index_usize data 0#usize = .ok 65#u8 := by
    cases eq : data.val with
    | nil => simp [eq] at magic
    | cons x xs =>
      rw [eq] at magic
      have hx : x = 65#u8 := (List.cons.inj magic).1
      simp [Slice.index_usize, eq, hx]
  have diff (a : Array U8 2#usize) :
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 data (Array.to_slice a) = .ok false := by
    have ne : data ≠ Array.to_slice a := by
      intro he
      rw [he] at len
      have ha : a.val.length = 2 := by rw [a.property]; scalar_tac
      simp only [Array.to_slice, Slice.from_val, ha] at len
      omega
    rw [sliceEq, decide_eq_false ne]
  unfold process_r1_cost_probe_instruction at run
  obtain ⟨admit, _, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  cases admit with
  | false => cases Result.ok_injective run
  | true =>
    obtain ⟨res, hp, run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
    cases res with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok value =>
      cases value with
      | some bytes => exact ⟨bytes,hp⟩
      | none =>
        unfold r1_pool_adapter.process at hp
        have tag : 65#u8 ≠ pool_route.CLOSE_CHECKPOINT_TAG := by
          unfold pool_route.CLOSE_CHECKPOINT_TAG
          scalar_tac
        simp only [nz, ite_true, head, bind_tc_eq, bind_ok, tag, ite_false, full_slice, diff,
          Bool.false_eq_true] at hp
        obtain ⟨r,_,hp⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hp
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp

#print axioms process_payment_route
end AspisE2E.PortH.G1
