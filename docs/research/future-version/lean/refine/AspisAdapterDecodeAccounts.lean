import AspisAdapterSuccess

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts

theorem try_branch_continue {α ε : Type} (r : core.result.Result α ε) (v : α)
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have he := core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    cases he
    rfl
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have he := Result.ok_injective h
    cases he

theorem source_try_ok {α ε : Type} (p : Result (core.result.Result α ε))
    (r : core.result.Result α ε) (v : α)
    (hp : p = .ok r)
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    p = .ok (.Ok v) := by
  rw [try_branch_continue r v hb] at hp
  exact hp

theorem map_err_ok {α ε δ F : Type} (f : core.ops.function.FnOnce F ε δ)
    (r : core.result.Result α ε) (c : F) (v : α)
    (h : core.result.Result.map_err f r c = .ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.map_err] at h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    rfl
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨mapped,_,h⟩ := bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    cases he

theorem source_map_err_try_ok {α ε δ F : Type}
    (p : Result (core.result.Result α ε)) (r : core.result.Result α ε)
    (f : core.ops.function.FnOnce F ε δ) (c : F)
    (r' : core.result.Result α δ) (v : α)
    (hp : p = .ok r) (hm : core.result.Result.map_err f r c = .ok r')
    (hb : core.result.Result.Insts.CoreOpsTry.branch r' = .ok (.Continue v)) :
    p = .ok (.Ok v) := by
  have he := map_err_ok f r c v (source_try_ok _ r' v hm hb)
  simpa only [he] using hp

theorem decode_master_box_success (bytes : Slice U8) (m : PoolV1PairForestMasterV1)
    (h : r1_pool_adapter.decode_master_box bytes = .ok (.Ok m)) :
    decode_pool_v1_pair_forest_master_v1 bytes = .ok (.Ok m) := by
  unfold r1_pool_adapter.decode_master_box at h
  accepted_steps h
  all_goals
    have hout := core.result.Result.Ok.inj (Result.ok_injective h)
    cases hout
    solve_by_elim [source_map_err_try_ok]

theorem decode_checkpoint_box_success (bytes : Slice U8) (c : PoolV1PairForestCheckpointV1)
    (h : r1_pool_adapter.decode_checkpoint_box bytes = .ok (.Ok c)) :
    decode_pool_v1_pair_forest_checkpoint_v1 bytes = .ok (.Ok c) := by
  unfold r1_pool_adapter.decode_checkpoint_box at h
  accepted_steps h
  all_goals
    have hout := core.result.Result.Ok.inj (Result.ok_injective h)
    cases hout
    solve_by_elim [source_map_err_try_ok]

#print axioms try_branch_continue
#print axioms source_try_ok
#print axioms map_err_ok
#print axioms decode_master_box_success
#print axioms decode_checkpoint_box_success
end AspisRefine.Adapter
