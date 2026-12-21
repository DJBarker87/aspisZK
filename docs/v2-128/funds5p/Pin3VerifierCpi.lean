import AspisV2.Funs
import AspisV2Pool.Funs

/-!
# Funds Pass 6 — Frozen V2-PIN-3 Verifier CPI, All 10 D1 Constants, and Cross-Crate Binding Proofs

Compiled strictly against the **FROZEN V2-PIN-3** Aeneas translations (zero stale `d43f8547`
V2-PIN-1/2 `AspisV2` on the Lean search path):
- Frozen Verifier: `AspisV2/Types.lean` (`644ae3ce...`) and `AspisV2/Funs.lean` (`fe9969cc...`)
- Frozen Pool:     `AspisV2Pool/Types.lean` (`a62b7fca...`) and `AspisV2Pool/Funs.lean` (`d9243c1d...`)

Proves six concrete frozen-PIN-3 facts:
1. **`pin3_d1_constants`**: verifies all **10** frozen D1 constants by `rfl` (standard axioms only):
   - Verifier (`fe9969cc`): `PROFILE_BINDING` (`f4913821...`), `RELEASE_BINDING` (`3a865fe1...`),
     `f5w24_format.MAGIC` (`ASPIS5FG`), `f5w24_format.DOMAIN_TAG` (`v2-f5h-a2t-gaff-b21-q21-fg`);
   - Pool (`d9243c1d`): `ROOT_PAGE_24_VERSION = 2`, `LANE_ACCOUNT_24_VERSION = 2`,
     `MAGIC_CHECKPOINT_24 = ASPF24C2`, and `POOL_V1_PAIR_FOREST_{MASTER,LANE,CHECKPOINT}_VERSION = 3`.
2. **`pin3_cross_crate_binding_24_eq`**: proves exact equality of frozen
   `AspisV2.r1_pool_adapter_w24.binding_24` (`fe9969cc`) and frozen
   `AspisV2Pool.pair_forest_w24.binding_24` (`d9243c1d`) given `JointSha256Agreement`.
3. **`pin3_process_w24_sound`**: unfolds frozen `AspisV2.r1_pool_adapter_w24.process_w24`
   (`fe9969cc`), recovering `PairForestTerminalRequest24.decode`, the D1 `PROFILE_BINDING` /
   `RELEASE_BINDING` / `pool_program_id` checks, ALL equations linking `stmt`, `live_seq`,
   `payArr`, `live_tree_bytes`, `afterstate_bytes`, and `proofSlice` back to `req`, `data`,
   and `accounts[0..6]`, `verify_unobserved_with_slices`, and `encode_result_w24`.
4. **`pin3_process_r1_cost_probe_w24_sound`**: unfolds frozen
   `AspisV2.process_r1_cost_probe_instruction` (`fe9969cc`) on `ASQ2`-prefixed payloads.
5. **`pin3_load_deposit_inputs_24_leaf_index_exact`**: unfolds frozen
   `AspisV2Pool.pair_forest_w24.load_deposit_inputs_24` (`d9243c1d`) to prove
   `ix.expected_leaf_index = dep.lane.tree.next_leaf_index` on every accepting load.
6. **`pin3_stale_deposit_leaf_index_error_code` & `pin3_load_deposit_inputs_24_stale_leaf_index_err`**:
   proves that `PoolV1ProgramError.StaleDepositLeafIndex` maps to `ProgramError.Custom 0x4153203A`
   (`1095966778`) and that `load_deposit_inputs_24` returns that exact custom error when
   `ix.expected_leaf_index ≠ lane.tree.next_leaf_index`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Funds5P.Pin3VerifierCpi

open Aeneas Aeneas.Std Aeneas.Std.Result

/-! ## Local Monadic Helpers -/

private theorem bind_eq_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let x ← m; f x) = Result.ok b) : ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
  cases hm : m.match with
  | ok a =>
    have hm' : m = .ok a := Result.match.isOk.mp hm
    exact ⟨a, hm', by rw [hm', bind_ok] at h; exact h⟩
  | vis e k =>
    have hm' : m = .vis e k := Result.match.isVis.mp hm
    rw [hm', bind_vis] at h; simp at h
  | div =>
    have hm' : m = .div := Result.match.isDiv.mp hm
    rw [hm', bind_div] at h; simp at h

private theorem passGuard {α : Type} {c : Prop} [Decidable c] {a b x : Result α}
    (h : (if c then a else b) = x) : (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact Or.inr ⟨hc, h⟩

private theorem ok_err_ne_ok {α β : Type} {e : β} {a : α}
    (h : Result.ok (core.result.Result.Err e : core.result.Result α β) =
      Result.ok (core.result.Result.Ok a)) : False := by
  have := Result.ok_injective h; cases this

private theorem from_residual_ne_ok {α ε₁ ε₂ : Type}
    (inst : core.convert.From ε₂ ε₁) (e : ε₁) (a : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst (.Err e) ≠
      Result.ok (core.result.Result.Ok a) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  intro h
  obtain ⟨_, _, h2⟩ := bind_eq_ok_inv h
  exact ok_err_ne_ok h2

private theorem try_branch_continue_of_result {α β : Type}
    {r : core.result.Result α β}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never β) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = Result.ok cf) :
    (∃ a, r = core.result.Result.Ok a ∧ cf = core.ops.control_flow.ControlFlow.Continue a) ∨
    (∃ err, r = core.result.Result.Err err ∧
      cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err err)) := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inl ⟨a, rfl, (Result.ok_injective h).symm⟩
  | Err err =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inr ⟨err, rfl, (Result.ok_injective h).symm⟩

private theorem map_err_ok_inv {α β γ F : Type}
    (inst : core.ops.function.FnOnce F β γ) {f : F}
    {r : core.result.Result α β} {a : α}
    (h : core.result.Result.map_err inst r f = Result.ok (core.result.Result.Ok a)) :
    r = core.result.Result.Ok a := by
  cases r with
  | Ok x =>
    unfold core.result.Result.map_err at h
    exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective h))
  | Err err =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h2⟩ := bind_eq_ok_inv h
    exact False.elim (ok_err_ne_ok h2)

/-! ## 1. All 10 Frozen PIN-3 D1 Constants (`fe9969cc` & `d9243c1d`) -/

/-- All 10 frozen V2-PIN-3 D1 constants: verifier `PROFILE_BINDING` (`f4913821...`),
`RELEASE_BINDING` (`3a865fe1...`), `f5w24_format.MAGIC` (`ASPIS5FG`), and
`f5w24_format.DOMAIN_TAG` (`v2-f5h-a2t-gaff-b21-q21-fg`) on `AspisV2/Funs.lean` (`fe9969cc`),
plus Pool `ROOT_PAGE_24_VERSION = 2`, `LANE_ACCOUNT_24_VERSION = 2`,
`MAGIC_CHECKPOINT_24 = ASPF24C2`, and `POOL_V1_PAIR_FOREST_{MASTER,LANE,CHECKPOINT}_VERSION = 3`
on `AspisV2Pool/Funs.lean` (`d9243c1d`). -/
theorem pin3_d1_constants :
    AspisV2.r1_pool_adapter_w24.PROFILE_BINDING = Array.make 32#usize [
      244#u8, 145#u8, 56#u8, 33#u8, 148#u8, 30#u8, 132#u8, 148#u8, 159#u8,
      196#u8, 247#u8, 109#u8, 1#u8, 234#u8, 92#u8, 21#u8, 213#u8, 133#u8, 93#u8,
      180#u8, 110#u8, 119#u8, 176#u8, 104#u8, 42#u8, 21#u8, 67#u8, 137#u8,
      140#u8, 81#u8, 216#u8, 105#u8 ] ∧
    AspisV2.r1_pool_adapter_w24.RELEASE_BINDING = Array.make 32#usize [
      58#u8, 134#u8, 95#u8, 225#u8, 164#u8, 196#u8, 101#u8, 232#u8, 117#u8,
      170#u8, 209#u8, 1#u8, 107#u8, 90#u8, 210#u8, 199#u8, 140#u8, 229#u8,
      216#u8, 213#u8, 154#u8, 178#u8, 254#u8, 254#u8, 231#u8, 201#u8, 80#u8,
      234#u8, 19#u8, 161#u8, 1#u8, 79#u8 ] ∧
    AspisV2.aspis_r1_cost_probe.f5w24_format.MAGIC =
      Array.make 8#usize [ 65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 53#u8, 70#u8, 71#u8 ] ∧
    AspisV2.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG =
      Array.to_slice (Array.make 26#usize [
        118#u8, 50#u8, 45#u8, 102#u8, 53#u8, 104#u8, 45#u8, 97#u8, 50#u8, 116#u8,
        45#u8, 103#u8, 97#u8, 102#u8, 102#u8, 45#u8, 98#u8, 50#u8, 49#u8, 45#u8,
        113#u8, 50#u8, 49#u8, 45#u8, 102#u8, 103#u8 ]) ∧
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_VERSION = 2#u8 ∧
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_VERSION = 2#u8 ∧
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24 =
      Array.make 8#usize [ 65#u8, 83#u8, 80#u8, 70#u8, 50#u8, 52#u8, 67#u8, 50#u8 ] ∧
    AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_VERSION = 3#u8 ∧
    AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_VERSION = 3#u8 ∧
    AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION = 3#u8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AspisV2.r1_pool_adapter_w24.PROFILE_BINDING; rfl
  · unfold AspisV2.r1_pool_adapter_w24.RELEASE_BINDING; rfl
  · unfold AspisV2.aspis_r1_cost_probe.f5w24_format.MAGIC; rfl
  · unfold AspisV2.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG; rfl
  · unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_VERSION; rfl
  · unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_VERSION; rfl
  · unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.MAGIC_CHECKPOINT_24; rfl
  · unfold AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_VERSION; rfl
  · unfold AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_VERSION; rfl
  · unfold AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION; rfl

/-! ## 2. Frozen PIN-3 Cross-Crate `binding_24` Equality (`fe9969cc` = `d9243c1d`) -/

/-- Explicit cross-crate agreement for the two SHA-256 external declarations scoped separately
under `AspisV2Pool` vs root `AspisV2`. -/
structure JointSha256Agreement : Prop where
  hashv_eq : ∀ s, AspisV2Pool.solana_sha256_hasher.hashv s = solana_sha256_hasher.hashv s
  to_bytes_eq : ∀ h, AspisV2Pool.solana_hash.Hash.to_bytes h = solana_hash.Hash.to_bytes h

/-- **Cross-crate `binding_24` equality on FROZEN V2-PIN-3**:
`AspisV2.r1_pool_adapter_w24.binding_24` (`fe9969cc`) and `AspisV2Pool.pair_forest_w24.binding_24`
(`d9243c1d`) compute the exact same `Result (Array U8 32#usize)` on every input. -/
theorem pin3_cross_crate_binding_24_eq
    (hSha : JointSha256Agreement)
    (profile release pool domain : Array U8 32#usize)
    (output_lane : U8) (checkpoint_sequence live_sequence : U64)
    (payment_bytes : Array U8 316#usize) :
    AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence payment_bytes =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain
      output_lane checkpoint_sequence live_sequence (Array.to_slice payment_bytes) := by
  unfold AspisV2.r1_pool_adapter_w24.binding_24 AspisV2.r1_pool_adapter_w24.sol_hash
    AspisV2Pool.pair_forest_w24.binding_24
  simp only [lift, bind_ok]
  rw [hSha.hashv_eq]
  congr 1
  funext h
  exact (hSha.to_bytes_eq h).symm

/-! ## 3. Frozen PIN-3 Verifier Adapter Unfolding (`process_w24` & `process_r1_cost_probe_instruction`) -/

/-- **Unfolded Frozen PIN-3 `r1_pool_adapter_w24.process_w24` (`fe9969cc`)**:
every accepting execution checks `accounts.len = 7`, decodes `req`, verifies both frozen D1
`PROFILE_BINDING` and `RELEASE_BINDING` plus `pool_program_id`, authenticates master/registry/checkpoint,
derives `(stmt, live_seq)` via `build_stmt_boxed_w24` from `req` and borrowed `accounts[0]`/`accounts[3]`,
extracts `payArr` from `data[113 .. 113 + PAYMENT_STATEMENT_24_BYTES)`, `live_tree_bytes` from
`accounts[3]`, `afterstate_bytes` and `proofSlice` from `accounts[0]`, runs
`verify_unobserved_with_slices`, and returns `encode_result_w24`. -/
theorem pin3_process_w24_sound
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo)
    (data : Slice U8)
    (retVec : alloc.vec.Vec U8)
    (hOk : AspisV2.r1_pool_adapter_w24.process_w24 program_id accounts data =
      Result.ok (core.result.Result.Ok retVec)) :
    Slice.len accounts = 7#usize ∧
    ∃ (ai0 ai1 ai2 ai3 ai4 ai5 ai6 : AspisV2.solana_account_info.AccountInfo)
      (req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
      (poolId : Array U8 32#usize) (poolKey : solana_pubkey.Pubkey)
      (clk : AspisV2.solana_clock.Clock) (masterHash : Array U8 32#usize)
      (v0 v3 : core.cell.Ref (Slice U8)) (back0 back3 : core.result.Result (core.cell.Ref (Slice U8))
        AspisV2.solana_program_error.ProgramError → Unit)
      (sLane sBuf : Slice U8)
      (stmt : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
      (live_seq : U64)
      (paySlice : Slice U8) (payArr : Array U8 316#usize)
      (treeBytes proofBytes : Usize)
      (live_tree_bytes afterstate_bytes proofSlice : Slice U8),
      Slice.index_usize accounts 0#usize = Result.ok ai0 ∧
      Slice.index_usize accounts 1#usize = Result.ok ai1 ∧
      Slice.index_usize accounts 2#usize = Result.ok ai2 ∧
      Slice.index_usize accounts 3#usize = Result.ok ai3 ∧
      Slice.index_usize accounts 4#usize = Result.ok ai4 ∧
      Slice.index_usize accounts 5#usize = Result.ok ai5 ∧
      Slice.index_usize accounts 6#usize = Result.ok ai6 ∧
      AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode data =
        Result.ok (core.result.Result.Ok req) ∧
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        req.verifier_profile AspisV2.r1_pool_adapter_w24.PROFILE_BINDING = Result.ok false ∧
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        req.verifier_release AspisV2.r1_pool_adapter_w24.RELEASE_BINDING = Result.ok false ∧
      r1_pool_adapter_w24.pool_program_id = Result.ok poolId ∧
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 req.pool poolId = Result.ok false ∧
      solana_pubkey.Pubkey.new_from_array req.pool = Result.ok poolKey ∧
      AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24 program_id poolKey req ai1 ai4 ai5 clk.slot =
        Result.ok (core.result.Result.Ok masterHash) ∧
      AspisV2.r1_pool_adapter_w24.check_checkpoint_w24 poolKey req ai1.key masterHash ai2 =
        Result.ok (core.result.Result.Ok ()) ∧
      solana_account_info.AccountInfo.try_borrow_data ai0 =
        Result.ok (core.result.Result.Ok v0, back0) ∧
      solana_account_info.AccountInfo.try_borrow_data ai3 =
        Result.ok (core.result.Result.Ok v3, back3) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref v3 = Result.ok sLane ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref v0 = Result.ok sBuf ∧
      AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 poolKey req ai1.key masterHash ai3 sLane sBuf =
        Result.ok (core.result.Result.Ok (stmt, live_seq)) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
        { start := 113#usize,
          «end» := Usize.wrapping_add 113#usize AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES } =
        Result.ok paySlice ∧
      core.array.TryFromSharedArraySlice.try_from 316#usize paySlice =
        Result.ok (core.result.Result.Ok payArr) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sLane
        { start := AspisV2.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES } =
        Result.ok live_tree_bytes ∧
      AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = Result.ok treeBytes ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sBuf
        { «end» := treeBytes } = Result.ok afterstate_bytes ∧
      AspisV2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES = Result.ok proofBytes ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sBuf
        { start := treeBytes, «end» := Usize.wrapping_add treeBytes proofBytes } =
        Result.ok proofSlice ∧
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        AspisV2.SolanaDigest.Insts.Aspis_coreDigestDigest32
        stmt (some {
          pay_bytes := Array.to_slice payArr,
          live_tree_bytes := live_tree_bytes,
          afterstate_bytes := afterstate_bytes
        }) proofSlice () = Result.ok (core.result.Result.Ok ()) ∧
      AspisV2.r1_pool_adapter_w24.encode_result_w24 req live_seq payArr afterstate_bytes =
        Result.ok (core.result.Result.Ok retVec) := by
  unfold AspisV2.r1_pool_adapter_w24.process_w24 at hOk
  dsimp only at hOk
  rcases passGuard hOk with ⟨_, hOk⟩ | ⟨hLen7, hOk⟩
  · rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩ <;> exact False.elim (ok_err_ne_ok hOk)
  · have hAccLen : Slice.len accounts = 7#usize := by
      simp only [bne_iff_ne, ne_eq, not_not] at hLen7
      exact hLen7
    refine ⟨hAccLen, ?_⟩
    obtain ⟨ai0, hAi0, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai1, hAi1, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai2, hAi2, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai3, hAi3, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai4, hAi4, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai5, hAi5, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai6, hAi6, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨i2, _, hOk⟩ := bind_eq_ok_inv hOk
    rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
    · exact False.elim (ok_err_ne_ok hOk)
    · obtain ⟨r, hDec, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r1, hMap1, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
      rcases try_branch_continue_of_result hBr with ⟨req, hr1Ok, hCf⟩ | ⟨err, _, hCf⟩
      swap; · rw [hCf] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
      rw [hCf] at hOk; dsimp only at hOk
      rw [hr1Ok] at hMap1
      have hDecOk : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode data =
          Result.ok (core.result.Result.Ok req) := by
        rw [hDec, map_err_ok_inv _ hMap1]
      obtain ⟨b, hb, hOk⟩ := bind_eq_ok_inv hOk
      cases hbVal : b with
      | true => rw [hbVal] at hOk; exact False.elim (ok_err_ne_ok hOk)
      | false =>
        rw [hbVal] at hOk hb
        obtain ⟨b1, hb1, hOk⟩ := bind_eq_ok_inv hOk
        cases hb1Val : b1 with
        | true => rw [hb1Val] at hOk; exact False.elim (ok_err_ne_ok hOk)
        | false =>
          rw [hb1Val] at hOk hb1
          obtain ⟨poolId, hPoolId, hOk⟩ := bind_eq_ok_inv hOk
          obtain ⟨b2, hb2, hOk⟩ := bind_eq_ok_inv hOk
          cases hb2Val : b2 with
          | true => rw [hb2Val] at hOk; exact False.elim (ok_err_ne_ok hOk)
          | false =>
            rw [hb2Val] at hOk hb2
            obtain ⟨a1, _, hOk⟩ := bind_eq_ok_inv hOk
            obtain ⟨r2, _, hOk⟩ := bind_eq_ok_inv hOk
            obtain ⟨r3, _, hOk⟩ := bind_eq_ok_inv hOk
            obtain ⟨cf1, hBr1, hOk⟩ := bind_eq_ok_inv hOk
            rcases try_branch_continue_of_result hBr1 with ⟨val1, _, hCf1⟩ | ⟨_, _, hCf1⟩
            swap; · rw [hCf1] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
            rw [hCf1] at hOk; dsimp only at hOk
            rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
            · exact False.elim (ok_err_ne_ok hOk)
            · obtain ⟨ckSeq0, _, hOk⟩ := bind_eq_ok_inv hOk
              rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
              · exact False.elim (ok_err_ne_ok hOk)
              · obtain ⟨poolKey, hPoolKey, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨r4, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf2, hBr2, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr2 with ⟨_, _, hCf2⟩ | ⟨_, _, hCf2⟩
                swap; · rw [hCf2] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf2] at hOk; dsimp only at hOk
                obtain ⟨r5, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf3, hBr3, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr3 with ⟨_, _, hCf3⟩ | ⟨_, _, hCf3⟩
                swap; · rw [hCf3] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf3] at hOk; dsimp only at hOk
                obtain ⟨r6, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf4, hBr4, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr4 with ⟨_, _, hCf4⟩ | ⟨_, _, hCf4⟩
                swap; · rw [hCf4] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf4] at hOk; dsimp only at hOk
                obtain ⟨r7, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf5, hBr5, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr5 with ⟨_, _, hCf5⟩ | ⟨_, _, hCf5⟩
                swap; · rw [hCf5] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf5] at hOk; dsimp only at hOk
                obtain ⟨r8, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf6, hBr6, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr6 with ⟨_, _, hCf6⟩ | ⟨_, _, hCf6⟩
                swap; · rw [hCf6] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf6] at hOk; dsimp only at hOk
                obtain ⟨r9, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf7, hBr7, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr7 with ⟨_, _, hCf7⟩ | ⟨_, _, hCf7⟩
                swap; · rw [hCf7] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf7] at hOk; dsimp only at hOk
                obtain ⟨r10, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf8, hBr8, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr8 with ⟨clk, _, hCf8⟩ | ⟨_, _, hCf8⟩
                swap; · rw [hCf8] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf8] at hOk; dsimp only at hOk
                obtain ⟨r11, hAuth, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf9, hBr9, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr9 with ⟨masterHash, hr11Ok, hCf9⟩ | ⟨_, _, hCf9⟩
                swap; · rw [hCf9] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf9] at hOk; dsimp only at hOk
                have hAuthOk : AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24
                    program_id poolKey req ai1 ai4 ai5 clk.slot =
                    Result.ok (core.result.Result.Ok masterHash) :=
                  hAuth.trans (congrArg Result.ok hr11Ok)
                obtain ⟨r12, hCk, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf10, hBr10, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr10 with ⟨uCk, hr12Ok, hCf10⟩ | ⟨_, _, hCf10⟩
                swap; · rw [hCf10] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf10] at hOk; dsimp only at hOk
                cases uCk
                have hCkOk : AspisV2.r1_pool_adapter_w24.check_checkpoint_w24
                    poolKey req ai1.key masterHash ai2 = Result.ok (core.result.Result.Ok ()) :=
                  hCk.trans (congrArg Result.ok hr12Ok)
                obtain ⟨⟨r13, back0⟩, hBorrow0, hOk⟩ := bind_eq_ok_inv hOk
                cases r13 with
                | Err _ => exact False.elim (ok_err_ne_ok hOk)
                | Ok v0 =>
                  obtain ⟨⟨r14, back3⟩, hBorrow3, hOk⟩ := bind_eq_ok_inv hOk
                  cases r14 with
                  | Err _ => exact False.elim (ok_err_ne_ok hOk)
                  | Ok v3 =>
                    obtain ⟨sLane, hDeref3, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨sBuf, hDeref0, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨r15, hBuild, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨cf11, hBr11, hOk⟩ := bind_eq_ok_inv hOk
                    rcases try_branch_continue_of_result hBr11 with ⟨⟨stmt, live_seq⟩, hr15Ok, hCf11⟩ | ⟨_, _, hCf11⟩
                    swap; · rw [hCf11] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                    rw [hCf11] at hOk; dsimp only at hOk
                    have hBuildOk : AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24
                        poolKey req ai1.key masterHash ai3 sLane sBuf =
                        Result.ok (core.result.Result.Ok (stmt, live_seq)) :=
                      hBuild.trans (congrArg Result.ok hr15Ok)
                    obtain ⟨i4, hi4, hOk⟩ := bind_eq_ok_inv hOk
                    have hi4Eq : i4 = Usize.wrapping_add 113#usize
                        AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES :=
                      (Result.ok_injective hi4).symm
                    subst hi4Eq
                    obtain ⟨paySlice, hPaySlice, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨r16, hTryPay, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨r17, hMap17, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨cf12, hBr12, hOk⟩ := bind_eq_ok_inv hOk
                    rcases try_branch_continue_of_result hBr12 with ⟨payArr, hr17Ok, hCf12⟩ | ⟨_, _, hCf12⟩
                    swap; · rw [hCf12] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                    rw [hCf12] at hOk; dsimp only at hOk
                    rw [hr17Ok] at hMap17
                    have hPayArrOk : core.array.TryFromSharedArraySlice.try_from 316#usize paySlice =
                        Result.ok (core.result.Result.Ok payArr) := by
                      rw [hTryPay, map_err_ok_inv _ hMap17]
                    obtain ⟨live_tree_bytes, hLiveTree, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨treeBytes, hTreeBytes, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨afterstate_bytes, hAfterBytes, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨s3, hs3, hOk⟩ := bind_eq_ok_inv hOk
                    have hs3Eq : s3 = Array.to_slice payArr := (Result.ok_injective hs3).symm
                    subst hs3Eq
                    obtain ⟨proofBytes, hProofBytes, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨i7, hi7, hOk⟩ := bind_eq_ok_inv hOk
                    have hi7Eq : i7 = Usize.wrapping_add treeBytes proofBytes :=
                      (Result.ok_injective hi7).symm
                    subst hi7Eq
                    obtain ⟨proofSlice, hProofSlice, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨r18, hVer, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨r19, hMap19, hOk⟩ := bind_eq_ok_inv hOk
                    obtain ⟨cf13, hBr13, hOk⟩ := bind_eq_ok_inv hOk
                    rcases try_branch_continue_of_result hBr13 with ⟨_, hr19Ok, hCf13⟩ | ⟨_, _, hCf13⟩
                    swap; · rw [hCf13] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                    rw [hCf13] at hOk; dsimp only at hOk
                    rw [hr19Ok] at hMap19
                    have hVerOk : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
                        AspisV2.SolanaDigest.Insts.Aspis_coreDigestDigest32
                        stmt (some {
                          pay_bytes := Array.to_slice payArr,
                          live_tree_bytes := live_tree_bytes,
                          afterstate_bytes := afterstate_bytes
                        }) proofSlice () = Result.ok (core.result.Result.Ok ()) := by
                      rw [hVer, map_err_ok_inv _ hMap19]
                    exact ⟨ai0, ai1, ai2, ai3, ai4, ai5, ai6, req, poolId, poolKey, clk, masterHash,
                      v0, v3, back0, back3, sLane, sBuf, stmt, live_seq, paySlice, payArr,
                      treeBytes, proofBytes, live_tree_bytes, afterstate_bytes, proofSlice,
                      hAi0, hAi1, hAi2, hAi3, hAi4, hAi5, hAi6, hDecOk, hb, hb1, hPoolId, hb2,
                      hPoolKey, hAuthOk, hCkOk, hBorrow0, hBorrow3, hDeref3, hDeref0, hBuildOk,
                      hPaySlice, hPayArrOk, hLiveTree, hTreeBytes, hAfterBytes, hProofBytes,
                      hProofSlice, hVerOk, hOk⟩

/-- **Frozen PIN-3 Top-Level Verifier Entrypoint Unfolding (`process_r1_cost_probe_instruction`)**:
on any `ASQ2`-prefixed payload admitted by `pool_route.admitted`, accepting execution routes
exclusively through `r1_pool_adapter_w24.process_w24`, returns `retVec` via `set_return_data_v1`,
and satisfies all D1 binding and verification obligations of `pin3_process_w24_sound`. -/
theorem pin3_process_r1_cost_probe_w24_sound
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo)
    (data : Slice U8)
    (hAdmitted : AspisV2.pool_route.admitted data = Result.ok true)
    (hLenGe4 : Slice.len data ≥ 4#usize)
    (hPrefix : ∃ s,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := 4#usize } = Result.ok s ∧
      Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s
        (Array.make 4#usize [ 65#u8, 83#u8, 81#u8, 50#u8 ]) = Result.ok true)
    (hOk : AspisV2.process_r1_cost_probe_instruction program_id accounts data =
      Result.ok (core.result.Result.Ok ())) :
    ∃ retVec : alloc.vec.Vec U8,
      AspisV2.r1_pool_adapter_w24.process_w24 program_id accounts data =
        Result.ok (core.result.Result.Ok retVec) ∧
      AspisV2.set_return_data_v1 (alloc.vec.Vec.deref retVec) = Result.ok () := by
  unfold AspisV2.process_r1_cost_probe_instruction at hOk
  rw [hAdmitted, bind_ok] at hOk
  simp only [↓reduceIte, hLenGe4] at hOk
  obtain ⟨s, hs, hEq⟩ := hPrefix
  rw [hs, bind_ok, hEq, bind_ok] at hOk
  simp only [↓reduceIte] at hOk
  obtain ⟨r, hr, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr with ⟨retVec, hrOk, hCf⟩ | ⟨_, _, hCf⟩
  swap; · rw [hCf] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
  rw [hCf] at hOk; dsimp only at hOk
  obtain ⟨u, hSet, _⟩ := bind_eq_ok_inv hOk
  cases u
  exact ⟨retVec, hr.trans (congrArg Result.ok hrOk), hSet⟩

/-! ## 4. Frozen PIN-3 D1 Pool `StaleDepositLeafIndex` Guard (`d9243c1d`) -/

/-- **Unfolded Frozen PIN-3 `pair_forest_w24.load_deposit_inputs_24` (`d9243c1d`)**:
every accepting deposit-input load passes the new D1 `StaleDepositLeafIndex` guard, proving
`ix.expected_leaf_index = dep.lane.tree.next_leaf_index`. -/
theorem pin3_load_deposit_inputs_24_leaf_index_exact
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisV2Pool.solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (dep : AspisV2Pool.pair_forest_w24.DepositInputs24)
    (hOk : AspisV2Pool.pair_forest_w24.load_deposit_inputs_24 program_id accounts instruction_data =
      Result.ok (core.result.Result.Ok dep)) :
    ∃ ix : AspisV2Pool.pair_forest_w24.PairForestDepositW24Request,
      AspisV2Pool.pair_forest_w24.decode_pair_forest_deposit_w24_instruction instruction_data =
        Result.ok (core.result.Result.Ok ix) ∧
      ix.expected_leaf_index = dep.lane.tree.next_leaf_index := by
  unfold AspisV2Pool.pair_forest_w24.load_deposit_inputs_24 at hOk
  obtain ⟨r, hDec, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_continue_of_result hBr with ⟨ix, hrOk, hCf⟩ | ⟨_, _, hCf⟩
  swap; · rw [hCf] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
  rw [hCf] at hOk; dsimp only at hOk
  have hDecOk : AspisV2Pool.pair_forest_w24.decode_pair_forest_deposit_w24_instruction instruction_data =
      Result.ok (core.result.Result.Ok ix) := hDec.trans (congrArg Result.ok hrOk)
  rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
  · exact False.elim (ok_err_ne_ok hOk)
  · obtain ⟨ai, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai1, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨r1, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨cf1, hBr1, hOk⟩ := bind_eq_ok_inv hOk
    rcases try_branch_continue_of_result hBr1 with ⟨_, _, hCf1⟩ | ⟨_, _, hCf1⟩
    swap; · rw [hCf1] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
    rw [hCf1] at hOk; dsimp only at hOk
    rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
    · exact False.elim (ok_err_ne_ok hOk)
    · obtain ⟨⟨r2, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
      cases r2 with
      | Err _ => exact False.elim (ok_err_ne_ok hOk)
      | Ok v =>
        obtain ⟨s, _, hOk⟩ := bind_eq_ok_inv hOk
        obtain ⟨r3, _, hOk⟩ := bind_eq_ok_inv hOk
        obtain ⟨r4, _, hOk⟩ := bind_eq_ok_inv hOk
        obtain ⟨cf2, hBr2, hOk⟩ := bind_eq_ok_inv hOk
        rcases try_branch_continue_of_result hBr2 with ⟨val1, _, hCf2⟩ | ⟨_, _, hCf2⟩
        swap; · rw [hCf2] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
        rw [hCf2] at hOk; dsimp only at hOk
        obtain ⟨s1, _, hOk⟩ := bind_eq_ok_inv hOk
        obtain ⟨s2, _, hOk⟩ := bind_eq_ok_inv hOk
        obtain ⟨s3, _, hOk⟩ := bind_eq_ok_inv hOk
        obtain ⟨b, _, hOk⟩ := bind_eq_ok_inv hOk
        cases b with
        | false =>
          obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
          exact False.elim (ok_err_ne_ok hOk)
        | true =>
          obtain ⟨a, _, hOk⟩ := bind_eq_ok_inv hOk
          obtain ⟨b1, _, hOk⟩ := bind_eq_ok_inv hOk
          cases b1 with
          | true =>
            obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
            exact False.elim (ok_err_ne_ok hOk)
          | false =>
            obtain ⟨r5, _, hOk⟩ := bind_eq_ok_inv hOk
            obtain ⟨cf3, hBr3, hOk⟩ := bind_eq_ok_inv hOk
            rcases try_branch_continue_of_result hBr3 with ⟨_, _, hCf3⟩ | ⟨_, _, hCf3⟩
            swap; · rw [hCf3] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
            rw [hCf3] at hOk; dsimp only at hOk
            rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
            · exact False.elim (ok_err_ne_ok hOk)
            · obtain ⟨⟨r6, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
              cases r6 with
              | Err _ => exact False.elim (ok_err_ne_ok hOk)
              | Ok v1 =>
                obtain ⟨s4, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨r7, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨r8, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨cf4, hBr4, hOk⟩ := bind_eq_ok_inv hOk
                rcases try_branch_continue_of_result hBr4 with ⟨val2, _, hCf4⟩ | ⟨_, _, hCf4⟩
                swap; · rw [hCf4] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                rw [hCf4] at hOk; dsimp only at hOk
                obtain ⟨i1, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨i2, _, hOk⟩ := bind_eq_ok_inv hOk
                obtain ⟨i3, _, hOk⟩ := bind_eq_ok_inv hOk
                rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
                · obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
                  exact False.elim (ok_err_ne_ok hOk)
                · obtain ⟨s5, _, hOk⟩ := bind_eq_ok_inv hOk
                  obtain ⟨s6, _, hOk⟩ := bind_eq_ok_inv hOk
                  obtain ⟨s7, _, hOk⟩ := bind_eq_ok_inv hOk
                  obtain ⟨s8, _, hOk⟩ := bind_eq_ok_inv hOk
                  obtain ⟨b2, _, hOk⟩ := bind_eq_ok_inv hOk
                  cases b2 with
                  | false =>
                    obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
                    exact False.elim (ok_err_ne_ok hOk)
                  | true =>
                    obtain ⟨b3, _, hOk⟩ := bind_eq_ok_inv hOk
                    cases b3 with
                    | true =>
                      obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
                      exact False.elim (ok_err_ne_ok hOk)
                    | false =>
                      rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
                      · obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
                        exact False.elim (ok_err_ne_ok hOk)
                      · rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
                        · obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
                          exact False.elim (ok_err_ne_ok hOk)
                        · obtain ⟨i4, _, hOk⟩ := bind_eq_ok_inv hOk
                          rcases passGuard hOk with ⟨_, hOk⟩ | ⟨_, hOk⟩
                          · obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
                            exact False.elim (ok_err_ne_ok hOk)
                          · rcases passGuard hOk with ⟨_, hOk⟩ | ⟨hLeafEq, hOk⟩
                            · obtain ⟨pe, _, hOk⟩ := bind_eq_ok_inv hOk
                              exact False.elim (ok_err_ne_ok hOk)
                            · obtain ⟨r9, _, hOk⟩ := bind_eq_ok_inv hOk
                              obtain ⟨cf5, hBr5, hOk⟩ := bind_eq_ok_inv hOk
                              rcases try_branch_continue_of_result hBr5 with ⟨val3, _, hCf5⟩ | ⟨_, _, hCf5⟩
                              swap; · rw [hCf5] at hOk; exact False.elim (from_residual_ne_ok _ _ _ hOk)
                              rw [hCf5] at hOk; dsimp only at hOk
                              have hDepEq := core.result.Result.Ok.inj (Result.ok_injective hOk)
                              rw [← hDepEq]
                              simp only [bne_iff_ne, ne_eq, not_not] at hLeafEq
                              exact ⟨ix, hDecOk, hLeafEq⟩

/-- Exact error code for `PoolV1ProgramError.StaleDepositLeafIndex`:
`0x4153_203A` (`1095966778`) on frozen `AspisV2Pool/Funs.lean` (`d9243c1d`). -/
theorem pin3_stale_deposit_leaf_index_error_code :
    core.convert.IntoFrom.into
      AspisV2Pool.solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
      AspisV2Pool.error.PoolV1ProgramError.StaleDepositLeafIndex =
      Result.ok (AspisV2Pool.solana_program_error.ProgramError.Custom 1095966778#u32) := by
  unfold core.convert.IntoFrom.into
    AspisV2Pool.solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
    AspisV2Pool.solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError.from
    AspisV2Pool.error.pool_v1_program_error_code
  simp only [read_discriminant, UScalar.cast, bind_ok]
  rfl

/-- Rejection branch of frozen `AspisV2Pool.pair_forest_w24.load_deposit_inputs_24` (`d9243c1d`):
whenever a deposit reaches the leaf-index check with `ix.expected_leaf_index ≠ lane.tree.next_leaf_index`,
`load_deposit_inputs_24` returns `ProgramError.Custom 0x4153_203A` (`StaleDepositLeafIndex`). -/
theorem pin3_load_deposit_inputs_24_stale_leaf_index_err
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisV2Pool.solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (ix : AspisV2Pool.pair_forest_w24.PairForestDepositW24Request)
    (ai ai1 : AspisV2Pool.solana_account_info.AccountInfo)
    (v v1 : core.cell.Ref (Slice U8))
    (back back1 : core.result.Result (core.cell.Ref (Slice U8))
      AspisV2Pool.solana_program_error.ProgramError → Unit)
    (s s4 s5 : Slice U8)
    (master : AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (masterBytes : Array U8 32#usize)
    (lane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (cap : U64)
    (hDec : AspisV2Pool.pair_forest_w24.decode_pair_forest_deposit_w24_instruction instruction_data =
      Result.ok (core.result.Result.Ok ix))
    (hLen : ¬ (Slice.len accounts < 3#usize))
    (hAi0 : Slice.index_usize accounts 0#usize = Result.ok ai)
    (hAi1 : Slice.index_usize accounts 1#usize = Result.ok ai1)
    (hReqM : AspisV2Pool.history.require_program_account ai program_id false =
      Result.ok (core.result.Result.Ok ()))
    (hNotSigM : ai.is_signer = false)
    (hBorrowM : AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data ai =
      Result.ok (core.result.Result.Ok v, back))
    (hDerefM : AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref v = Result.ok s)
    (hDecM : AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      Result.ok (core.result.Result.Ok master))
    (hMatchM : AspisV2Pool.registry.stored_bump_address_matches
      (Array.to_slice (Array.make 3#usize [
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
        Array.to_slice master.identity.asset_mint,
        Array.to_slice (Array.make 1#usize [ master.bump ]) ]))
      program_id ai.key = Result.ok true)
    (hToBytes : AspisV2Pool.solana_pubkey.Pubkey.to_bytes ai.key = Result.ok masterBytes)
    (hMasterEq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 master.identity.pool masterBytes =
      Result.ok false)
    (hReqL : AspisV2Pool.history.require_program_account ai1 program_id true =
      Result.ok (core.result.Result.Ok ()))
    (hNotSigL : ai1.is_signer = false)
    (hBorrowL : AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data ai1 =
      Result.ok (core.result.Result.Ok v1, back1))
    (hDerefL : AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref v1 = Result.ok s4)
    (hDecL : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode s4 =
      Result.ok (core.result.Result.Ok lane))
    (hLaneInit : (master.initialized_lane_mask &&&
      U8.wrapping_shl 1#u8 (core.convert.num.FromU32U8.from ix.lane_id)) ≠ 0#u8)
    (hS5 : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref ai.key = Result.ok s5)
    (hMatchL : AspisV2Pool.registry.stored_bump_address_matches
      (Array.to_slice (Array.make 4#usize [
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
        s5,
        Array.to_slice (Array.make 1#usize [ ix.lane_id ]),
        Array.to_slice (Array.make 1#usize [ lane.bump ]) ]))
      program_id ai1.key = Result.ok true)
    (hLaneMaster : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 lane.master masterBytes =
      Result.ok false)
    (hLaneId : lane.lane_id = ix.lane_id)
    (hCap : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = Result.ok cap)
    (hNotFull : ¬ (lane.tree.next_leaf_index ≥ cap))
    (hStale : ix.expected_leaf_index ≠ lane.tree.next_leaf_index) :
    AspisV2Pool.pair_forest_w24.load_deposit_inputs_24 program_id accounts instruction_data =
      Result.ok (core.result.Result.Err
        (AspisV2Pool.solana_program_error.ProgramError.Custom 1095966778#u32)) := by
  set errCode : AspisV2Pool.solana_program_error.ProgramError :=
    AspisV2Pool.solana_program_error.ProgramError.Custom 1095966778#u32
  have hCode : core.convert.IntoFrom.into
      AspisV2Pool.solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
      AspisV2Pool.error.PoolV1ProgramError.StaleDepositLeafIndex = Result.ok errCode :=
    pin3_stale_deposit_leaf_index_error_code
  unfold AspisV2Pool.pair_forest_w24.load_deposit_inputs_24
  have hBneLane : (lane.lane_id != ix.lane_id) = false := by simp [hLaneId]
  have hBneStale : (ix.expected_leaf_index != lane.tree.next_leaf_index) = true := by simp [hStale]
  unfold core.result.Result.Insts.CoreOpsTry.branch core.result.Result.map_err
  rw [hDec, bind_ok]
  try dsimp only
  rw [bind_ok]
  try dsimp only
  rw [ite_eq_right hLen, hAi0, bind_ok, hAi1, bind_ok, hReqM, bind_ok]
  try dsimp only
  rw [bind_ok]
  try dsimp only
  rw [hNotSigM, ite_eq_right (by decide), hBorrowM, bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  rw [hDerefM, bind_ok, hDecM, bind_ok]
  try dsimp only
  rw [bind_ok]
  try dsimp only
  rw [bind_ok]
  try dsimp only
  rw [show lift (Array.to_slice master.identity.asset_mint) = ok (Array.to_slice master.identity.asset_mint) from rfl,
    bind_ok,
    show lift (Array.to_slice (Array.make 1#usize [ master.bump ])) = ok (Array.to_slice (Array.make 1#usize [ master.bump ])) from rfl,
    bind_ok,
    show lift (Array.to_slice (Array.make 3#usize [
      AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
      Array.to_slice master.identity.asset_mint,
      Array.to_slice (Array.make 1#usize [ master.bump ]) ])) =
      ok (Array.to_slice (Array.make 3#usize [
      AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
      Array.to_slice master.identity.asset_mint,
      Array.to_slice (Array.make 1#usize [ master.bump ]) ])) from rfl,
    bind_ok, hMatchM, bind_ok, ite_eq_left rfl, hToBytes, bind_ok, hMasterEq, bind_ok,
    ite_eq_right (by decide), hReqL, bind_ok]
  try dsimp only
  rw [bind_ok]
  try dsimp only
  rw [hNotSigL, ite_eq_right (by decide), hBorrowL, bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  rw [hDerefL, bind_ok, hDecL, bind_ok]
  try dsimp only
  rw [bind_ok]
  try dsimp only
  rw [bind_ok]
  try dsimp only
  rw [show lift (core.convert.num.FromU32U8.from ix.lane_id) = ok (core.convert.num.FromU32U8.from ix.lane_id) from rfl,
    bind_ok,
    show lift (U8.wrapping_shl 1#u8 (core.convert.num.FromU32U8.from ix.lane_id)) =
      ok (U8.wrapping_shl 1#u8 (core.convert.num.FromU32U8.from ix.lane_id)) from rfl,
    bind_ok,
    show lift (master.initialized_lane_mask &&& U8.wrapping_shl 1#u8 (core.convert.num.FromU32U8.from ix.lane_id)) =
      ok (master.initialized_lane_mask &&& U8.wrapping_shl 1#u8 (core.convert.num.FromU32U8.from ix.lane_id)) from rfl,
    bind_ok, ite_eq_right hLaneInit, hS5, bind_ok,
    show lift (Array.to_slice (Array.make 1#usize [ ix.lane_id ])) = ok (Array.to_slice (Array.make 1#usize [ ix.lane_id ])) from rfl,
    bind_ok,
    show lift (Array.to_slice (Array.make 1#usize [ lane.bump ])) = ok (Array.to_slice (Array.make 1#usize [ lane.bump ])) from rfl,
    bind_ok,
    show lift (Array.to_slice (Array.make 4#usize [
      AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
      s5,
      Array.to_slice (Array.make 1#usize [ ix.lane_id ]),
      Array.to_slice (Array.make 1#usize [ lane.bump ]) ])) =
      ok (Array.to_slice (Array.make 4#usize [
      AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
      s5,
      Array.to_slice (Array.make 1#usize [ ix.lane_id ]),
      Array.to_slice (Array.make 1#usize [ lane.bump ]) ])) from rfl,
    bind_ok, hMatchL, bind_ok, ite_eq_left rfl, hLaneMaster, bind_ok, ite_eq_right (by decide),
    ite_eq_right (by rw [hBneLane]; decide), hCap, bind_ok, ite_eq_right hNotFull,
    ite_eq_left (by rw [hBneStale]), hCode, bind_ok]

#print axioms pin3_d1_constants
#print axioms pin3_cross_crate_binding_24_eq
#print axioms pin3_process_w24_sound
#print axioms pin3_process_r1_cost_probe_w24_sound
#print axioms pin3_load_deposit_inputs_24_leaf_index_exact
#print axioms pin3_stale_deposit_leaf_index_error_code
#print axioms pin3_load_deposit_inputs_24_stale_leaf_index_err

end V2.Funds5P.Pin3VerifierCpi
