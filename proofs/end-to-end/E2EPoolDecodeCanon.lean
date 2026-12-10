import E2EPoolPoseidonBridge

/-!
# E2EPoolDecodeCanon — Canonicality Lemmas for Pool Decoders & Adopted `poolChunksM31_12` Bridge

1. `poolChunksM31_12_implies_fieldProjection2`: derives `∃ view, FieldProjection2 view` directly
   from the **ADOPTED** Rust core library row `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12`
   (adopted by the owner on 18 November 2026, `history/research/future-version/OWNER-DECISIONS-20261118.md` §11:
   "agree with rec"; `contracts/CoreSliceIteratorModel_poolChunks8_2.lean:40`, `full_implies_eight2`).
2. `load_deposit_inputs_asset_id_canon`: proves `Canon inputs.master.identity.asset_id` unconditionally
   from `pair_forest.load_deposit_inputs_v1 pool infos data = .ok (.Ok inputs)`.
3. `load_terminal_inputs_commitments_canon`: proves `CanonicalWords11 pt.recipient_commitment ∧
   CanonicalWords11 pt.change_commitment` (for `.PrivateTransfer pt`) and
   `CanonicalWords11 wd.change_commitment` (for `.Withdrawal wd`) unconditionally from
   `pair_forest.load_terminal_inputs_v1 pool infos data = .ok (.Ok inputs)`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PoolDecodeCanon

open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2
open AspisE2E.PoolPoseidonBridge

/-! ## 1. Adopted `poolChunksM31_12` → `FieldProjection2` -/

/-- The adopted Rust core library row `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12`
(adopted by the owner on 18 November 2026, `OWNER-DECISIONS-20261118.md` §11) directly yields
`∃ view, AspisContracts.CoreSliceIteratorModel.FieldProjection2 view` via `full_implies_eight2`. -/
theorem poolChunksM31_12_implies_fieldProjection2
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    ∃ view : AspisContracts.CoreSliceIteratorModel.FieldView2,
      AspisContracts.CoreSliceIteratorModel.FieldProjection2 view := by
  obtain ⟨view, hProj, _⟩ := AspisContracts.CoreSliceIteratorModel.full_implies_eight2 hChunks
  exact ⟨view, hProj⟩

/-! ## 2. Local Monadic Inversion Helpers -/

private theorem bind_ok_inv {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

private theorem from_residual_ok_false' {α ε1 ε2 : Type}
    {inst : core.convert.From ε2 ε1} {res : core.result.Result Never ε1} {a : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst res = .ok (.Ok a)) :
    False := by
  cases res with
  | Ok x => cases x
  | Err _ =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    dsimp only at h
    obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective hOk

private theorem try_branch_cont_inv' {α ε : Type} {r : core.result.Result α ε} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact congrArg core.result.Result.Ok (core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h))
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases Result.ok_injective h

private theorem map_err_ok_inv' {α ε1 ε2 F : Type} {inst : core.ops.function.FnOnce F ε1 ε2}
    {r : core.result.Result α ε1} {op : F} {v : α}
    (h : core.result.Result.map_err inst r op = .ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.map_err at h
    exact congrArg core.result.Result.Ok (core.result.Result.Ok.inj (Result.ok_injective h))
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective hOk

/-! ## 3. Deposit Master `asset_id` Canonicality -/

theorem decode_pool_identity_asset_id_canon
    {bytes : Slice U8} {id : aspis_statement.pool_v1.format.PoolIdentityV1}
    (h : aspis_statement.pool_v1.format.decode_pool_identity_v1 bytes = .ok (.Ok id)) :
    Canon id.asset_id := by
  unfold aspis_statement.pool_v1.format.decode_pool_identity_v1 at h
  dsimp only at h
  split at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  split at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  split at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  split at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  split at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨raw_asset_id, _, h⟩ := bind_ok_inv _ _ _ h
  change (if raw_asset_id ≥ aspis_core.field.P then _ else _) = _ at h
  split at h
  · cases Result.ok_injective h
  · rename_i hGe
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    have hIdEq := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hIdEq
    unfold Canon
    change raw_asset_id.val < 2147483647
    simp only [ge_iff_le, UScalar.le_equiv, aspis_core.field.P, UScalar.ofNatCore_val_eq] at hGe
    omega

private theorem ite_err_inv {α ε : Type} {P : Prop} [Decidable P] {e : ε}
    {b : Result (core.result.Result α ε)} {a : α}
    (h : (if P then Result.ok (core.result.Result.Err e) else b) = .ok (.Ok a)) :
    b = .ok (.Ok a) := by
  split at h
  · cases Result.ok_injective h
  · exact h

theorem decode_pool_master_asset_id_canon
    {bytes : Slice U8} {m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1}
    (h : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 bytes = .ok (.Ok m)) :
    Canon m.identity.asset_id := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at h
  have h := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  have h := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  have h := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  have h := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  have h := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  have h := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  have h := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  have h := ite_err_inv h
  obtain ⟨i5, _, h⟩ := bind_ok_inv _ _ _ h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s7, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf, hCf, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break _ => exact (from_residual_ok_false' h).elim
    | Continue val =>
      have hrOk : r = .Ok val := map_err_ok_inv' (hr1.trans (congrArg Result.ok (try_branch_cont_inv' hCf)))
      rw [hrOk] at hr
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
      cases cf1 with
      | Break _ => exact (from_residual_ok_false' h).elim
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf2 with
        | Break _ => exact (from_residual_ok_false' h).elim
        | Continue _ =>
          have hMEq := core.result.Result.Ok.inj (Result.ok_injective h)
          subst hMEq
          exact decode_pool_identity_asset_id_canon hr
  · obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s7, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf, hCf, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break _ => exact (from_residual_ok_false' h).elim
    | Continue val =>
      have hrOk : r = .Ok val := map_err_ok_inv' (hr1.trans (congrArg Result.ok (try_branch_cont_inv' hCf)))
      rw [hrOk] at hr
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
      cases cf1 with
      | Break _ => exact (from_residual_ok_false' h).elim
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf2 with
        | Break _ => exact (from_residual_ok_false' h).elim
        | Continue _ =>
          have hMEq := core.result.Result.Ok.inj (Result.ok_injective h)
          subst hMEq
          exact decode_pool_identity_asset_id_canon hr
  · cases Result.ok_injective h

theorem decode_terminal_master_box_asset_id_canon
    {pool : solana_pubkey.Pubkey} {ai : solana_account_info.AccountInfo}
    {m : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1}
    (h : pair_forest.decode_terminal_master_box_v1 pool ai = .ok (.Ok m)) :
    Canon m.identity.asset_id := by
  unfold pair_forest.decode_terminal_master_box_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hCf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break _ => exact (from_residual_ok_false' h).elim
  | Continue val =>
    have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hEq
    have hrOk : r = .Ok val := try_branch_cont_inv' hCf
    rw [hrOk] at hr
    unfold pair_forest.decode_master_account at hr
    obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr
    obtain ⟨cf0, _, hr⟩ := bind_ok_inv _ _ _ hr
    cases cf0 with
    | Break _ => exact (from_residual_ok_false' hr).elim
    | Continue _ =>
      split_ifs at hr; · cases Result.ok_injective hr
      obtain ⟨⟨r1, _⟩, _, hr⟩ := bind_ok_inv _ _ _ hr
      cases r1 with
      | Err _ => cases Result.ok_injective hr
      | Ok data =>
        obtain ⟨s, _, hr⟩ := bind_ok_inv _ _ _ hr
        obtain ⟨r2, hr2, hr⟩ := bind_ok_inv _ _ _ hr
        obtain ⟨r3, hr3, hr⟩ := bind_ok_inv _ _ _ hr
        obtain ⟨cf1, hCf1, hr⟩ := bind_ok_inv _ _ _ hr
        cases cf1 with
        | Break _ => exact (from_residual_ok_false' hr).elim
        | Continue val' =>
          have hr2Ok : r2 = .Ok val' := map_err_ok_inv' (hr3.trans (congrArg Result.ok (try_branch_cont_inv' hCf1)))
          rw [hr2Ok] at hr2
          obtain ⟨b, _, hr⟩ := bind_ok_inv _ _ _ hr
          split_ifs at hr
          · obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr
            obtain ⟨b1, _, hr⟩ := bind_ok_inv _ _ _ hr
            split_ifs at hr
            · obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr; cases Result.ok_injective hr
            · have hValEq := core.result.Result.Ok.inj (Result.ok_injective hr)
              subst hValEq
              exact decode_pool_master_asset_id_canon hr2
          · obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr; cases Result.ok_injective hr

/-- Any successful `load_deposit_inputs_v1` proves `Canon inputs.master.identity.asset_id`. -/
theorem load_deposit_inputs_asset_id_canon
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {inputs : pair_forest.DepositInputsV1}
    (hLoad : pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    Canon inputs.master.identity.asset_id := by
  unfold pair_forest.load_deposit_inputs_v1
    pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX
    pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX
    pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hLoad
  obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf0, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf0 with
  | Break _ => exact (from_residual_ok_false' hLoad).elim
  | Continue drv =>
    change (if Slice.len accounts ≤ 0#usize then _ else _) = _ at hLoad
    split_ifs at hLoad; · obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
    obtain ⟨a0, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    change (if Slice.len accounts ≤ 1#usize then _ else _) = _ at hLoad
    split_ifs at hLoad; · obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
    obtain ⟨a1, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    change (if Slice.len accounts ≤ 2#usize then _ else _) = _ at hLoad
    split_ifs at hLoad; · obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
    obtain ⟨r2, hr2, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, hCf1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break _ => exact (from_residual_ok_false' hLoad).elim
    | Continue mVal =>
      have hr2Ok : r2 = .Ok mVal := try_branch_cont_inv' hCf1
      rw [hr2Ok] at hr2
      have hMCan := decode_terminal_master_box_asset_id_canon hr2
      -- Continue to final `ok (Ok { ..., master := mVal, ... })`
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      obtain ⟨cf2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      cases cf2 with
      | Break _ => exact (from_residual_ok_false' hLoad).elim
      | Continue _ =>
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        split_ifs at hLoad; · obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨cf3, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        cases cf3 with
        | Break _ => exact (from_residual_ok_false' hLoad).elim
        | Continue _ =>
          obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          split_ifs at hLoad; · obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
          obtain ⟨r6, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          cases r6 with
          | Err _ => obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
          | Ok _ =>
            obtain ⟨r7, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            cases r7 with
            | Err _ => obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad; cases Result.ok_injective hLoad
            | Ok _ =>
              obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              obtain ⟨cf4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              cases cf4 with
              | Break _ => exact (from_residual_ok_false' hLoad).elim
              | Continue p =>
                rcases p with ⟨_, _⟩
                have hInEq := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                subst hInEq
                exact hMCan

/-! ## 4. Terminal Output Commitments Canonicality -/

theorem decode_private_transfer_commitments_canon
    {bytes : Slice U8} {pt : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1}
    (h : aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 bytes = .ok (.Ok pt)) :
    CanonicalWords11 pt.recipient_commitment ∧ CanonicalWords11 pt.change_commitment := by
  unfold aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break _ => exact (from_residual_ok_false' h).elim
  | Continue _ =>
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf1 with
    | Break _ => exact (from_residual_ok_false' h).elim
    | Continue _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      split at h; · cases Result.ok_injective h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf2, _, h⟩ := bind_ok_inv _ _ _ h
      cases cf2 with
      | Break _ => exact (from_residual_ok_false' h).elim
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r8, hr8, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r9, hr9, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf3, hCf3, h⟩ := bind_ok_inv _ _ _ h
        cases cf3 with
        | Break _ => exact (from_residual_ok_false' h).elim
        | Continue val2 =>
          have hr8Ok : r8 = .Ok val2 := map_err_ok_inv' (hr9.trans (congrArg Result.ok (try_branch_cont_inv' hCf3)))
          rw [hr8Ok] at hr8
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨r11, hr11, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨r12, hr12, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨cf4, hCf4, h⟩ := bind_ok_inv _ _ _ h
          cases cf4 with
          | Break _ => exact (from_residual_ok_false' h).elim
          | Continue val3 =>
            have hr11Ok : r11 = .Ok val3 := map_err_ok_inv' (hr12.trans (congrArg Result.ok (try_branch_cont_inv' hCf4)))
            rw [hr11Ok] at hr11
            obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf5, _, h⟩ := bind_ok_inv _ _ _ h
            cases cf5 with
            | Break _ => exact (from_residual_ok_false' h).elim
            | Continue _ =>
              have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
              subst hEq
              exact ⟨decode_digest_canonical_canon hr8, decode_digest_canonical_canon hr11⟩

theorem decode_withdrawal_change_canon
    {bytes : Slice U8} {wd : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1}
    (h : aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 bytes = .ok (.Ok wd)) :
    CanonicalWords11 wd.change_commitment := by
  unfold aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break _ => exact (from_residual_ok_false' h).elim
  | Continue _ =>
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf1 with
    | Break _ => exact (from_residual_ok_false' h).elim
    | Continue _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf2, _, h⟩ := bind_ok_inv _ _ _ h
      cases cf2 with
      | Break _ => exact (from_residual_ok_false' h).elim
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r10, hr10, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r11, hr11, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf3, hCf3, h⟩ := bind_ok_inv _ _ _ h
        cases cf3 with
        | Break _ => exact (from_residual_ok_false' h).elim
        | Continue val2 =>
          have hr10Ok : r10 = .Ok val2 := map_err_ok_inv' (hr11.trans (congrArg Result.ok (try_branch_cont_inv' hCf3)))
          rw [hr10Ok] at hr10
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨cf4, _, h⟩ := bind_ok_inv _ _ _ h
          cases cf4 with
          | Break _ => exact (from_residual_ok_false' h).elim
          | Continue _ =>
            have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
            subst hEq
            exact decode_digest_canonical_canon hr10

theorem decode_terminal_request_commitments_canon
    {bytes : Slice U8} {req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1}
    (h : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 bytes = .ok (.Ok req)) :
    (∀ pt, req.public = .PrivateTransfer pt → CanonicalWords11 pt.recipient_commitment ∧ CanonicalWords11 pt.change_commitment) ∧
    (∀ wd, req.public = .Withdrawal wd → CanonicalWords11 wd.change_commitment) := by
  unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  split_ifs at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  split_ifs at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  split_ifs at h; · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break _ => exact (from_residual_ok_false' h).elim
  | Continue kind =>
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    split_ifs at h; · cases Result.ok_injective h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    split_ifs at h; · cases Result.ok_injective h
    cases kind with
    | PrivateTransfer =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf1, hCf1, h⟩ := bind_ok_inv _ _ _ h
      cases cf1 with
      | Break _ => exact (from_residual_ok_false' h).elim
      | Continue val1 =>
        have hr1Ok : r1 = .Ok val1 := map_err_ok_inv' (hr2.trans (congrArg Result.ok (try_branch_cont_inv' hCf1)))
        rw [hr1Ok] at hr1
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf2 with
        | Break _ => exact (from_residual_ok_false' h).elim
        | Continue _ =>
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨cf3, _, h⟩ := bind_ok_inv _ _ _ h
          cases cf3 with
          | Break _ => exact (from_residual_ok_false' h).elim
          | Continue _ =>
            obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf4, _, h⟩ := bind_ok_inv _ _ _ h
            cases cf4 with
            | Break _ => exact (from_residual_ok_false' h).elim
            | Continue _ =>
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              split_ifs at h; · cases Result.ok_injective h
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              split_ifs at h; · cases Result.ok_injective h
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              split_ifs at h; · cases Result.ok_injective h
              have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
              subst hEq
              refine ⟨fun pt hPt => ?_, fun wd hWd => by cases hWd⟩
              cases hPt
              exact decode_private_transfer_commitments_canon hr1
    | Withdrawal =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r2, hr2, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf1, hCf1, h⟩ := bind_ok_inv _ _ _ h
      cases cf1 with
      | Break _ => exact (from_residual_ok_false' h).elim
      | Continue val1 =>
        have hr1Ok : r1 = .Ok val1 := map_err_ok_inv' (hr2.trans (congrArg Result.ok (try_branch_cont_inv' hCf1)))
        rw [hr1Ok] at hr1
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf2 with
        | Break _ => exact (from_residual_ok_false' h).elim
        | Continue _ =>
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨cf3, _, h⟩ := bind_ok_inv _ _ _ h
          cases cf3 with
          | Break _ => exact (from_residual_ok_false' h).elim
          | Continue _ =>
            obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf4, _, h⟩ := bind_ok_inv _ _ _ h
            cases cf4 with
            | Break _ => exact (from_residual_ok_false' h).elim
            | Continue _ =>
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              split_ifs at h; · cases Result.ok_injective h
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              split_ifs at h; · cases Result.ok_injective h
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              split_ifs at h; · cases Result.ok_injective h
              have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
              subst hEq
              refine ⟨fun pt hPt => (by cases hPt), fun wd hWd => ?_⟩
              cases hWd
              exact decode_withdrawal_change_canon hr1

/-- Any successful `load_terminal_inputs_v1` proves canonicality of the output note commitment(s)
(`recipient_commitment` and `change_commitment` for `PrivateTransfer`; `change_commitment` for `Withdrawal`). -/
theorem load_terminal_inputs_commitments_canon
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {inputs : pair_forest.TerminalInputsV1}
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    (∀ pt, inputs.request.public = .PrivateTransfer pt →
        CanonicalWords11 pt.recipient_commitment ∧ CanonicalWords11 pt.change_commitment) ∧
    (∀ wd, inputs.request.public = .Withdrawal wd →
        CanonicalWords11 wd.change_commitment) := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf with
  | Break _ => exact (from_residual_ok_false' hLoad).elim
  | Continue p =>
    rcases p with ⟨reqBytes, hints⟩
    obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, hCf1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break _ => exact (from_residual_ok_false' hLoad).elim
    | Continue val =>
      have hr1Ok : r1 = .Ok val := try_branch_cont_inv' hCf1
      rw [hr1Ok] at hr1
      unfold pair_forest.decode_terminal_request_box_v1 at hr1
      obtain ⟨rReq, hrReq, hr1⟩ := bind_ok_inv _ _ _ hr1
      obtain ⟨rReq1, hrReq1, hr1⟩ := bind_ok_inv _ _ _ hr1
      obtain ⟨cfReq, hCfReq, hr1⟩ := bind_ok_inv _ _ _ hr1
      cases cfReq with
      | Break _ => exact (from_residual_ok_false' hr1).elim
      | Continue valReq =>
        have hValEq := core.result.Result.Ok.inj (Result.ok_injective hr1)
        subst hValEq
        have hrReqOk : rReq = .Ok valReq := map_err_ok_inv' (hrReq1.trans (congrArg Result.ok (try_branch_cont_inv' hCfReq)))
        rw [hrReqOk] at hrReq
        have hCan := decode_terminal_request_commitments_canon hrReq
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        split at hLoad; · cases Result.ok_injective hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        change (if accounts.len ≤ 1#usize then _ else _) = _ at hLoad
        split at hLoad; · cases Result.ok_injective hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        change (if accounts.len ≤ 2#usize then _ else _) = _ at hLoad
        split at hLoad; · cases Result.ok_injective hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨cf2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        cases cf2 with
        | Break _ => exact (from_residual_ok_false' hLoad).elim
        | Continue _ =>
          obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          obtain ⟨cf3, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          cases cf3 with
          | Break _ => exact (from_residual_ok_false' hLoad).elim
          | Continue _ =>
            obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨cf4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            cases cf4 with
            | Break _ => exact (from_residual_ok_false' hLoad).elim
            | Continue _ =>
              obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              obtain ⟨cf5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              cases cf5 with
              | Break _ => exact (from_residual_ok_false' hLoad).elim
              | Continue _ =>
                obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨cf6, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                cases cf6 with
                | Break _ => exact (from_residual_ok_false' hLoad).elim
                | Continue _ =>
                  cases hPub : valReq.public with
                  | PrivateTransfer pt =>
                    simp only [hPub] at hLoad
                    obtain ⟨⟨_, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    split_ifs at hLoad
                    · cases Result.ok_injective hLoad
                    · have hInEq := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                      subst hInEq
                      simpa [hPub] using hCan
                    · cases Result.ok_injective hLoad
                    · cases Result.ok_injective hLoad
                    · have hInEq := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                      subst hInEq
                      simpa [hPub] using hCan
                  | Withdrawal wd =>
                    simp only [hPub] at hLoad
                    obtain ⟨⟨_, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    split_ifs at hLoad
                    · cases Result.ok_injective hLoad
                    · have hInEq := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                      subst hInEq
                      simpa [hPub] using hCan

#print axioms poolChunksM31_12_implies_fieldProjection2
#print axioms load_deposit_inputs_asset_id_canon
#print axioms load_terminal_inputs_commitments_canon

end AspisE2E.PoolDecodeCanon
end
