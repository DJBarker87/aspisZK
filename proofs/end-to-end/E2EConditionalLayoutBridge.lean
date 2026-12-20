import E2ETheoremAPayoutBinding
import E2EPortHG1MorningProofLayout
import E2EPortHNightSharedTerminal
import E2EPortHM2Src

/-!
# E2EConditionalLayoutBridge — Lightweight Layout, Marker, and `terminalWithDigest` Inversion Lemmas

Separates the structural inversions of `load_terminal_inputs_v1`, `plan_pair_forest_spend_layout_v1`,
`planMarker`, `prepareTerminal`, and `terminalWithDigest` into a lightweight module (no verifier
completeness or `AspisBlitzRustNV4Stmt` imports) so every file compiles well below the 8 GiB cap.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

noncomputable section

namespace AspisE2E.ConditionalLayoutBridge

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisX2
open AspisRefine
open AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.Combined32 (Entry32)
open AspisE2E.PortH.Night.Sha

/-! ## 1. Slice Update Helpers -/

/-- Replace element `idx` of a `Slice` in place, preserving length. -/
def setSliceAt {α : Type} (s : Slice α) (idx : Nat) (x : α) : Slice α :=
  Slice.from (s.val.set idx x) (by rw [List.length_set]; scalar_tac)

theorem setSliceAt_val {α : Type} (s : Slice α) (idx : Nat) (x : α) :
    (setSliceAt s idx x).val = s.val.set idx x :=
  Slice.from_val (s.val.set idx x) (by rw [List.length_set]; scalar_tac)

theorem setSliceAt_len {α : Type} (s : Slice α) (idx : Nat) (x : α) :
    (setSliceAt s idx x).val.length = s.val.length := by
  rw [setSliceAt_val, List.length_set]

theorem setSliceAt_index_eq {α : Type} (s : Slice α) (idx : Usize) (x : α)
    (hLt : idx.val < s.val.length) :
    Slice.index_usize (setSliceAt s idx.val x) idx = .ok x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, setSliceAt_val,
    List.getElem?_set_self hLt]

theorem setSliceAt_index_ne {α : Type} (s : Slice α) (idx : Nat) (j : Usize) (x : α)
    (hNe : idx ≠ j.val) :
    Slice.index_usize (setSliceAt s idx x) j = Slice.index_usize s j := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, setSliceAt_val,
    List.getElem?_set_ne hNe]

/-! ## 2. `load_terminal_inputs_v1` Invariance on Indices `≥ 3` and Checkpoint Length `192` -/

/-- `load_terminal_inputs_v1` reads only `accounts.len` and indices `0, 1, 2`. Any two account
slices agreeing on length and indices `0, 1, 2` yield identical `load_terminal_inputs_v1` results. -/
theorem load_terminal_inputs_v1_congr
    (pool : solana_pubkey.Pubkey)
    (a1 a2 : Slice AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (hLen : a1.val.length = a2.val.length)
    (h0 : Slice.index_usize a1 0#usize = Slice.index_usize a2 0#usize)
    (h1 : Slice.index_usize a1 1#usize = Slice.index_usize a2 1#usize)
    (h2 : Slice.index_usize a1 2#usize = Slice.index_usize a2 2#usize) :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool a1 data =
      AspisX2.pair_forest.load_terminal_inputs_v1 pool a2 data := by
  have hSLen : Slice.len a1 = Slice.len a2 := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hLen
  have hEmpty : core.slice.Slice.is_empty a1 = core.slice.Slice.is_empty a2 := by
    unfold core.slice.Slice.is_empty
    simp only [hLen]
  unfold AspisX2.pair_forest.load_terminal_inputs_v1
  simp only [hEmpty, hSLen, h0, h1, h2]

private theorem from_residual_err_false_lb {α E : Type} (inst : core.convert.From E E)
    (res : core.result.Result Never E) (x : α)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst res = .ok (.Ok x)) :
    False := by
  cases res with
  | Ok n => cases n
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases Result.ok_injective hEq

private theorem from_residual_pool_err_false_lb {α : Type}
    (res : core.result.Result Never AspisX2.error.PoolV1ProgramError) (x : α)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      AspisX2.solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError res = .ok (.Ok x)) :
    False := by
  cases res with
  | Ok n => cases n
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases Result.ok_injective hEq

private theorem try_branch_continue_inv_lb {α E : Type} (r : core.result.Result α E) (v : α)
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    r = .Ok v := by
  cases r with
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
      core.ops.control_flow.ControlFlow.Continue.injEq] at h
    rw [h]
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq, reduceCtorEq] at h

/-- Every successful `load_terminal_inputs_v1` decodes a retained 192-byte checkpoint account
at `accounts[1]`, so under adopted `PoolBorrowCarried cellBytes`,
`(cellBytes ca.data).val.length = 192` (`≠ 208`). -/
theorem load_terminal_inputs_v1_checkpoint_len_192
    (cellBytes : PoolCellBytes)
    (hCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (hLoad : AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ ca, Slice.index_usize accounts 1#usize = .ok ca ∧
      (cellBytes ca.data).val.length = 192 := by
  obtain ⟨⟨ma, ca, _, hCa, hDecCk, _⟩, _⟩ :=
    AspisE2E.TheoremA.load_terminal_inputs_full_extract pool accounts data inputs hLoad
  refine ⟨ca, hCa, ?_⟩
  unfold AspisX2.pair_forest.decode_terminal_checkpoint_box_v1 at hDecCk
  obtain ⟨rc, hrc, hDecCk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDecCk
  obtain ⟨cfc, hcfc, hDecCk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDecCk
  cases cfc with
  | Break res =>
    exact False.elim (from_residual_err_false_lb _ res inputs.checkpoint hDecCk)
  | Continue ckp' =>
    have hRet : AspisX2.pair_forest.decode_retained_pair_forest_checkpoint_account_v1
        pool ma.key ca = .ok (.Ok ckp') := by
      rw [← try_branch_continue_inv_lb rc ckp' hcfc]; exact hrc
    unfold AspisX2.pair_forest.decode_retained_pair_forest_checkpoint_account_v1 at hRet
    obtain ⟨ra, _, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRet
    obtain ⟨cfa, _, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRet
    cases cfa with
    | Break res => exact False.elim (from_residual_err_false_lb _ res ckp' hRet)
    | Continue _ =>
      dsimp only at hRet
      split at hRet
      · cases Result.ok_injective hRet
      · obtain ⟨⟨rB, rel⟩, hBorrow, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRet
        cases rB with
        | Err _ => cases Result.ok_injective hRet
        | Ok refD =>
          obtain ⟨slD, hDeref, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRet
          obtain ⟨rDec, hDec, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRet
          obtain ⟨rMap, hMap, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRet
          obtain ⟨cfd, hcfd, hRet⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRet
          cases cfd with
          | Break res => exact False.elim (from_residual_pool_err_false_lb res ckp' hRet)
          | Continue valC =>
            have hMapOk : rMap = .Ok valC := try_branch_continue_inv_lb rMap valC hcfd
            rw [hMapOk] at hMap
            cases rDec with
            | Err e =>
              unfold core.result.Result.map_err at hMap
              obtain ⟨_, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hMap
              cases Result.ok_injective hEq
            | Ok ck =>
              have hsEq : slD = cellBytes ca.data := hCarried ca refD rel slD hBorrow hDeref
              rw [hsEq] at hDec
              exact AspisE2E.ForestBase.decode_checkpoint_len_192 _ ck hDec

/-! ## 3. `plan_pair_forest_spend_layout_v1` Marker Index Determinism -/

/-- Exact characterization of `layout.marker_index` (`4#usize` vs `5#usize`) in terms of
`(program, lane, accounts[3])` alone. -/
theorem spend_layout_marker_branch
    (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool)
    (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
    (h : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane
      withdrawal hasFee is_native hints = .ok (.Ok layout)) :
    ∃ cur, Slice.index_usize accounts 3#usize = .ok cur ∧
      ((layout.marker_index = 4#usize ∧
        ((lane.tree.next_leaf_index = 0#u64 ∧
          AspisX2.pair_forest.account_is_zeroed_program_page cur program = .ok (.Ok true)) ∨
         ∃ cl nl,
          AspisX2.aspis_statement.pool_v1.root_history.root_history_location
            lane.tree.next_leaf_index = .ok cl ∧
          AspisX2.aspis_statement.pool_v1.root_history.root_history_location
            (Std.U64.wrapping_add lane.tree.next_leaf_index 1#u64) = .ok nl ∧
          cl.page_number = nl.page_number)) ∨
       (layout.marker_index = 5#usize ∧
        (lane.tree.next_leaf_index ≠ 0#u64 ∨
          AspisX2.pair_forest.account_is_zeroed_program_page cur program = .ok (.Ok false)) ∧
        ∃ cl nl,
          AspisX2.aspis_statement.pool_v1.root_history.root_history_location
            lane.tree.next_leaf_index = .ok cl ∧
          AspisX2.aspis_statement.pool_v1.root_history.root_history_location
            (Std.U64.wrapping_add lane.tree.next_leaf_index 1#u64) = .ok nl ∧
          cl.page_number ≠ nl.page_number)) := by
  unfold AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [lift, bind_ok] at h
  layout_steps h
  all_goals
    repeat' restore_continue6
    have exactLayout := core.result.Result.Ok.inj (Result.ok_injective h)
    cases exactLayout
    first
    | exact ⟨_, by assumption, Or.inl ⟨rfl, Or.inl ⟨by assumption, by assumption⟩⟩⟩
    | exact ⟨_, by assumption, Or.inl ⟨rfl, Or.inr ⟨_, _, by assumption, by assumption, by assumption⟩⟩⟩
    | exact ⟨_, by assumption, Or.inr ⟨rfl, Or.inr (by assumption), _, _, by assumption, by assumption, by assumption⟩⟩
    | exact ⟨_, by assumption, Or.inr ⟨rfl, Or.inl (by assumption), _, _, by assumption, by assumption, by assumption⟩⟩

/-- Any two successful calls to `plan_pair_forest_spend_layout_v1` with the same `(program, lane)`
and identical `accounts[3]` select the exact same `marker_index` (`4#usize` or `5#usize`). -/
theorem spend_layout_marker_index_det
    (program : solana_pubkey.Pubkey)
    (a1 a2 : Slice AspisX2.solana_account_info.AccountInfo)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool)
    (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (l1 l2 : AspisX2.pair_forest.PairForestSpendLayoutV1)
    (h1 : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program a1 lane
      withdrawal hasFee is_native hints = .ok (.Ok l1))
    (h2 : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program a2 lane
      withdrawal hasFee is_native hints = .ok (.Ok l2))
    (hIdx3 : Slice.index_usize a1 3#usize = Slice.index_usize a2 3#usize) :
    l2.marker_index = l1.marker_index := by
  obtain ⟨cur1, hCur1, hBr1⟩ := spend_layout_marker_branch program a1 lane withdrawal hasFee is_native hints l1 h1
  obtain ⟨cur2, hCur2, hBr2⟩ := spend_layout_marker_branch program a2 lane withdrawal hasFee is_native hints l2 h2
  have hCurEq : cur1 = cur2 := Result.ok_injective (hCur1.symm.trans (hIdx3.trans hCur2))
  subst hCurEq
  rcases hBr1 with ⟨hM1, hC1⟩ | ⟨hM1, hNz1, cl1, nl1, hcl1, hnl1, hNe1⟩
  · rcases hBr2 with ⟨hM2, _⟩ | ⟨hM2, hNz2, cl2, nl2, hcl2, hnl2, hNe2⟩
    · rw [hM1, hM2]
    · exfalso
      rcases hC1 with ⟨hZ, hPage⟩ | ⟨cl1, nl1, hcl1, hnl1, hEq1⟩
      · rcases hNz2 with hNeZ | hPageF
        · exact hNeZ hZ
        · cases core.result.Result.Ok.inj (Result.ok_injective (hPage.symm.trans hPageF))
      · have hc := Result.ok_injective (hcl1.symm.trans hcl2)
        have hn := Result.ok_injective (hnl1.symm.trans hnl2)
        subst hc; subst hn
        exact hNe2 hEq1
  · rcases hBr2 with ⟨hM2, hC2⟩ | ⟨hM2, _⟩
    · exfalso
      rcases hC2 with ⟨hZ, hPage⟩ | ⟨cl2, nl2, hcl2, hnl2, hEq2⟩
      · rcases hNz1 with hNeZ | hPageF
        · exact hNeZ hZ
        · cases core.result.Result.Ok.inj (Result.ok_injective (hPage.symm.trans hPageF))
      · have hc := Result.ok_injective (hcl1.symm.trans hcl2)
        have hn := Result.ok_injective (hnl1.symm.trans hnl2)
        subst hc; subst hn
        exact hNe1 hEq2
    · rw [hM1, hM2]

/-! ## 4. Unified Inversion of `terminalWithDigest` Through `planMarker` and `classify_nullifier_marker_account_v1` -/

private theorem outcome_lift_lb {α : Type} (d : Parts → Result DigestBytes) (r : Result α) :
    outcome d (Trace.lift r) = r := by
  simp [outcome, Trace.lift, AspisV8R19.MemoizedProgramLaw.eval]

private theorem outcome_bind_lb {α β : Type} (d : Parts → Result DigestBytes)
    (t : Trace α) (f : α → Trace β) :
    outcome d (t.bind f) = (outcome d t >>= fun a => outcome d (f a)) :=
  outcome_bind d t f

/-- Every successful `planMarker` (under ANY digest interpretation `d`) passes
`classify_nullifier_marker_account_v1 program_id marker_account`. -/
theorem planMarker_ok_implies_classify_ok
    (d : Parts → Result DigestBytes)
    (program_id : solana_pubkey.Pubkey)
    (marker_account : AspisX2.solana_account_info.AccountInfo)
    (marker : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
    (h : outcome d (planMarker program_id marker_account marker) = .ok (.Ok planned)) :
    ∃ prep, AspisX2.nullifier.classify_nullifier_marker_account_v1 program_id marker_account =
      .ok (.Ok prep) := by
  unfold planMarker at h
  simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
  obtain ⟨r, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨r1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨cf, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases cf with
  | Break res =>
    dsimp only at h
    rw [outcome_lift_lb] at h
    exact False.elim (from_residual_pool_err_false_lb res planned h)
  | Continue val =>
    dsimp only at h
    simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
    obtain ⟨pool, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨a, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨r2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨cf1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases cf1 with
    | Break res =>
      dsimp only at h
      rw [outcome_lift_lb] at h
      exact False.elim (from_residual_err_false_lb _ res planned h)
    | Continue val1 =>
      rcases val1 with ⟨expected_address, seed⟩
      dsimp only at h
      simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
      obtain ⟨b, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [↓reduceIte, Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
        obtain ⟨pe, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        simp only [Pure.pure, outcome_lift_lb] at hEq
        cases Result.ok_injective hEq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
        obtain ⟨b1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        cases b1 with
        | true =>
          simp only [↓reduceIte, Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
          obtain ⟨pe, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          simp only [Pure.pure, outcome_lift_lb] at hEq
          cases Result.ok_injective hEq
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
          obtain ⟨r3, hr3, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          obtain ⟨cf2, hcf2, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases cf2 with
          | Break res =>
            dsimp only at h
            rw [outcome_lift_lb] at h
            exact False.elim (from_residual_err_false_lb _ res planned h)
          | Continue val2 =>
            exact ⟨val2, by rw [← try_branch_continue_inv_lb r3 val2 hcf2]; exact hr3⟩

/-- Every successful `prepareTerminal` (under ANY digest `d`) succeeds in
`plan_pair_forest_spend_layout_v1`, indexes `accounts[layout.marker_index]`, and passes
`classify_nullifier_marker_account_v1` on that marker account. -/
theorem prepareTerminal_ok_implies_layout_marker_classify
    {R : Type} (d : Parts → Result DigestBytes)
    (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent)
    (rt rtOut : R)
    (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
    (ready : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan fplan : Option AspisX2.pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize)
    (h : outcome d (prepareTerminal inst program_id accounts inputs rent rt) =
      .ok (.Ok (layout, ready, wplan, fplan, created), rtOut)) :
    ∃ is_native ma prep,
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      AspisX2.nullifier.classify_nullifier_marker_account_v1 program_id ma = .ok (.Ok prep) := by
  unfold prepareTerminal at h
  simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
  obtain ⟨ai, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨is_native, hNat, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨r, hr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases cf with
  | Break res =>
    dsimp only at h
    simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
    obtain ⟨r1, hr1, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    simp only [Pure.pure, outcome_lift_lb] at hEq
    have hOk := (Prod.mk.inj (Result.ok_injective hEq)).1
    rw [hOk] at hr1
    exact False.elim (from_residual_err_false_lb _ res _ hr1)
  | Continue val =>
    dsimp only at h
    simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
    have hLay : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok val) := by
      rw [← try_branch_continue_inv_lb r val hcf]; exact hr
    obtain ⟨ai1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨ai2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨r1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨cf1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases cf1 with
    | Break res =>
      dsimp only at h
      simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
      obtain ⟨r2, hr2, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      simp only [Pure.pure, outcome_lift_lb] at hEq
      have hOk := (Prod.mk.inj (Result.ok_injective hEq)).1
      rw [hOk] at hr2
      exact False.elim (from_residual_err_false_lb _ res _ hr2)
    | Continue _ =>
      dsimp only at h
      simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
      obtain ⟨ai3, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨r2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨cf2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases cf2 with
      | Break res =>
        dsimp only at h
        simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
        obtain ⟨r3, hr3, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        simp only [Pure.pure, outcome_lift_lb] at hEq
        have hOk := (Prod.mk.inj (Result.ok_injective hEq)).1
        rw [hOk] at hr3
        exact False.elim (from_residual_err_false_lb _ res _ hr3)
      | Continue _ =>
        dsimp only at h
        simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
        obtain ⟨ai4, hAi4, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨pvtk, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨a, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨a1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨r3, hr3, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨cf3, hcf3, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        cases cf3 with
        | Break res =>
          dsimp only at h
          simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
          obtain ⟨r4, hr4, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          simp only [Pure.pure, outcome_lift_lb] at hEq
          have hOk := (Prod.mk.inj (Result.ok_injective hEq)).1
          rw [hOk] at hr4
          exact False.elim (from_residual_err_false_lb _ res _ hr4)
        | Continue val1 =>
          dsimp only at h
          simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
          let mk : AspisX2.aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1 :=
            { transition_kind := pvtk
              pool := a
              deployment_domain := inputs.master.identity.deployment_domain
              nullifier := a1
              retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence
              retained_anchor_root := inputs.checkpoint.global_root
              verifier_profile := inputs.request.verifier_profile
              verifier_release := inputs.request.verifier_release }
          have hPlanM : outcome d (planMarker program_id ai4 mk) = .ok (.Ok val1) := by
            rw [← try_branch_continue_inv_lb r3 val1 hcf3]; exact hr3
          obtain ⟨prep, hCls⟩ := planMarker_ok_implies_classify_ok d program_id ai4 mk val1 hPlanM
          obtain ⟨r4, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          obtain ⟨cf4, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases cf4 with
          | Break res =>
            dsimp only at h
            simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
            obtain ⟨r5, hr5, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            simp only [Pure.pure, outcome_lift_lb] at hEq
            have hOk := (Prod.mk.inj (Result.ok_injective hEq)).1
            rw [hOk] at hr5
            exact False.elim (from_residual_err_false_lb _ res _ hr5)
          | Continue val2 =>
            dsimp only at h
            simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
            obtain ⟨r5, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            obtain ⟨cf5, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            cases cf5 with
            | Break res =>
              dsimp only at h
              simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
              obtain ⟨r6, hr6, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              simp only [Pure.pure, outcome_lift_lb] at hEq
              have hOk := (Prod.mk.inj (Result.ok_injective hEq)).1
              rw [hOk] at hr6
              exact False.elim (from_residual_err_false_lb _ res _ hr6)
            | Continue val3 =>
              dsimp only at h
              simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
              obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              obtain ⟨⟨r6, rt1⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              obtain ⟨cf6, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              cases cf6 with
              | Break res =>
                dsimp only at h
                simp only [Bind.bind, outcome_bind_lb, outcome_lift_lb] at h
                obtain ⟨r7, hr7, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                simp only [Pure.pure, outcome_lift_lb] at hEq
                have hOk := (Prod.mk.inj (Result.ok_injective hEq)).1
                rw [hOk] at hr7
                exact False.elim (from_residual_err_false_lb _ res _ hr7)
              | Continue val4 =>
                rcases val4 with ⟨ready_m, created_len⟩
                dsimp only at h
                simp only [Pure.pure, outcome_lift_lb] at h
                have hEq := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective h)).1
                rcases Prod.mk.inj hEq with ⟨hVal, _⟩
                subst hVal
                exact ⟨is_native, ai4, prep, hNat, hLay, hAi4, hCls⟩

/-- Unified inversion for `terminalWithDigest` (covering BOTH `TerminalCall.run` via `sharedDigest H`
AND `processTraceAt7S solanaSpec` via `terminalWithDigest_sdk`). -/
theorem terminalWithDigest_ok_implies_inputs_layout_marker_classify
    {R : Type} (d : Parts → Result DigestBytes) (sp : AspisE2E.PortH.TerminalSpec)
    (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : AspisX2.solana_rent.Rent) (rt rtOut : R) (host hOut : Unit)
    (initial log : List (Entry32 R))
    (h : terminalWithDigest d sp inst pool accounts data slot rent rt host initial =
      .ok ((.Ok (), rtOut, hOut), log)) :
    ∃ inputs is_native layout ma prep,
      AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      AspisX2.nullifier.classify_nullifier_marker_account_v1 pool ma = .ok (.Ok prep) := by
  unfold terminalWithDigest at h
  obtain ⟨loaded, hLoad, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases loaded with
  | Err err =>
    have hEq := (Prod.mk.inj (Result.ok_injective h)).1
    cases (Prod.mk.inj hEq).1
  | Ok inputs =>
    obtain ⟨prepared, hPrep, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨verified, _, hFin⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    rcases prepared with ⟨⟨pRes, pRt⟩, pLog⟩
    cases pRes with
    | Err err =>
      change Result.ok ((core.result.Result.Err err, verified.1.2.1, verified.1.2.2), verified.2) =
        Result.ok ((core.result.Result.Ok (), rtOut, hOut), log) at hFin
      have hEq := (Prod.mk.inj (Result.ok_injective hFin)).1
      cases (Prod.mk.inj hEq).1
    | Ok fields =>
      rcases fields with ⟨layout, ready, wplan, fplan, created⟩
      unfold prepareTrace32Reads at hPrep
      rw [outcome_bind_lb] at hPrep
      obtain ⟨⟨pAns, pAfter, pCalls⟩, hTerm, hTail⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hPrep
      rw [outcome_lift_lb] at hTail
      have hTailEq := Result.ok_injective hTail
      have hAnsEq : pAns = .Ok (layout, ready, wplan, fplan, created) :=
        (Prod.mk.inj (Prod.mk.inj hTailEq).1).1
      rw [hAnsEq] at hTerm
      obtain ⟨is_native, ma, prep, hNat, hLay, hMa, hCls⟩ :=
        prepareTerminal_ok_implies_layout_marker_classify d (AspisRefine.Pool.Logged28.logged inst)
          pool accounts inputs rent (rt, []) (pAfter, pCalls) layout ready wplan fplan created hTerm
      exact ⟨inputs, is_native, layout, ma, prep, hLoad, hNat, hLay, hMa, hCls⟩

/-! ## 5. `plan_pair_forest_spend_layout_v1` Proof Index and `terminalCallSucceeded` Proof Extraction -/

private theorem wrapping_add_small_eq (a b c : Usize) (hsum : a.val + b.val = c.val)
    (hbound : c.val ≤ 32) :
    Usize.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq, hsum]
  have size : 32 < Usize.size := by scalar_tac
  exact Nat.mod_eq_of_lt (by simpa using (show c.val < Usize.size by omega))

/-- In every successful `plan_pair_forest_spend_layout_v1`, `layout.marker_index` is `4` or `5`
and `layout.proof_index = marker_index + 6` (`10` or `11`), strictly above indices `0..3` and
distinct from `layout.marker_index`. -/
theorem spend_layout_proof_index_eq
    (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool)
    (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
    (h : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane
      withdrawal hasFee is_native hints = .ok (.Ok layout)) :
    (layout.marker_index = 4#usize ∧ layout.proof_index = 10#usize) ∨
    (layout.marker_index = 5#usize ∧ layout.proof_index = 11#usize) := by
  unfold AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [lift, bind_ok] at h
  layout_steps h
  all_goals
    repeat' restore_continue6
    have exactLayout := core.result.Result.Ok.inj (Result.ok_injective h)
    cases exactLayout
    dsimp only
    first
    | exact Or.inl ⟨rfl, wrapping_add_small_eq 4#usize 6#usize 10#usize rfl (by decide)⟩
    | exact Or.inr ⟨rfl, wrapping_add_small_eq 5#usize 6#usize 11#usize rfl (by decide)⟩

/-- Any two successful calls to `plan_pair_forest_spend_layout_v1` with the same `(program, lane)`
and identical `accounts[3]` select the exact same `proof_index` (`10#usize` or `11#usize`). -/
theorem spend_layout_proof_index_det
    (program : solana_pubkey.Pubkey)
    (a1 a2 : Slice AspisX2.solana_account_info.AccountInfo)
    (lane : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool)
    (hints : AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (l1 l2 : AspisX2.pair_forest.PairForestSpendLayoutV1)
    (h1 : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program a1 lane
      withdrawal hasFee is_native hints = .ok (.Ok l1))
    (h2 : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 program a2 lane
      withdrawal hasFee is_native hints = .ok (.Ok l2))
    (hIdx3 : Slice.index_usize a1 3#usize = Slice.index_usize a2 3#usize) :
    l2.proof_index = l1.proof_index := by
  have hM := spend_layout_marker_index_det program a1 a2 lane withdrawal hasFee is_native hints l1 l2 h1 h2 hIdx3
  rcases spend_layout_proof_index_eq program a1 lane withdrawal hasFee is_native hints l1 h1 with ⟨hM1, hP1⟩ | ⟨hM1, hP1⟩ <;>
    rcases spend_layout_proof_index_eq program a2 lane withdrawal hasFee is_native hints l2 h2 with ⟨hM2, hP2⟩ | ⟨hM2, hP2⟩
  · rw [hP1, hP2]
  · rw [hM1, hM2] at hM; cases hM
  · rw [hM1, hM2] at hM; cases hM
  · rw [hP1, hP2]

theorem verifier_dispatch_cpi_proof0 {V : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst
      plan proof master checkpoint lane registry program checkpoints v = .ok (.Ok answer, after)) :
    ∃ ix cpiInfos returnedProgram returnedBytes,
      Slice.index_usize cpiInfos 0#usize = .ok proof ∧
      inst.invoke_for_return_data_v1 v ix cpiInfos = .ok (.Ok (some (returnedProgram, returnedBytes)), after) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  obtain ⟨r0, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨cf0, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases cf0 with
  | Break res0 =>
    obtain ⟨rr0, hrr0, hEq0⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hOk0 : rr0 = .Ok answer := (Prod.mk.inj (Result.ok_injective hEq0)).1
    subst hOk0; exact False.elim (from_residual_err_false_lb _ _ _ hrr0)
  | Continue _ =>
  obtain ⟨r1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨cf1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases cf1 with
  | Break res1 =>
    obtain ⟨rr1, hrr1, hEq1⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hOk1 : rr1 = .Ok answer := (Prod.mk.inj (Result.ok_injective hEq1)).1
    subst hOk1; exact False.elim (from_residual_err_false_lb _ _ _ hrr1)
  | Continue _ =>
  obtain ⟨r2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨cf2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases cf2 with
  | Break res2 =>
    obtain ⟨rr2, hrr2, hEq2⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hOk2 : rr2 = .Ok answer := (Prod.mk.inj (Result.ok_injective hEq2)).1
    subst hOk2; exact False.elim (from_residual_err_false_lb _ _ _ hrr2)
  | Continue _ =>
  by_cases hl : Slice.len registry = 2#usize
  case neg =>
    have hn : (Slice.len registry != 2#usize) = true := by simpa using hl
    simp only [hn, ite_true] at h
    split at h <;> simp at h
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  obtain ⟨reg0, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨reg1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨vc0, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  simp only [metas.2, Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨ai3, _⟩, hcl3, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hProofEq : ai3 = proof := clone _ _ _ hcl3
  rw [hProofEq] at h
  obtain ⟨⟨ai4, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai5, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai6, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai7, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai8, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai9, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai10, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨returned, nextRuntime⟩, hinvoke, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  try dsimp only [Aeneas.Std.uncurry] at h
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok returned =>
    try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    cases returned with
    | none =>
      try dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨_, _, hEqN⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases (Prod.mk.inj (Result.ok_injective hEqN)).1
    | some value =>
      rcases value with ⟨retProg, retData⟩
      try dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨b, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [ite_true] at h
        obtain ⟨_, _, hEqT⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        cases (Prod.mk.inj (Result.ok_injective hEqT)).1
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        split at h
        · obtain ⟨_, _, hEqL⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases (Prod.mk.inj (Result.ok_injective hEqL)).1
        · obtain ⟨decRes, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases decRes with
          | Err _ =>
            obtain ⟨r5, hr5, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            obtain ⟨cf4, hcf4, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hR5Err : ∃ e5, r5 = .Err e5 := by
              unfold core.result.Result.map_err at hr5
              obtain ⟨e5, _, hr5⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr5
              exact ⟨e5, (Result.ok_injective hr5).symm⟩
            obtain ⟨e5, rfl⟩ := hR5Err
            have hcf4Eq : cf4 = .Break (.Err e5) := Result.ok_injective hcf4.symm
            subst hcf4Eq
            obtain ⟨r6, hr6, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hOk : r6 = .Ok answer := (Prod.mk.inj (Result.ok_injective h)).1
            subst hOk
            exact False.elim (from_residual_pool_err_false_lb _ _ hr6)
          | Ok valRes =>
            simp only [core.result.Result.map_err, bind_ok] at h
            obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hEnd : nextRuntime = after := (Prod.mk.inj (Result.ok_injective h)).2
            rw [hEnd] at hinvoke
            refine ⟨_, _, retProg, retData, ?_, hinvoke⟩
            simp [Slice.index_usize, Array.to_slice, Slice.from_val, Array.make]

theorem verify_terminal_extracts_proof
    (inst : pair_forest.PairForestTerminalHostV1 Unit) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : U64)
    (host hostOut : Unit) (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1 inst program_id accounts inputs layout current_slot host =
      .ok (.Ok verified, hostOut)) :
    ∃ master checkpoint lane registry verifier proof verifierCheckpoint authenticated,
      Slice.index_usize accounts layout.proof_index = .ok proof ∧
      inst.verify host program_id master checkpoint lane inputs.master.verifier_policy registry
        verifier proof verifierCheckpoint inputs.request current_slot = .ok (.Ok authenticated, hostOut) := by
  unfold pair_forest.verify_terminal_v1 at h
  obtain ⟨master, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨checkpoint, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨lane, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  try simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨registry, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨verifier, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨proof, hProof, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases hci : layout.verifier_checkpoint_index with
  | none =>
    simp only [hci] at h
    obtain ⟨verifierCheckpoint, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨⟨returned, host1⟩, hverify, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    try dsimp only [Aeneas.Std.uncurry] at h
    cases returned with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok authenticated =>
      cases host1; cases hostOut
      exact ⟨master, checkpoint, lane, registry, verifier, proof, verifierCheckpoint, authenticated,
        hProof, hverify⟩
  | some idx =>
    simp only [hci] at h
    obtain ⟨verifierCheckpoint, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨⟨returned, host1⟩, hverify, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    try dsimp only [Aeneas.Std.uncurry] at h
    cases returned with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok authenticated =>
      cases host1; cases hostOut
      exact ⟨master, checkpoint, lane, registry, verifier, proof, verifierCheckpoint, authenticated,
        hProof, hverify⟩

#print axioms load_terminal_inputs_v1_congr
#print axioms load_terminal_inputs_v1_checkpoint_len_192
#print axioms spend_layout_marker_index_det
#print axioms spend_layout_proof_index_eq
#print axioms spend_layout_proof_index_det
#print axioms verifier_dispatch_cpi_proof0
#print axioms verify_terminal_extracts_proof
#print axioms terminalWithDigest_ok_implies_inputs_layout_marker_classify

end AspisE2E.ConditionalLayoutBridge
