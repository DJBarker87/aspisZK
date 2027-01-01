#!/usr/bin/env python3
"""Port the affected V2-PIN-9 Pool-cone Lean files onto the combined V2-PIN-10-POOL
Pool translation (`AspisV2Pool/Funs.lean`, full solmath-fields swap + POOLCAP deposit limits).

Exact modules ported (9 modules; every other module in the 299-module Pool cone besides
`AspisV2Pool.{Types,Funs}` and `funds11.Poseidon24Ref` stays byte-identical to PIN-9):
  1. `f10/Dispatch.lean`      - adds `.as2l` to `PoolMagic24`, `classifyPoolMagic`,
                                `dispatch_pool_instruction_v1_exact`, and guards the stack-height
                                conjunct of `process_instruction_complete_dispatch` by `≠ .as2l`.
  2. `funds5/Outer.lean`      - ports `deposit_calls` for `core_accounts`/`limits_acct` split and
                                `enforce_deposit_limits_24`.
  3. `f10/Calls.lean`         - ports `deposit_calls_exact` and adds `setLimits_calls_exact`.
  4. `f10/Effects.lean`       - adds `Event.setLimits` (incoming = 0, outgoing = 0, queries = []).
  5. `f10/Links.lean`         - ports `depositLink` for `core_accounts`/`limits_acct` and adds
                                `setLimitsLink`.
  6. `f10/Processor.lean`     - adds `.as2l` arm to `processAtW24`/`processAt`, adds
                                `setLimits_effect`, ports `deposit_effect` & `processAtW24_sound`.
  7. `funds11/RuntimeLinks.lean` - adds `NativeSetLimitsLink24`/`SplSetLimitsLink24`, ports
                                `NativeDepositLink24`/`SplDepositLink24`, `processAtPhysicalW24`,
                                `native_processAtW24_preserves_owner`,
                                `processAtPhysicalW24_to_processAtW24`,
                                `processAtPhysicalW24_preserves_invariant`.
  8. `funds11/OrderedHistory.lean` - handles `case as2l` and updated `as2d` (`core_accounts`)
                                across all 16 `classifyPoolMagic` sites.
  9. `nkrefine/PoolCodeNK.lean` - adds `| setLimits` arm in `physicalCustody_code`.

Every edit asserts exact single-match (or counted-match) anchors on the pinned PIN-9 source.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"{label}: expected 1 match, found {n}")
    return text.replace(old, new, 1)


def port_dispatch(text: str) -> str:
    text = once(
        text,
        "  | asq8 -- `[65, 83, 81, 56]` V1 terminal spend\n  | other",
        "  | asq8 -- `[65, 83, 81, 56]` V1 terminal spend\n  | as2l -- `[65, 83, 50, 76]` V2 w24 set deposit limits (POOLCAP)\n  | other",
        "Dispatch PoolMagic24",
    )
    text = once(
        text,
        "  | .asq8 => [65#u8, 83#u8, 81#u8, 56#u8]\n  | .other => []",
        "  | .asq8 => [65#u8, 83#u8, 81#u8, 56#u8]\n  | .as2l => [65#u8, 83#u8, 50#u8, 76#u8]\n  | .other => []",
        "Dispatch PoolMagic24.bytes",
    )
    text = once(
        text,
        "  else if p = PoolMagic24.asq8.bytes then .asq8\n  else .other",
        "  else if p = PoolMagic24.asq8.bytes then .asq8\n  else if p = PoolMagic24.as2l.bytes then .as2l\n  else .other",
        "Dispatch classifyPoolMagic",
    )
    text = once(
        text,
        "        pair_forest_w24.process_pair_forest_terminal_w24\n"
        "          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1\n"
        "          program_id accounts instruction_data clock.slot rent () = .ok (.Ok (), u)\n"
        "    | _ => False := by",
        "        pair_forest_w24.process_pair_forest_terminal_w24\n"
        "          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1\n"
        "          program_id accounts instruction_data clock.slot rent () = .ok (.Ok (), u)\n"
        "    | .as2l =>\n"
        "      ∃ u : Unit,\n"
        "        deposit_limits.process_set_deposit_limits_w24\n"
        "          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1\n"
        "          program_id accounts instruction_data () = .ok (.Ok (), u)\n"
        "    | _ => False := by",
        "Dispatch exact stmt",
    )
    text = once(
        text,
        "  simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk\n"
        "  -- 5. Any other prefix (including the retired width-8 magics) returns Err InvalidInstructionData\n"
        "  exact (by have := Result.ok_injective hOk; cases this)",
        "  simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk\n"
        "  -- 5. AS2L (POOLCAP set deposit limits)\n"
        "  obtain ⟨s7, hs7, hs7Val⟩ := array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 50#u8, 76#u8])\n"
        "  rw [hs7, bind_ok, slice_eq_u8_iff_val_eq, bind_ok, hMagicVal, hs7Val] at hOk\n"
        "  change (if decide (instruction_data.val.take 4 = PoolMagic24.as2l.bytes) = true then _ else _) = _ at hOk\n"
        "  by_cases h7 : instruction_data.val.take 4 = PoolMagic24.as2l.bytes\n"
        "  · rw [classify_eq (by decide) h7]\n"
        "    simp only [h7, decide_true, ↓reduceIte] at hOk\n"
        "    obtain ⟨⟨r1, u⟩, hF, hRet⟩ := bind_eq_ok_inv hOk\n"
        "    have hr1 : r1 = .Ok () := by\n"
        "      have := Result.ok_injective hRet; cases this; rfl\n"
        "    subst hr1\n"
        "    exact ⟨u, hF⟩\n"
        "  simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk\n"
        "  -- 6. Any other prefix (including the retired width-8 magics) returns Err InvalidInstructionData\n"
        "  exact (by have := Result.ok_injective hOk; cases this)",
        "Dispatch exact proof",
    )
    old_complete = (
        "theorem process_instruction_complete_dispatch\n"
        "    (program_id : solana_pubkey.Pubkey)\n"
        "    (accounts : Slice solana_account_info.AccountInfo)\n"
        "    (instruction_data : Slice U8)\n"
        "    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ())) :\n"
        "    (∃ sh : Usize,\n"
        "      processor.runtime_stack_height_v1 = .ok sh ∧\n"
        "      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok sh) ∧\n"
        "    4 ≤ instruction_data.val.length ∧\n"
        "    processor.dispatch_pool_instruction_v1 program_id accounts instruction_data =\n"
        "      .ok (.Ok (.Ok ())) := by\n"
        "  unfold processor.process_instruction at hOk\n"
        "  obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  obtain ⟨sh, hSh, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  obtain ⟨rReq, hReq, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  rcases try_branch_cases hBr with ⟨_, hrOk, hCf⟩ | ⟨err, _, hCf⟩\n"
        "  swap; · rw [hCf] at hOk; exact absurd hOk (from_residual_same_ne_ok err ())\n"
        "  rw [hCf] at hOk; dsimp only at hOk\n"
        "  rw [hrOk] at hReq\n"
        "  unfold processor.require_transaction_level_invocation_v1 at hReq\n"
        "  obtain ⟨th, hTh, hReq⟩ := bind_eq_ok_inv hReq\n"
        "  have hShEq : sh = th := by\n"
        "    by_contra hNe\n"
        "    have hBne : (sh != th) = true := by simp [bne_iff_ne, hNe]\n"
        "    simp only [hBne, ↓reduceIte] at hReq\n"
        "    obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hReq\n"
        "    exact (by have := Result.ok_injective hErr; cases this)\n"
        "  subst hShEq\n"
        "  by_cases hLt : Slice.len instruction_data < 4#usize\n"
        "  · simp only [hLt, ↓reduceIte] at hOk\n"
        "    exact (by have := Result.ok_injective hOk; cases this)\n"
        "  · simp only [hLt, ↓reduceIte] at hOk\n"
        "    have hGe4 : 4 ≤ instruction_data.val.length := by\n"
        "      have hNotLt : ¬ ((Slice.len instruction_data).val < (4#usize).val) := by\n"
        "        intro h; exact hLt ((UScalar.lt_equiv _ _).mpr h)\n"
        "      have hLenEq : (Slice.len instruction_data).val = instruction_data.val.length := Slice.len_val _\n"
        "      change ¬ ((Slice.len instruction_data).val < 4) at hNotLt\n"
        "      omega\n"
        "    obtain ⟨r1, hDisp, hOk⟩ := bind_eq_ok_inv hOk\n"
        "    cases r1 with\n"
        "    | Err err => exact (by have := Result.ok_injective hOk; cases this)\n"
        "    | Ok res =>\n"
        "      cases res with\n"
        "      | Ok u =>\n"
        "        cases u\n"
        "        exact ⟨⟨sh, hSh, hTh⟩, hGe4, hDisp⟩\n"
        "      | Err err =>\n"
        "        obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk\n"
        "        obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk\n"
        "        exact (by have := Result.ok_injective hOk; cases this)"
    )
    new_complete = (
        "private theorem is_set_deposit_limits_gate_true_implies_as2l\n"
        "    {instruction_data : Slice U8}\n"
        "    (hGate : processor.is_set_deposit_limits_gate_v1 instruction_data = .ok true) :\n"
        "    classifyPoolMagic instruction_data = .as2l := by\n"
        "  unfold processor.is_set_deposit_limits_gate_v1\n"
        "    deposit_limits.is_set_deposit_limits_instruction_v1 at hGate\n"
        "  dsimp only at hGate\n"
        "  split_ifs at hGate with hGe\n"
        "  · obtain ⟨s, hs, hGate⟩ := bind_eq_ok_inv hGate\n"
        "    obtain ⟨s1, hs1, hGate⟩ := bind_eq_ok_inv hGate\n"
        "    rw [slice_eq_u8_iff_val_eq] at hGate\n"
        "    have hEq : s.val = s1.val := of_decide_eq_true (Result.ok_injective hGate)\n"
        "    have hGeNat : (4#usize).val ≤ instruction_data.length := by\n"
        "      have h := (UScalar.le_equiv _ _).mp hGe\n"
        "      have hLenEq : (Slice.len instruction_data).val = instruction_data.length := Slice.len_val _\n"
        "      omega\n"
        "    have hSVal : s.val = instruction_data.val.take 4 := by\n"
        "      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice\n"
        "        core.slice.index.SliceIndexRangeUsizeSlice.index at hs\n"
        "      dsimp only at hs\n"
        "      split_ifs at hs with hCond\n"
        "      · have hSliceEq := Result.ok_injective hs\n"
        "        rw [← hSliceEq, Slice.from_val]\n"
        "        simp\n"
        "      · exfalso; exact hCond ⟨by decide, hGeNat⟩\n"
        "    have hS1Val : s1.val = PoolMagic24.as2l.bytes := by\n"
        "      unfold deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_MAGIC at hs1\n"
        "      obtain ⟨s1', hs1', hs1'Val⟩ :=\n"
        "        array_full_slice_ok (Array.make 4#usize [65#u8, 83#u8, 50#u8, 76#u8])\n"
        "      have hSame := Result.ok_injective (hs1.symm.trans hs1')\n"
        "      rw [hSame]; exact hs1'Val\n"
        "    exact classify_eq (by decide) (hSVal.symm.trans (hEq.trans hS1Val))\n"
        "  · cases Result.ok_injective hGate\n"
        "\n"
        "private theorem dispatch_tail_ok\n"
        "    {program_id : solana_pubkey.Pubkey}\n"
        "    {accounts : Slice solana_account_info.AccountInfo}\n"
        "    {instruction_data : Slice U8}\n"
        "    (hTail : (if Slice.len instruction_data < 4#usize then\n"
        "        ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)\n"
        "      else do\n"
        "        let r ← processor.dispatch_pool_instruction_v1 program_id accounts instruction_data\n"
        "        match r with\n"
        "        | core.result.Result.Ok result =>\n"
        "          match result with\n"
        "          | core.result.Result.Ok _ => ok (core.result.Result.Ok ())\n"
        "          | core.result.Result.Err _ =>\n"
        "            let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))\n"
        "            solana_program.program.set_return_data s1\n"
        "            ok result\n"
        "        | core.result.Result.Err err => ok (core.result.Result.Err err)) = .ok (.Ok ())) :\n"
        "    4 ≤ instruction_data.val.length ∧\n"
        "    processor.dispatch_pool_instruction_v1 program_id accounts instruction_data =\n"
        "      .ok (.Ok (.Ok ())) := by\n"
        "  by_cases hLt : Slice.len instruction_data < 4#usize\n"
        "  · simp only [hLt, ↓reduceIte] at hTail\n"
        "    exact (by have := Result.ok_injective hTail; cases this)\n"
        "  · simp only [hLt, ↓reduceIte] at hTail\n"
        "    have hGe4 : 4 ≤ instruction_data.val.length := by\n"
        "      have hNotLt : ¬ ((Slice.len instruction_data).val < (4#usize).val) := by\n"
        "        intro h; exact hLt ((UScalar.lt_equiv _ _).mpr h)\n"
        "      have hLenEq : (Slice.len instruction_data).val = instruction_data.val.length := Slice.len_val _\n"
        "      change ¬ ((Slice.len instruction_data).val < 4) at hNotLt\n"
        "      omega\n"
        "    obtain ⟨r1, hDisp, hTail⟩ := bind_eq_ok_inv hTail\n"
        "    cases r1 with\n"
        "    | Err err => exact (by have := Result.ok_injective hTail; cases this)\n"
        "    | Ok res =>\n"
        "      cases res with\n"
        "      | Ok u =>\n"
        "        cases u\n"
        "        exact ⟨hGe4, hDisp⟩\n"
        "      | Err err =>\n"
        "        obtain ⟨_, _, hTail⟩ := bind_eq_ok_inv hTail\n"
        "        obtain ⟨_, _, hTail⟩ := bind_eq_ok_inv hTail\n"
        "        exact (by have := Result.ok_injective hTail; cases this)\n"
        "\n"
        "theorem process_instruction_complete_dispatch\n"
        "    (program_id : solana_pubkey.Pubkey)\n"
        "    (accounts : Slice solana_account_info.AccountInfo)\n"
        "    (instruction_data : Slice U8)\n"
        "    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ())) :\n"
        "    (classifyPoolMagic instruction_data ≠ .as2l →\n"
        "      ∃ sh : Usize,\n"
        "        processor.runtime_stack_height_v1 = .ok sh ∧\n"
        "        solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok sh) ∧\n"
        "    4 ≤ instruction_data.val.length ∧\n"
        "    processor.dispatch_pool_instruction_v1 program_id accounts instruction_data =\n"
        "      .ok (.Ok (.Ok ())) := by\n"
        "  unfold processor.process_instruction at hOk\n"
        "  obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  obtain ⟨bGate, hGate, hOk⟩ := bind_eq_ok_inv hOk\n"
        "  cases bGate with\n"
        "  | true =>\n"
        "    simp only [↓reduceIte] at hOk\n"
        "    have hAs2l : classifyPoolMagic instruction_data = .as2l :=\n"
        "      is_set_deposit_limits_gate_true_implies_as2l hGate\n"
        "    obtain ⟨hGe4, hDisp⟩ := dispatch_tail_ok hOk\n"
        "    exact ⟨fun hNe => absurd hAs2l hNe, hGe4, hDisp⟩\n"
        "  | false =>\n"
        "    simp only [Bool.false_eq_true, ↓reduceIte] at hOk\n"
        "    obtain ⟨sh, hSh, hOk⟩ := bind_eq_ok_inv hOk\n"
        "    obtain ⟨rReq, hReq, hOk⟩ := bind_eq_ok_inv hOk\n"
        "    obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk\n"
        "    rcases try_branch_cases hBr with ⟨_, hrOk, hCf⟩ | ⟨err, _, hCf⟩\n"
        "    swap; · rw [hCf] at hOk; exact absurd hOk (from_residual_same_ne_ok err ())\n"
        "    rw [hCf] at hOk; dsimp only at hOk\n"
        "    rw [hrOk] at hReq\n"
        "    unfold processor.require_transaction_level_invocation_v1 at hReq\n"
        "    obtain ⟨th, hTh, hReq⟩ := bind_eq_ok_inv hReq\n"
        "    have hShEq : sh = th := by\n"
        "      by_contra hNe\n"
        "      have hBne : (sh != th) = true := by simp [bne_iff_ne, hNe]\n"
        "      simp only [hBne, ↓reduceIte] at hReq\n"
        "      obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hReq\n"
        "      exact (by have := Result.ok_injective hErr; cases this)\n"
        "    subst hShEq\n"
        "    obtain ⟨hGe4, hDisp⟩ := dispatch_tail_ok hOk\n"
        "    exact ⟨fun _ => ⟨sh, hSh, hTh⟩, hGe4, hDisp⟩"
    )
    text = once(text, old_complete, new_complete, "Dispatch process_instruction_complete_dispatch")
    return text


def port_outer(text: str) -> str:
    old = (
        "theorem deposit_calls\n"
        "    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ())) :\n"
        "    ∃ inputs native start expected plan updated adjusted page len mode,\n"
        "      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧\n"
        "      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "      plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "      settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧\n"
        "      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) := by\n"
        "  unfold process_pair_forest_deposit_w24 at h\n"
        "  takeCall h r load\n"
        "  cases r with\n"
        "  | Err => cases Result.ok_injective h\n"
        "  | Ok inputs =>\n"
        "    takeCall h lane hl\n"
        "    takeCall h page hp\n"
        "    takeCall h native hn\n"
        "    takeCall h r1 hm\n"
        "    cases r1 with\n"
        "    | Err => cases Result.ok_injective h\n"
        "    | Ok v =>\n"
        "      obtain ⟨mode, start, expected⟩ := v\n"
        "      takeCall h r2 plan\n"
        "      cases r2 with\n"
        "      | Err => cases Result.ok_injective h\n"
        "      | Ok pl =>\n"
        "        takePair h r3 prep\n"
        "        cases r3 with\n"
        "        | Err => cases Result.ok_injective h\n"
        "        | Ok v =>\n"
        "          obtain ⟨idx, len, updated⟩ := v\n"
        "          takeCall h r4 adj\n"
        "          cases r4 with\n"
        "          | Err => cases Result.ok_injective h\n"
        "          | Ok adjusted =>\n"
        "            takePair h r5 settle\n"
        "            cases r5 with\n"
        "            | Err => cases Result.ok_injective h\n"
        "            | Ok u =>\n"
        "              cases u\n"
        "              takeCall h r6 write\n"
        "              refine ⟨_, _, _, _, _, _, _, idx, len, mode, load, hn, plan, adj, settle, ?_⟩\n"
        "              finishPair h write"
    )
    new = (
        "theorem deposit_calls\n"
        "    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ())) :\n"
        "    ∃ coreAcc lim master inputs native start expected plan updated adjusted page len mode,\n"
        "      Slice.len a ≠ 0#usize ∧\n"
        "      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a\n"
        "        { start := 0#usize, «end» := Std.Usize.wrapping_sub (Slice.len a) 1#usize } = .ok coreAcc ∧\n"
        "      Slice.index_usize a (Std.Usize.wrapping_sub (Slice.len a) 1#usize) = .ok lim ∧\n"
        "      load_deposit_inputs_24 p coreAcc ix = .ok (.Ok inputs) ∧\n"
        "      Slice.index_usize coreAcc 0#usize = .ok master ∧\n"
        "      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "      plan_deposit_transfer_24 p coreAcc inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "      enforce_deposit_limits_24 p master.key lim plan rent = .ok (.Ok ()) ∧\n"
        "      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "      settle_deposit_transfer_24 rt p () coreAcc start adjusted = .ok (.Ok (), ()) ∧\n"
        "      write_deposit_accounts_24 coreAcc page len mode inputs = .ok (.Ok ()) := by\n"
        "  unfold process_pair_forest_deposit_w24 at h\n"
        "  dsimp only at h\n"
        "  split_ifs at h with hz\n"
        "  · cases Result.ok_injective h\n"
        "  · takeCall h i hi\n"
        "    have hiEq : i = Std.Usize.wrapping_sub (Slice.len a) 1#usize := (Result.ok_injective hi).symm\n"
        "    subst hiEq\n"
        "    takeCall h core_acc hcore\n"
        "    takeCall h i1 hi1\n"
        "    have hi1Eq : i1 = Std.Usize.wrapping_sub (Slice.len a) 1#usize := (Result.ok_injective hi1).symm\n"
        "    subst hi1Eq\n"
        "    takeCall h lim hlim\n"
        "    unfold process_pair_forest_deposit_limited_w24 at h\n"
        "    takeCall h r load\n"
        "    cases r with\n"
        "    | Err => cases Result.ok_injective h\n"
        "    | Ok inputs =>\n"
        "      takeCall h lane hl\n"
        "      takeCall h page hp\n"
        "      takeCall h native hn\n"
        "      takeCall h r1 hm\n"
        "      cases r1 with\n"
        "      | Err => cases Result.ok_injective h\n"
        "      | Ok v =>\n"
        "        obtain ⟨mode, start, expected⟩ := v\n"
        "        takeCall h r2 plan\n"
        "        cases r2 with\n"
        "        | Err => cases Result.ok_injective h\n"
        "        | Ok pl =>\n"
        "          takeCall h master hm0\n"
        "          takeCall h rLim hEnf\n"
        "          cases rLim with\n"
        "          | Err => cases Result.ok_injective h\n"
        "          | Ok uLim =>\n"
        "            cases uLim\n"
        "            takePair h r3 prep\n"
        "            cases r3 with\n"
        "            | Err => cases Result.ok_injective h\n"
        "            | Ok v =>\n"
        "              obtain ⟨idx, len, updated⟩ := v\n"
        "              takeCall h r4 adj\n"
        "              cases r4 with\n"
        "              | Err => cases Result.ok_injective h\n"
        "              | Ok adjusted =>\n"
        "                takePair h r5 settle\n"
        "                cases r5 with\n"
        "                | Err => cases Result.ok_injective h\n"
        "                | Ok u =>\n"
        "                  cases u\n"
        "                  takeCall h r6 write\n"
        "                  refine ⟨core_acc, lim, master, inputs, native, start, expected, pl, updated,\n"
        "                    adjusted, idx, len, mode, hz, hcore, hlim, load, hm0, hn, plan, hEnf, adj, settle, ?_⟩\n"
        "                  finishPair h write"
    )
    return once(text, old, new, "Outer deposit_calls")


def port_calls(text: str) -> str:
    old = (
        "theorem deposit_calls_exact {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}\n"
        "    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ())) :\n"
        "    ∃ inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧\n"
        "      Slice.index_usize a 1#usize = .ok laneAcc ∧\n"
        "      Slice.index_usize a 2#usize = .ok curPage ∧\n"
        "      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "      select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "        .ok (.Ok (mode, start, expected)) ∧\n"
        "      plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "      prepare_deposit_writable_page_24 rt p a laneAcc curPage mode native start rent () =\n"
        "        .ok (.Ok (page, len, updated), ()) ∧\n"
        "      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "      settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧\n"
        "      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) := by\n"
        "  unfold process_pair_forest_deposit_w24 at h\n"
        "  takeCall h r load\n"
        "  cases r with\n"
        "  | Err => cases Result.ok_injective h\n"
        "  | Ok inputs =>\n"
        "    takeCall h laneAcc hl\n"
        "    takeCall h curPage hp\n"
        "    takeCall h native hn\n"
        "    takeCall h r1 hm\n"
        "    cases r1 with\n"
        "    | Err => cases Result.ok_injective h\n"
        "    | Ok v =>\n"
        "      obtain ⟨mode, start, expected⟩ := v\n"
        "      takeCall h r2 plan\n"
        "      cases r2 with\n"
        "      | Err => cases Result.ok_injective h\n"
        "      | Ok pl =>\n"
        "        takePair h r3 prep\n"
        "        cases r3 with\n"
        "        | Err => cases Result.ok_injective h\n"
        "        | Ok v =>\n"
        "          obtain ⟨page, len, updated⟩ := v\n"
        "          takeCall h r4 adj\n"
        "          cases r4 with\n"
        "          | Err => cases Result.ok_injective h\n"
        "          | Ok adjusted =>\n"
        "            takePair h r5 settle\n"
        "            cases r5 with\n"
        "            | Err => cases Result.ok_injective h\n"
        "            | Ok u =>\n"
        "              cases u\n"
        "              takeCall h r6 write\n"
        "              refine ⟨inputs, laneAcc, curPage, native, mode, start, expected, pl, page, len,\n"
        "                updated, adjusted, load, hl, hp, hn, hm, plan, prep, adj, settle, ?_⟩\n"
        "              finishPair h write"
    )
    new = (
        "theorem deposit_calls_exact {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}\n"
        "    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ())) :\n"
        "    ∃ coreAcc lim master inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "      Slice.len a ≠ 0#usize ∧\n"
        "      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a\n"
        "        { start := 0#usize, «end» := Std.Usize.wrapping_sub (Slice.len a) 1#usize } = .ok coreAcc ∧\n"
        "      Slice.index_usize a (Std.Usize.wrapping_sub (Slice.len a) 1#usize) = .ok lim ∧\n"
        "      load_deposit_inputs_24 p coreAcc ix = .ok (.Ok inputs) ∧\n"
        "      Slice.index_usize coreAcc 0#usize = .ok master ∧\n"
        "      Slice.index_usize coreAcc 1#usize = .ok laneAcc ∧\n"
        "      Slice.index_usize coreAcc 2#usize = .ok curPage ∧\n"
        "      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "      select_deposit_page_mode_24 p coreAcc laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "        .ok (.Ok (mode, start, expected)) ∧\n"
        "      plan_deposit_transfer_24 p coreAcc inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "      enforce_deposit_limits_24 p master.key lim plan rent = .ok (.Ok ()) ∧\n"
        "      prepare_deposit_writable_page_24 rt p coreAcc laneAcc curPage mode native start rent () =\n"
        "        .ok (.Ok (page, len, updated), ()) ∧\n"
        "      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "      settle_deposit_transfer_24 rt p () coreAcc start adjusted = .ok (.Ok (), ()) ∧\n"
        "      write_deposit_accounts_24 coreAcc page len mode inputs = .ok (.Ok ()) := by\n"
        "  unfold process_pair_forest_deposit_w24 at h\n"
        "  dsimp only at h\n"
        "  split_ifs at h with hz\n"
        "  · cases Result.ok_injective h\n"
        "  · takeCall h i hi\n"
        "    have hiEq : i = Std.Usize.wrapping_sub (Slice.len a) 1#usize := (Result.ok_injective hi).symm\n"
        "    subst hiEq\n"
        "    takeCall h core_acc hcore\n"
        "    takeCall h i1 hi1\n"
        "    have hi1Eq : i1 = Std.Usize.wrapping_sub (Slice.len a) 1#usize := (Result.ok_injective hi1).symm\n"
        "    subst hi1Eq\n"
        "    takeCall h lim hlim\n"
        "    unfold process_pair_forest_deposit_limited_w24 at h\n"
        "    takeCall h r load\n"
        "    cases r with\n"
        "    | Err => cases Result.ok_injective h\n"
        "    | Ok inputs =>\n"
        "      takeCall h laneAcc hl\n"
        "      takeCall h curPage hp\n"
        "      takeCall h native hn\n"
        "      takeCall h r1 hm\n"
        "      cases r1 with\n"
        "      | Err => cases Result.ok_injective h\n"
        "      | Ok v =>\n"
        "        obtain ⟨mode, start, expected⟩ := v\n"
        "        takeCall h r2 plan\n"
        "        cases r2 with\n"
        "        | Err => cases Result.ok_injective h\n"
        "        | Ok pl =>\n"
        "          takeCall h master hm0\n"
        "          takeCall h rLim hEnf\n"
        "          cases rLim with\n"
        "          | Err => cases Result.ok_injective h\n"
        "          | Ok uLim =>\n"
        "            cases uLim\n"
        "            takePair h r3 prep\n"
        "            cases r3 with\n"
        "            | Err => cases Result.ok_injective h\n"
        "            | Ok v =>\n"
        "              obtain ⟨page, len, updated⟩ := v\n"
        "              takeCall h r4 adj\n"
        "              cases r4 with\n"
        "              | Err => cases Result.ok_injective h\n"
        "              | Ok adjusted =>\n"
        "                takePair h r5 settle\n"
        "                cases r5 with\n"
        "                | Err => cases Result.ok_injective h\n"
        "                | Ok u =>\n"
        "                  cases u\n"
        "                  takeCall h r6 write\n"
        "                  refine ⟨core_acc, lim, master, inputs, laneAcc, curPage, native, mode, start,\n"
        "                    expected, pl, page, len, updated, adjusted, hz, hcore, hlim, load, hm0, hl, hp,\n"
        "                    hn, hm, plan, hEnf, prep, adj, settle, ?_⟩\n"
        "                  finishPair h write\n"
        "\n"
        "/-- Exact call extraction for `AS2L` (`deposit_limits.process_set_deposit_limits_w24`): exposes\n"
        "instruction decode, 5-account uniqueness, master & upgrade-authority authentication, limits PDA\n"
        "planning, optional System PDA creation (with `authority` as payer), and the single 64-byte\n"
        "`write_account_data_v1` call targeting `limits = a[1]`. -/\n"
        "theorem setLimits_calls_exact {p : PK} {a : Slice AI} {ix : Slice U8}\n"
        "    (h : deposit_limits.process_set_deposit_limits_w24 rt p a ix () = .ok (.Ok (), ())) :\n"
        "    ∃ paused md mt master limits authority programdata system expected bump create masterBytes image,\n"
        "      deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧\n"
        "      Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧\n"
        "      processor.require_unique_accounts a = .ok (.Ok ()) ∧\n"
        "      Slice.index_usize a 0#usize = .ok master ∧\n"
        "      Slice.index_usize a 1#usize = .ok limits ∧\n"
        "      Slice.index_usize a 2#usize = .ok authority ∧\n"
        "      Slice.index_usize a 3#usize = .ok programdata ∧\n"
        "      Slice.index_usize a 4#usize = .ok system ∧\n"
        "      deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧\n"
        "      deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧\n"
        "      deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧\n"
        "      deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧\n"
        "      solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧\n"
        "      deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧\n"
        "      (create = true →\n"
        "        processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧\n"
        "        ∃ sMaster seeds created,\n"
        "          solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧\n"
        "          seeds = Array.to_slice (Array.make 3#usize\n"
        "            [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,\n"
        "             Array.to_slice (Array.make 1#usize [bump])]) ∧\n"
        "          processor.create_or_allocate_pda_copy_v1 rt () authority limits system\n"
        "            deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧\n"
        "      account_write.write_account_data_v1 limits 0#usize\n"
        "        deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) := by\n"
        "  unfold deposit_limits.process_set_deposit_limits_w24 at h\n"
        "  takeCall h rDec hDec\n"
        "  cases rDec with\n"
        "  | Err => cases Result.ok_injective h\n"
        "  | Ok v =>\n"
        "    obtain ⟨paused, md, mt⟩ := v\n"
        "    dsimp only at h\n"
        "    split_ifs at h with hNe hLt\n"
        "    · cases Result.ok_injective h\n"
        "    · cases Result.ok_injective h\n"
        "    · have hLen : Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT := by\n"
        "        simpa only [bne_iff_ne, decide_eq_true_eq, not_not] using hNe\n"
        "      takeTry h uUniq hUniq\n"
        "      cases uUniq\n"
        "      takeCall h master h0\n"
        "      takeCall h limits h1\n"
        "      takeCall h authority h2\n"
        "      takeCall h programdata h3\n"
        "      takeCall h system h4\n"
        "      takeTry h uM hAuthM\n"
        "      cases uM\n"
        "      takeTry h uA hAuthA\n"
        "      cases uA\n"
        "      takeCall h eb hPda\n"
        "      obtain ⟨expected, bump⟩ := eb\n"
        "      takeTry h create hPlan\n"
        "      takeCall h masterBytes hMb\n"
        "      takeCall h image hImg\n"
        "      cases create with\n"
        "      | true =>\n"
        "        simp only [↓reduceIte] at h\n"
        "        takeTry h uP hPayer\n"
        "        cases uP\n"
        "        takeCall h sMaster hSM\n"
        "        takeCall h sBump hSB\n"
        "        have hSB' : sBump = Array.to_slice (Array.make 1#usize [bump]) := (Result.ok_injective hSB).symm\n"
        "        subst hSB'\n"
        "        takeCall h seeds hSeeds\n"
        "        have hSeeds' : seeds = Array.to_slice (Array.make 3#usize\n"
        "            [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,\n"
        "             Array.to_slice (Array.make 1#usize [bump])]) := (Result.ok_injective hSeeds).symm\n"
        "        subst hSeeds'\n"
        "        takePair h rCr hCr\n"
        "        takeCall h cf5 hcf5\n"
        "        cases rCr with\n"
        "        | Err e =>\n"
        "          rw [try_branch_err] at hcf5\n"
        "          have hcf5' : cf5 = .Break (.Err e) := (Result.ok_injective hcf5).symm\n"
        "          subst hcf5'\n"
        "          takeCall h z hz\n"
        "          exact False.elim (from_residual_err_ne_ok _ e () (by finishPair h hz))\n"
        "        | Ok created =>\n"
        "          rw [try_branch_ok] at hcf5\n"
        "          have hcf5' : cf5 = .Continue created := (Result.ok_injective hcf5).symm\n"
        "          subst hcf5'\n"
        "          takeCall h bOwn hbOwn\n"
        "          cases bOwn with\n"
        "          | true =>\n"
        "            simp only [↓reduceIte] at h\n"
        "            takeCall h pe1 hpe1\n"
        "            cases Result.ok_injective h\n"
        "          | false =>\n"
        "            simp only [Bool.false_eq_true, ↓reduceIte] at h\n"
        "            split_ifs at h\n"
        "            · takeCall h pe2 hpe2\n"
        "              cases Result.ok_injective h\n"
        "            · takeCall h sImg hSImg\n"
        "              have hSImg' : sImg = Array.to_slice image := (Result.ok_injective hSImg).symm\n"
        "              subst hSImg'\n"
        "              takeCall h rWr hWr\n"
        "              have hWrOk : account_write.write_account_data_v1 limits 0#usize\n"
        "                  deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) =\n"
        "                  .ok (.Ok ()) := by finishPair h hWr\n"
        "              exact ⟨paused, md, mt, master, limits, authority, programdata, system, expected, bump,\n"
        "                true, masterBytes, image, hDec, hLen, hUniq, h0, h1, h2, h3, h4, hAuthM, hAuthA,\n"
        "                hPda, hPlan, hMb, hImg, fun _ => ⟨hPayer, sMaster, _, created, hSM, rfl, hCr⟩, hWrOk⟩\n"
        "      | false =>\n"
        "        simp only [Bool.false_eq_true, ↓reduceIte] at h\n"
        "        takeCall h sImg hSImg\n"
        "        have hSImg' : sImg = Array.to_slice image := (Result.ok_injective hSImg).symm\n"
        "        subst hSImg'\n"
        "        takeCall h rWr hWr\n"
        "        have hWrOk : account_write.write_account_data_v1 limits 0#usize\n"
        "            deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) =\n"
        "            .ok (.Ok ()) := by finishPair h hWr\n"
        "        exact ⟨paused, md, mt, master, limits, authority, programdata, system, expected, bump,\n"
        "          false, masterBytes, image, hDec, hLen, hUniq, h0, h1, h2, h3, h4, hAuthM, hAuthA,\n"
        "          hPda, hPlan, hMb, hImg, fun hF => Bool.noConfusion hF, hWrOk⟩"
    )
    text = once(text, old, new, "Calls deposit_calls_exact + setLimits_calls_exact")
    text = once(
        text,
        "#print axioms terminal_calls_exact",
        "#print axioms terminal_calls_exact\n#print axioms setLimits_calls_exact",
        "Calls print axioms",
    )
    return text


def port_effects(text: str) -> str:
    return once(
        text,
        "  | spend (q : Query)\n",
        "  | spend (q : Query)\n  | setLimits\n",
        "Effects Event.setLimits",
    )


def port_links(text: str) -> str:
    old = (
        "def depositLink (p : PK) (v : Vault) (pre post : State)\n"
        "    (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=\n"
        "    ∀ inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "      load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧\n"
        "      Slice.index_usize a 1#usize = .ok laneAcc ∧\n"
        "      Slice.index_usize a 2#usize = .ok curPage ∧\n"
        "      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "      select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "        .ok (.Ok (mode, start, expected)) ∧\n"
        "      plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "      prepare_deposit_writable_page_24 rt p a laneAcc curPage mode native start rent () =\n"
        "        .ok (.Ok (page, len, updated), ()) ∧\n"
        "      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "      settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧\n"
        "      write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) →\n"
        "      e = .deposit (credits inputs.amount adjusted) ∧\n"
        "      ∃ prep settled, AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "        AtomPoolOwnerWriteRow24 p prep settled ∧ DepositLink p v pre settled a start adjusted ∧\n"
        "        DepositWritesAt v a inputs mode page settled post"
    )
    new = (
        "def depositLink (p : PK) (v : Vault) (pre post : State)\n"
        "    (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=\n"
        "    ∀ coreAcc lim master inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "      Slice.len a ≠ 0#usize ∧\n"
        "      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a\n"
        "        { start := 0#usize, «end» := Std.Usize.wrapping_sub (Slice.len a) 1#usize } = .ok coreAcc ∧\n"
        "      Slice.index_usize a (Std.Usize.wrapping_sub (Slice.len a) 1#usize) = .ok lim ∧\n"
        "      load_deposit_inputs_24 p coreAcc ix = .ok (.Ok inputs) ∧\n"
        "      Slice.index_usize coreAcc 0#usize = .ok master ∧\n"
        "      Slice.index_usize coreAcc 1#usize = .ok laneAcc ∧\n"
        "      Slice.index_usize coreAcc 2#usize = .ok curPage ∧\n"
        "      vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "      select_deposit_page_mode_24 p coreAcc laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "        .ok (.Ok (mode, start, expected)) ∧\n"
        "      plan_deposit_transfer_24 p coreAcc inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "      enforce_deposit_limits_24 p master.key lim plan rent = .ok (.Ok ()) ∧\n"
        "      prepare_deposit_writable_page_24 rt p coreAcc laneAcc curPage mode native start rent () =\n"
        "        .ok (.Ok (page, len, updated), ()) ∧\n"
        "      adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "      settle_deposit_transfer_24 rt p () coreAcc start adjusted = .ok (.Ok (), ()) ∧\n"
        "      write_deposit_accounts_24 coreAcc page len mode inputs = .ok (.Ok ()) →\n"
        "      e = .deposit (credits inputs.amount adjusted) ∧\n"
        "      ∃ prep settled, AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "        AtomPoolOwnerWriteRow24 p prep settled ∧ DepositLink p v pre settled coreAcc start adjusted ∧\n"
        "        DepositWritesAt v coreAcc inputs mode page settled post\n"
        "\n"
        "/-- `AS2L` (set deposit limits) account-state link using the exact same `AtomPoolOwnerWriteRow24`\n"
        "+ `WriteAccountDataEffect24` model as `checkpointLink` and `depositLink`: optional System PDA\n"
        "creation leaves every Pool-owned account and the vault intact (`pre → prep`), and the single\n"
        "64-byte `ASDL` write targets `limits = a[1]` (`prep → post`, disjoint from the vault). -/\n"
        "def setLimitsLink (p : PK) (v : Vault) (pre post : State)\n"
        "    (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=\n"
        "    ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,\n"
        "      deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧\n"
        "      Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧\n"
        "      processor.require_unique_accounts a = .ok (.Ok ()) ∧\n"
        "      Slice.index_usize a 0#usize = .ok master ∧\n"
        "      Slice.index_usize a 1#usize = .ok limits ∧\n"
        "      Slice.index_usize a 2#usize = .ok authority ∧\n"
        "      Slice.index_usize a 3#usize = .ok programdata ∧\n"
        "      Slice.index_usize a 4#usize = .ok system ∧\n"
        "      deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧\n"
        "      deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧\n"
        "      deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧\n"
        "      deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧\n"
        "      solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧\n"
        "      deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧\n"
        "      (create = true →\n"
        "        processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧\n"
        "        ∃ sMaster seeds created,\n"
        "          solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧\n"
        "          seeds = Array.to_slice (Array.make 3#usize\n"
        "            [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,\n"
        "             Array.to_slice (Array.make 1#usize [bump])]) ∧\n"
        "          processor.create_or_allocate_pda_copy_v1 rt () authority limits system\n"
        "            deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧\n"
        "      account_write.write_account_data_v1 limits 0#usize\n"
        "        deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →\n"
        "      e = .setLimits ∧ v.key ≠ limits.key ∧\n"
        "      ∃ prep, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧\n"
        "        WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)"
    )
    return once(text, old, new, "Links depositLink + setLimitsLink")


def port_processor(text: str) -> str:
    text = once(
        text,
        "    | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "        terminalW24Link p v s t a ix r e\n"
        "    | _ => False",
        "    | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "        terminalW24Link p v s t a ix r e\n"
        "    | .as2l => setLimitsLink p v s t a ix e\n"
        "    | _ => False",
        "Processor processAtW24",
    )
    text = once(
        text,
        "    | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "        terminalLink p v s t a ix r e\n"
        "    | _ => False",
        "    | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "        terminalLink p v s t a ix r e\n"
        "    | .as2l => setLimitsLink p v s t a ix e\n"
        "    | _ => False",
        "Processor processAt",
    )
    text = once(
        text,
        "theorem deposit_effect\n"
        "    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)\n"
        "    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ()))\n"
        "    (eff : depositLink p v s t a ix rent e) : LocalW24 p v s t e := by\n"
        "  obtain ⟨inp,l,c,native,mode,i,expected,plan,page,len,upd,adj,calls⟩ := deposit_calls_exact h\n"
        "  obtain ⟨rfl,prep,settled,hp,hs,read,write⟩ := eff _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "  obtain ⟨_,_,_,_,_,pl,_,ad,st,wr⟩ := calls",
        "theorem deposit_effect\n"
        "    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)\n"
        "    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ()))\n"
        "    (eff : depositLink p v s t a ix rent e) : LocalW24 p v s t e := by\n"
        "  obtain ⟨core,lim,m0,inp,l,c,native,mode,i,expected,plan,page,len,upd,adj,calls⟩ := deposit_calls_exact h\n"
        "  obtain ⟨rfl,prep,settled,hp,hs,read,write⟩ := eff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "  obtain ⟨_,_,_,_,_,_,_,_,_,pl,_,_,ad,st,wr⟩ := calls",
        "Processor deposit_effect",
    )
    text = once(
        text,
        "theorem checkpoint_effect",
        "theorem setLimits_effect\n"
        "    (h : deposit_limits.process_set_deposit_limits_w24 rt p a ix () = .ok (.Ok (), ()))\n"
        "    (eff : setLimitsLink p v s t a ix e) : LocalW24 p v s t e := by\n"
        "  obtain ⟨paused,md,mt,master,limits,auth,pd,sysAI,exp,bump,cr,mb,img,calls⟩ := setLimits_calls_exact h\n"
        "  obtain ⟨rfl,kl,prep,atom,same,lw⟩ := eff _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "  refine ⟨?_,fun k hk => write_gt48_preserves_markerOccupied (by decide) lw\n"
        "    (markerOccupied_preserved_nonPool atom hk),by simp [queries]⟩\n"
        "  change cash v t = cash v s\n"
        "  rw [write_frame lw kl, cash, cash, same]\n"
        "\n"
        "theorem checkpoint_effect",
        "Processor setLimits_effect",
    )
    text = once(
        text,
        "  case asq2 =>\n"
        "    obtain ⟨clk,r,⟨⟩,_,hr,h⟩ := route\n"
        "    exact spend_effect_w24 sdk top entry h (link r hr)",
        "  case asq2 =>\n"
        "    obtain ⟨clk,r,⟨⟩,_,hr,h⟩ := route\n"
        "    exact spend_effect_w24 sdk top entry h (link r hr)\n"
        "  case as2l =>\n"
        "    obtain ⟨⟨⟩,h⟩ := route\n"
        "    exact setLimits_effect h link",
        "Processor processAtW24_sound",
    )
    return text


def port_runtime_links(text: str) -> str:
    # 1. native_processAtW24_preserves_owner: update as2d and add as2l
    text = once(
        text,
        "  case as2d =>\n"
        "    obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "    obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "      deposit_calls_exact h\n"
        "    obtain ⟨_, prep, settled, hp, hs, _, write⟩ :=\n"
        "      link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "    obtain ⟨_, _, _, _, _, _, _, _, _, wr⟩ := calls",
        "  case as2d =>\n"
        "    obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "    obtain ⟨core, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "      deposit_calls_exact h\n"
        "    obtain ⟨_, prep, settled, hp, hs, _, write⟩ :=\n"
        "      link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, wr⟩ := calls",
        "RuntimeLinks native_processAtW24_preserves_owner as2d",
    )
    text = once(
        text,
        "    exact write_preserves_owner mw km (page_write_preserves_owner pw kp (write_preserves_owner lw kl hOs))\n",
        "    exact write_preserves_owner mw km (page_write_preserves_owner pw kp (write_preserves_owner lw kl hOs))\n"
        "  case as2l =>\n"
        "    obtain ⟨⟨⟩, h⟩ := route\n"
        "    obtain ⟨paused, md, mt, master, limits, auth, pd, sysAI, exp, bump, cr, mb, img, calls⟩ :=\n"
        "      setLimits_calls_exact h\n"
        "    obtain ⟨_, kl, prep, atom, _, lw⟩ := link _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "    have hOp : (prep vaultKey).copied_owner = p := (atom vaultKey hOwn).1\n"
        "    exact write_preserves_owner lw kl hOp\n",
        "RuntimeLinks native_processAtW24_preserves_owner as2l",
    )

    # 2. NativeDepositLink24 + NativeSetLimitsLink24
    old_nat_dep = (
        "def NativeDepositLink24 (p : PK) (v : Vault)\n"
        "    (pre post : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=\n"
        "  ∀ inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "    load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧\n"
        "    Slice.index_usize a 1#usize = .ok laneAcc ∧\n"
        "    Slice.index_usize a 2#usize = .ok curPage ∧\n"
        "    vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "    select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "      .ok (.Ok (mode, start, expected)) ∧\n"
        "    plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "    prepare_deposit_writable_page_24 rt p a laneAcc curPage mode native start rent () =\n"
        "      .ok (.Ok (page, len, updated), ()) ∧\n"
        "    adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "    settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧\n"
        "    write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) →\n"
        "    e = .deposit (credits inputs.amount adjusted) ∧\n"
        "    ∃ prep settled,\n"
        "      AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧\n"
        "      AtomPoolOwnerWriteRow24 p prep settled ∧\n"
        "      NonPoolNoPoolOwnedForgeRow24 p prep settled ∧\n"
        "      DepositLink p v pre settled a start adjusted ∧\n"
        "      DepositWritesAt v a inputs mode page settled post"
    )
    new_nat_dep = (
        "def NativeDepositLink24 (p : PK) (v : Vault)\n"
        "    (pre post : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=\n"
        "  ∀ coreAcc lim master inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "    Slice.len a ≠ 0#usize ∧\n"
        "    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a\n"
        "      { start := 0#usize, «end» := Std.Usize.wrapping_sub (Slice.len a) 1#usize } = .ok coreAcc ∧\n"
        "    Slice.index_usize a (Std.Usize.wrapping_sub (Slice.len a) 1#usize) = .ok lim ∧\n"
        "    load_deposit_inputs_24 p coreAcc ix = .ok (.Ok inputs) ∧\n"
        "    Slice.index_usize coreAcc 0#usize = .ok master ∧\n"
        "    Slice.index_usize coreAcc 1#usize = .ok laneAcc ∧\n"
        "    Slice.index_usize coreAcc 2#usize = .ok curPage ∧\n"
        "    vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "    select_deposit_page_mode_24 p coreAcc laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "      .ok (.Ok (mode, start, expected)) ∧\n"
        "    plan_deposit_transfer_24 p coreAcc inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "    enforce_deposit_limits_24 p master.key lim plan rent = .ok (.Ok ()) ∧\n"
        "    prepare_deposit_writable_page_24 rt p coreAcc laneAcc curPage mode native start rent () =\n"
        "      .ok (.Ok (page, len, updated), ()) ∧\n"
        "    adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "    settle_deposit_transfer_24 rt p () coreAcc start adjusted = .ok (.Ok (), ()) ∧\n"
        "    write_deposit_accounts_24 coreAcc page len mode inputs = .ok (.Ok ()) →\n"
        "    e = .deposit (credits inputs.amount adjusted) ∧\n"
        "    ∃ prep settled,\n"
        "      AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧\n"
        "      AtomPoolOwnerWriteRow24 p prep settled ∧\n"
        "      NonPoolNoPoolOwnedForgeRow24 p prep settled ∧\n"
        "      DepositLink p v pre settled coreAcc start adjusted ∧\n"
        "      DepositWritesAt v coreAcc inputs mode page settled post\n"
        "\n"
        "/-- Adopted native SOL `AS2L` physical link: identical to `setLimitsLink` plus the 23 Dec\n"
        "adopted `NonPoolNoPoolOwnedForgeRow24` on the optional System PDA creation CPI `pre → prep`. -/\n"
        "def NativeSetLimitsLink24 (p : PK) (v : Vault)\n"
        "    (pre post : State) (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=\n"
        "  ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,\n"
        "    deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧\n"
        "    Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧\n"
        "    processor.require_unique_accounts a = .ok (.Ok ()) ∧\n"
        "    Slice.index_usize a 0#usize = .ok master ∧\n"
        "    Slice.index_usize a 1#usize = .ok limits ∧\n"
        "    Slice.index_usize a 2#usize = .ok authority ∧\n"
        "    Slice.index_usize a 3#usize = .ok programdata ∧\n"
        "    Slice.index_usize a 4#usize = .ok system ∧\n"
        "    deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧\n"
        "    deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧\n"
        "    deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧\n"
        "    deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧\n"
        "    solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧\n"
        "    deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧\n"
        "    (create = true →\n"
        "      processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧\n"
        "      ∃ sMaster seeds created,\n"
        "        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧\n"
        "        seeds = Array.to_slice (Array.make 3#usize\n"
        "          [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,\n"
        "           Array.to_slice (Array.make 1#usize [bump])]) ∧\n"
        "        processor.create_or_allocate_pda_copy_v1 rt () authority limits system\n"
        "          deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧\n"
        "    account_write.write_account_data_v1 limits 0#usize\n"
        "      deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →\n"
        "    e = .setLimits ∧ v.key ≠ limits.key ∧\n"
        "    ∃ prep,\n"
        "      AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧\n"
        "      prep v.key = pre v.key ∧\n"
        "      WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)"
    )
    text = once(text, old_nat_dep, new_nat_dep, "RuntimeLinks NativeDepositLink24 + NativeSetLimitsLink24")

    # 3. SplDepositLink24 + SplSetLimitsLink24
    old_spl_dep = (
        "def SplDepositLink24 (p token sys incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)\n"
        "    (pre post : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=\n"
        "  ∀ inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "    load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧\n"
        "    Slice.index_usize a 1#usize = .ok laneAcc ∧\n"
        "    Slice.index_usize a 2#usize = .ok curPage ∧\n"
        "    vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "    select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "      .ok (.Ok (mode, start, expected)) ∧\n"
        "    plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "    prepare_deposit_writable_page_24 rt p a laneAcc curPage mode native start rent () =\n"
        "      .ok (.Ok (page, len, updated), ()) ∧\n"
        "    adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "    settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧\n"
        "    write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) →\n"
        "    e = .deposit (credits inputs.amount adjusted) ∧\n"
        "    ∃ prep settled,\n"
        "      (match mode with\n"
        "       | .SamePage _ => prep = pre\n"
        "       | _ => AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "              NonPoolNoPoolOwnedForgeRow24 p pre prep ∧\n"
        "              SplR2_TokenCpiOwnerWrite24 p token sys pre prep) ∧\n"
        "      (match adjusted with\n"
        "       | .Native _ => False\n"
        "       | .Spl splPlan =>\n"
        "           ∃ infosSpl,\n"
        "             DepositSplCpiCall24 a start splPlan infosSpl ∧\n"
        "             AtomPoolOwnerWriteRow24 p prep settled ∧\n"
        "             NonPoolNoPoolOwnedForgeRow24 p prep settled ∧\n"
        "             SplR5_RootPdaNonSigner24 p token sys incinerator sv infosSpl ∧\n"
        "             SplR3_TokenProgramPoolCpi24 p token sys sv initial false infosSpl prep settled ∧\n"
        "             NonPoolSplMintDecimalsRow24 token sv prep settled) ∧\n"
        "      DepositLink p ⟨sv.vaultKey, false⟩ pre settled a start adjusted ∧\n"
        "      DepositWritesAt ⟨sv.vaultKey, false⟩ a inputs mode page settled post"
    )
    new_spl_dep = (
        "def SplDepositLink24 (p token sys incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)\n"
        "    (pre post : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=\n"
        "  ∀ coreAcc lim master inputs laneAcc curPage native mode start expected plan page len updated adjusted,\n"
        "    Slice.len a ≠ 0#usize ∧\n"
        "    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a\n"
        "      { start := 0#usize, «end» := Std.Usize.wrapping_sub (Slice.len a) 1#usize } = .ok coreAcc ∧\n"
        "    Slice.index_usize a (Std.Usize.wrapping_sub (Slice.len a) 1#usize) = .ok lim ∧\n"
        "    load_deposit_inputs_24 p coreAcc ix = .ok (.Ok inputs) ∧\n"
        "    Slice.index_usize coreAcc 0#usize = .ok master ∧\n"
        "    Slice.index_usize coreAcc 1#usize = .ok laneAcc ∧\n"
        "    Slice.index_usize coreAcc 2#usize = .ok curPage ∧\n"
        "    vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧\n"
        "    select_deposit_page_mode_24 p coreAcc laneAcc curPage inputs.lane inputs.next_seq native =\n"
        "      .ok (.Ok (mode, start, expected)) ∧\n"
        "    plan_deposit_transfer_24 p coreAcc inputs start expected native rent = .ok (.Ok plan) ∧\n"
        "    enforce_deposit_limits_24 p master.key lim plan rent = .ok (.Ok ()) ∧\n"
        "    prepare_deposit_writable_page_24 rt p coreAcc laneAcc curPage mode native start rent () =\n"
        "      .ok (.Ok (page, len, updated), ()) ∧\n"
        "    adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧\n"
        "    settle_deposit_transfer_24 rt p () coreAcc start adjusted = .ok (.Ok (), ()) ∧\n"
        "    write_deposit_accounts_24 coreAcc page len mode inputs = .ok (.Ok ()) →\n"
        "    e = .deposit (credits inputs.amount adjusted) ∧\n"
        "    ∃ prep settled,\n"
        "      (match mode with\n"
        "       | .SamePage _ => prep = pre\n"
        "       | _ => AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "              NonPoolNoPoolOwnedForgeRow24 p pre prep ∧\n"
        "              SplR2_TokenCpiOwnerWrite24 p token sys pre prep) ∧\n"
        "      (match adjusted with\n"
        "       | .Native _ => False\n"
        "       | .Spl splPlan =>\n"
        "           ∃ infosSpl,\n"
        "             DepositSplCpiCall24 coreAcc start splPlan infosSpl ∧\n"
        "             AtomPoolOwnerWriteRow24 p prep settled ∧\n"
        "             NonPoolNoPoolOwnedForgeRow24 p prep settled ∧\n"
        "             SplR5_RootPdaNonSigner24 p token sys incinerator sv infosSpl ∧\n"
        "             SplR3_TokenProgramPoolCpi24 p token sys sv initial false infosSpl prep settled ∧\n"
        "             NonPoolSplMintDecimalsRow24 token sv prep settled) ∧\n"
        "      DepositLink p ⟨sv.vaultKey, false⟩ pre settled coreAcc start adjusted ∧\n"
        "      DepositWritesAt ⟨sv.vaultKey, false⟩ coreAcc inputs mode page settled post\n"
        "\n"
        "/-- Owner-adopted legacy SPL `AS2L` physical link: governs `pre → prep` (optional limits PDA\n"
        "System CPI on `[authority, limits, system]`) by `AtomPoolOwnerWriteRow24`,\n"
        "`NonPoolNoPoolOwnedForgeRow24`, `SPL-R2`, and `UnseededWritableFrameRow24` (with `sv.vaultKey`\n"
        "non-writable), and `prep → post` by `WriteAccountDataEffect24` on `limits` (disjoint from both\n"
        "`sv.vaultKey` and `sv.mintKey`). -/\n"
        "def SplSetLimitsLink24 (p token sys : PK) (sv : SplVaultSpec24)\n"
        "    (pre post : State) (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=\n"
        "  ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,\n"
        "    deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧\n"
        "    Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧\n"
        "    processor.require_unique_accounts a = .ok (.Ok ()) ∧\n"
        "    Slice.index_usize a 0#usize = .ok master ∧\n"
        "    Slice.index_usize a 1#usize = .ok limits ∧\n"
        "    Slice.index_usize a 2#usize = .ok authority ∧\n"
        "    Slice.index_usize a 3#usize = .ok programdata ∧\n"
        "    Slice.index_usize a 4#usize = .ok system ∧\n"
        "    deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧\n"
        "    deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧\n"
        "    deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧\n"
        "    deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧\n"
        "    solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧\n"
        "    deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧\n"
        "    (create = true →\n"
        "      processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧\n"
        "      ∃ sMaster seeds created,\n"
        "        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧\n"
        "        seeds = Array.to_slice (Array.make 3#usize\n"
        "          [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,\n"
        "           Array.to_slice (Array.make 1#usize [bump])]) ∧\n"
        "        processor.create_or_allocate_pda_copy_v1 rt () authority limits system\n"
        "          deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧\n"
        "    account_write.write_account_data_v1 limits 0#usize\n"
        "      deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →\n"
        "    e = .setLimits ∧ sv.vaultKey ≠ limits.key ∧ sv.mintKey ≠ limits.key ∧\n"
        "    ∃ prep,\n"
        "      AtomPoolOwnerWriteRow24 p pre prep ∧\n"
        "      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧\n"
        "      SplR2_TokenCpiOwnerWrite24 p token sys pre prep ∧\n"
        "      (prep = pre ∨\n"
        "        ∃ limInfos,\n"
        "          limInfos.val = [authority, limits, system] ∧\n"
        "          UnseededWritableFrameRow24 limInfos pre prep ∧\n"
        "          (∀ ai ∈ limInfos.val, ai.key = sv.vaultKey → ai.is_writable = false)) ∧\n"
        "      WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)"
    )
    text = once(text, old_spl_dep, new_spl_dep, "RuntimeLinks SplDepositLink24 + SplSetLimitsLink24")

    # 4. processAtPhysicalW24: add .as2l arms
    text = once(
        text,
        "        | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "            NativeTerminalW24Link24 p ⟨vaultKey, true⟩ s t a ix r e\n"
        "        | _ => False",
        "        | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "            NativeTerminalW24Link24 p ⟨vaultKey, true⟩ s t a ix r e\n"
        "        | .as2l => NativeSetLimitsLink24 p ⟨vaultKey, true⟩ s t a ix e\n"
        "        | _ => False",
        "RuntimeLinks processAtPhysicalW24 native",
    )
    text = once(
        text,
        "        | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "            SplTerminalW24Link24 p token sys sv initial s t a ix r e\n"
        "        | _ => False",
        "        | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →\n"
        "            SplTerminalW24Link24 p token sys sv initial s t a ix r e\n"
        "        | .as2l => SplSetLimitsLink24 p token sys sv s t a ix e\n"
        "        | _ => False",
        "RuntimeLinks processAtPhysicalW24 spl",
    )

    # 5. processAtPhysicalW24_to_processAtW24: native & spl as2d/as2l
    text = once(
        text,
        "    case as2d =>\n"
        "      intro r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls\n"
        "      obtain ⟨he, prep, settled, hp, _, hs, _, dlink, dwrites⟩ :=\n"
        "        link r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls\n"
        "      exact ⟨he, prep, settled, hp, hs, dlink, dwrites⟩",
        "    case as2d =>\n"
        "      intro r hr core lim m0 inputs laneAcc curPage native mode start expected plan page len updated adjusted calls\n"
        "      obtain ⟨he, prep, settled, hp, _, hs, _, dlink, dwrites⟩ :=\n"
        "        link r hr core lim m0 inputs laneAcc curPage native mode start expected plan page len updated adjusted calls\n"
        "      exact ⟨he, prep, settled, hp, hs, dlink, dwrites⟩",
        "RuntimeLinks to_processAtW24 native as2d",
    )
    text = once(
        text,
        "      exact ⟨he, dispatchLinkW24_of_asq2VerifierCpiRow24 cpiRow, prep, mid, settled, atom, same, leg1, leg2, writes⟩\n"
        "  | spl token sys' incinerator sv initial =>",
        "      exact ⟨he, dispatchLinkW24_of_asq2VerifierCpiRow24 cpiRow, prep, mid, settled, atom, same, leg1, leg2, writes⟩\n"
        "    case as2l =>\n"
        "      intro paused md mt master limits auth pd sysAI exp bump cr mb img calls\n"
        "      obtain ⟨he, kl, prep, atom, _, same, lw⟩ := link paused md mt master limits auth pd sysAI exp bump cr mb img calls\n"
        "      exact ⟨he, kl, prep, atom, same, lw⟩\n"
        "  | spl token sys' incinerator sv initial =>",
        "RuntimeLinks to_processAtW24 native as2l",
    )
    text = once(
        text,
        "    case as2d =>\n"
        "      intro r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls\n"
        "      obtain ⟨he, prep, settled, hModePrep, hAdjSet, dlink, dwrites⟩ :=\n"
        "        link r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls",
        "    case as2d =>\n"
        "      intro r hr core lim m0 inputs laneAcc curPage native mode start expected plan page len updated adjusted calls\n"
        "      obtain ⟨he, prep, settled, hModePrep, hAdjSet, dlink, dwrites⟩ :=\n"
        "        link r hr core lim m0 inputs laneAcc curPage native mode start expected plan page len updated adjusted calls",
        "RuntimeLinks to_processAtW24 spl as2d",
    )
    text = once(
        text,
        "      exact ⟨he, dispatchLinkW24_of_asq2VerifierCpiRow24 cpiRow, prep, mid, settled, atom, same, leg1.1, leg2.1, writes⟩\n",
        "      exact ⟨he, dispatchLinkW24_of_asq2VerifierCpiRow24 cpiRow, prep, mid, settled, atom, same, leg1.1, leg2.1, writes⟩\n"
        "    case as2l =>\n"
        "      intro paused md mt master limits auth pd sysAI exp bump cr mb img calls\n"
        "      obtain ⟨he, kl, _, prep, atom, _, _, hPrepFrame, lw⟩ :=\n"
        "        link paused md mt master limits auth pd sysAI exp bump cr mb img calls\n"
        "      have same : prep sv.vaultKey = s sv.vaultKey := by\n"
        "        rcases hPrepFrame with rfl | ⟨limInfos, _, hFr, hRo⟩\n"
        "        · rfl\n"
        "        · exact hFr sv.vaultKey hRo\n"
        "      exact ⟨he, kl, prep, atom, same, lw⟩\n",
        "RuntimeLinks to_processAtW24 spl as2l",
    )

    # 6. processAtPhysicalW24_preserves_invariant: spl as2d & as2l
    text = once(
        text,
        "    case as2d =>\n"
        "      obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨_, prep, settled, hModePrep, hAdjSet, _, write⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      obtain ⟨_, _, _, _, _, _, _, _, _, wr⟩ := calls",
        "    case as2d =>\n"
        "      obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "      obtain ⟨core, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨_, prep, settled, hModePrep, hAdjSet, _, write⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, wr⟩ := calls",
        "RuntimeLinks preserves_invariant spl as2d",
    )
    text = once(
        text,
        "      exact ⟨(write_preserves_spl_shape mw km hMid).1,\n"
        "        write_preserves_mint_decimals_of_hi_gt82 mw (by decide) hMintMid⟩\n"
        "    case asq2 =>",
        "      exact ⟨(write_preserves_spl_shape mw km hMid).1,\n"
        "        write_preserves_mint_decimals_of_hi_gt82 mw (by decide) hMintMid⟩\n"
        "    case as2l =>\n"
        "      obtain ⟨⟨⟩, h⟩ := route\n"
        "      obtain ⟨paused, md, mt, master, limits, auth, pd, sysAI, exp, bump, cr, mb, img, calls⟩ :=\n"
        "        setLimits_calls_exact h\n"
        "      obtain ⟨_, kv, km, prep, _, _, hR2, _, lw⟩ := link _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      have hPrep := (spl_r2_preserves_shape_and_cash hValid hR2 hShape).1\n"
        "      have hMintPrep := spl_r2_preserves_mint_decimals hValid hR2 hMint\n"
        "      have hMintPost : SplMintDecimalsAt24 token sv initial t := by\n"
        "        have hSameMint := lw.2.2.2.2.2.2 sv.mintKey km\n"
        "        simpa [SplMintDecimalsAt24, hSameMint] using hMintPrep\n"
        "      exact ⟨(write_preserves_spl_shape lw kv hPrep).1, hMintPost⟩\n"
        "    case asq2 =>",
        "RuntimeLinks preserves_invariant spl as2l",
    )
    return text


def port_ordered_history(text: str) -> str:
    # Helper: AccountsMatchState24 on prefix core_accounts
    prefix_helper = (
        "private theorem accountsMatchState24_prefix {cb cl s} {a coreAcc : Slice AI} {k : Usize}\n"
        "    (hMatch : AccountsMatchState24 cb cl s a)\n"
        "    (hCore : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a\n"
        "      { start := 0#usize, «end» := k } = .ok coreAcc) :\n"
        "    AccountsMatchState24 cb cl s coreAcc := by\n"
        "  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice\n"
        "    core.slice.index.SliceIndexRangeUsizeSlice.index at hCore\n"
        "  dsimp only at hCore\n"
        "  split_ifs at hCore with hRng\n"
        "  swap; · exact False.elim (fail_eq_ok_false hCore)\n"
        "  have hEq := Result.ok_injective hCore\n"
        "  intro i hi\n"
        "  have hVal : coreAcc.val = a.val.take k.val := by\n"
        "    rw [← hEq, Slice.from_val]; simp\n"
        "  have hi' : i < a.val.length := by\n"
        "    rw [hVal, List.length_take] at hi; omega\n"
        "  have hElem : coreAcc.val[i]'hi = a.val[i]'hi' := by\n"
        "    simp only [hVal, List.getElem_take]\n"
        "  rw [hElem]; exact hMatch i hi'\n\n"
    )
    text = once(
        text,
        "structure As2dExecution24 ",
        prefix_helper + "structure As2dExecution24 ",
        "OrderedHistory prefix helper",
    )

    # 1. Update every `deposit_calls_exact h` contradiction arm
    old_dep_contra = (
        "      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls"
    )
    new_dep_contra = (
        "      obtain ⟨core, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls"
    )
    text = text.replace(old_dep_contra, new_dep_contra)

    old_dep_contra_2sp = (
        "    obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "      deposit_calls_exact h\n"
        "    obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls"
    )
    new_dep_contra_2sp = (
        "    obtain ⟨core, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "      deposit_calls_exact h\n"
        "    obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls"
    )
    text = text.replace(old_dep_contra_2sp, new_dep_contra_2sp)

    old_dep_short = (
        "      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h\n"
        "      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he"
    )
    new_dep_short = (
        "      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := deposit_calls_exact h\n"
        "      obtain ⟨he, _⟩ := link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls; cases he"
    )
    text = text.replace(old_dep_short, new_dep_short)

    # 2. Update the two positive `as2d` arms in `as2d_execution_of_processAtPhysicalW24`
    old_as2d_nat = (
        "      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨he, prep, settled, hA1, hNF1, hA2, hNF2, _, write⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      cases he\n"
        "      obtain ⟨hLoad, hLaneAt, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls"
    )
    new_as2d_nat = (
        "      obtain ⟨coreAcc, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨he, prep, settled, hA1, hNF1, hA2, hNF2, _, write⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      cases he\n"
        "      obtain ⟨_, hCore, _, hLoad, _, hLaneAt, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls\n"
        "      have entryCore := accountsMatchState24_prefix entry hCore"
    )
    text = once(text, old_as2d_nat, new_as2d_nat, "OrderedHistory as2d native")
    text = once(
        text,
        "      exact ⟨⟨a, ix, dep, inp, masterAI, l, pg, adj, wPage, settled, u,\n"
        "        entry, hDecDep, hLoad, hM0, hLaneAt, hAmtIn, rfl, hApp, hPreOD, hPreNF,",
        "      exact ⟨⟨coreAcc, ix, dep, inp, masterAI, l, pg, adj, wPage, settled, u,\n"
        "        entryCore, hDecDep, hLoad, hM0, hLaneAt, hAmtIn, rfl, hApp, hPreOD, hPreNF,",
        "OrderedHistory as2d native witness",
    )

    old_as2d_spl = (
        "      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨he, prep, settled, hPrePhase, hSplPhase, _, write⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      cases he\n"
        "      obtain ⟨hLoad, hLaneAt, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls"
    )
    new_as2d_spl = (
        "      obtain ⟨coreAcc, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=\n"
        "        deposit_calls_exact h\n"
        "      obtain ⟨he, prep, settled, hPrePhase, hSplPhase, _, write⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      cases he\n"
        "      obtain ⟨_, hCore, _, hLoad, _, hLaneAt, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls\n"
        "      have entryCore := accountsMatchState24_prefix entry hCore"
    )
    text = once(text, old_as2d_spl, new_as2d_spl, "OrderedHistory as2d spl")
    text = once(
        text,
        "        exact ⟨⟨a, ix, dep, inp, masterAI, l, pg, .Spl splPlan, wPage, settled, u,\n"
        "          entry, hDecDep, hLoad, hM0, hLaneAt, hAmtIn, rfl, hApp, hPreOD, hPreNF,",
        "        exact ⟨⟨coreAcc, ix, dep, inp, masterAI, l, pg, .Spl splPlan, wPage, settled, u,\n"
        "          entryCore, hDecDep, hLoad, hM0, hLaneAt, hAmtIn, rfl, hApp, hPreOD, hPreNF,",
        "OrderedHistory as2d spl witness",
    )

    # 2b. Update the two `as2d` arms in `allPoolCheckpointsAuthentic_preserved_deposit`
    old_ck_nat = (
        "    case as2d =>\n"
        "      obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ := deposit_calls_exact h\n"
        "      obtain ⟨_, prep, settled, hA1, hNF1, hA2, hNF2, _, hWrAt⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      obtain ⟨_, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls"
    )
    new_ck_nat = (
        "    case as2d =>\n"
        "      obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "      obtain ⟨coreAcc, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ := deposit_calls_exact h\n"
        "      obtain ⟨_, prep, settled, hA1, hNF1, hA2, hNF2, _, hWrAt⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      obtain ⟨_, hCore, _, _, _, _, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls\n"
        "      have entryCore := accountsMatchState24_prefix entry hCore"
    )
    text = once(text, old_ck_nat, new_ck_nat, "OrderedHistory ck auth native as2d")

    old_ck_spl = (
        "    case as2d =>\n"
        "      obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ := deposit_calls_exact h\n"
        "      obtain ⟨_, prep, settled, hPrePhase, hSplPhase, _, hWrAt⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      obtain ⟨_, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls"
    )
    new_ck_spl = (
        "    case as2d =>\n"
        "      obtain ⟨r, ⟨⟩, hr, h⟩ := route\n"
        "      obtain ⟨coreAcc, lim, m0, inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ := deposit_calls_exact h\n"
        "      obtain ⟨_, prep, settled, hPrePhase, hSplPhase, _, hWrAt⟩ :=\n"
        "        link r hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
        "      obtain ⟨_, hCore, _, _, _, _, _, _, _, _, _, hPrepPage, _, _, hWr⟩ := calls\n"
        "      have entryCore := accountsMatchState24_prefix entry hCore"
    )
    text = once(text, old_ck_spl, new_ck_spl, "OrderedHistory ck auth spl as2d")

    old_same_len = "have h5184 := write_deposit_accounts_24_samePage_len sdk entry hWr hl hDpw hpg"
    new_same_len = "have h5184 := write_deposit_accounts_24_samePage_len sdk entryCore hWr hl hDpw hpg"
    if text.count(old_same_len) != 2:
        raise SystemExit(f"OrderedHistory samePage_len: expected 2 matches, found {text.count(old_same_len)}")
    text = text.replace(old_same_len, new_same_len)

    # 3. Add `case as2l => ...; cases he` to every `cases tag : classifyPoolMagic ...` block
    pat = re.compile(r"^( *)cases tag : classifyPoolMagic (data|ix) <;> rw \[tag\] at link route <;> try exact False\.elim link$", re.M)
    hits = list(pat.finditer(text))
    if len(hits) != 16:
        raise SystemExit(f"OrderedHistory: expected 16 classifyPoolMagic blocks, found {len(hits)}")
    out = []
    pos = 0
    for m in hits:
        indent = m.group(1)
        out.append(text[pos : m.end()])
        out.append(
            f"\n{indent}case as2l =>\n"
            f"{indent}  obtain ⟨⟨⟩, h⟩ := route\n"
            f"{indent}  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, calls⟩ := setLimits_calls_exact h\n"
            f"{indent}  obtain ⟨he, _⟩ := link _ _ _ _ _ _ _ _ _ _ _ _ _ calls\n"
            f"{indent}  cases he"
        )
        pos = m.end()
    out.append(text[pos:])
    return "".join(out)


def port_chrono_nk(text: str) -> str:
    return once(
        text,
        "          | checkpoint =>\n"
        "            simp [outgoing] at h\n"
        "            obtain ⟨q, hq, hp⟩ := ih h\n"
        "            exact ⟨q, by simpa [logOf, queries] using hq, hp⟩\n",
        "          | checkpoint =>\n"
        "            simp [outgoing] at h\n"
        "            obtain ⟨q, hq, hp⟩ := ih h\n"
        "            exact ⟨q, by simpa [logOf, queries] using hq, hp⟩\n"
        "          | setLimits =>\n"
        "            simp [outgoing] at h\n"
        "            obtain ⟨q, hq, hp⟩ := ih h\n"
        "            exact ⟨q, by simpa [logOf, queries] using hq, hp⟩\n",
        "ChronoNK physicalCustody setLimits",
    )


def port_pool_code_nk(text: str) -> str:
    return once(
        text,
        "          | checkpoint =>\n"
        "            simp [outgoing] at h\n"
        "            obtain ⟨q, hq, hp⟩ := ih h\n"
        "            exact ⟨q, by simpa [logOf, V2.Funds10.queries] using hq, hp⟩\n",
        "          | checkpoint =>\n"
        "            simp [outgoing] at h\n"
        "            obtain ⟨q, hq, hp⟩ := ih h\n"
        "            exact ⟨q, by simpa [logOf, V2.Funds10.queries] using hq, hp⟩\n"
        "          | setLimits =>\n"
        "            simp [outgoing] at h\n"
        "            obtain ⟨q, hq, hp⟩ := ih h\n"
        "            exact ⟨q, by simpa [logOf, V2.Funds10.queries] using hq, hp⟩\n",
        "PoolCodeNK physicalCustody_code setLimits",
    )


PORTS = {
    "f10.Dispatch": port_dispatch,
    "funds5.Outer": port_outer,
    "f10.Calls": port_calls,
    "f10.Effects": port_effects,
    "f10.Links": port_links,
    "f10.Processor": port_processor,
    "funds11.RuntimeLinks": port_runtime_links,
    "funds11.OrderedHistory": port_ordered_history,
    "nkmodel.ChronoNK": port_chrono_nk,
    "nkrefine.PoolCodeNK": port_pool_code_nk,
}


def apply_module(mod: str, src: Path, dst: Path) -> None:
    fn = PORTS[mod]
    out = fn(src.read_text())
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(out)


def main() -> int:
    ap = argparse.ArgumentParser(description="Port affected Pool-cone Lean modules for V2-PIN-10-POOL.")
    ap.add_argument("module", choices=sorted(PORTS))
    ap.add_argument("src", type=Path)
    ap.add_argument("dst", type=Path)
    args = ap.parse_args()
    apply_module(args.module, args.src, args.dst)
    print(f"ported {args.module} -> {args.dst}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
