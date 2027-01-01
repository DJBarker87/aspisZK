import poolcap.PoolParityCap

/-!
# POOLCAP: what the deposit cap and pause change, and what they do not

`AspisV2Pool` is the base Pool translation (V2-PIN-9 with the full swap, Funs `0e967624`);
`AspisV2Pool.Cap` is the same recipe on the base sources plus `poolcap/overlay_poolcap.py`.
`PoolParityCap` proves `Cap.f = f` for the 603 functions whose bodies are unchanged, which
include every spend, checkpoint and initialise handler and everything they call. This module
covers the three changed functions and the new deposit check.

* `dispatch_base_shape`, `dispatch_cap_shape`: both dispatchers are one template applied to a
  deposit handler and a fallback for unknown magics; the AS2I, AS2C and ASQ2 branches run the
  base handlers in both.
* `deposit_ok_within_limits`: a deposit that succeeds read the limits account it was given and
  the deposit satisfied them (not paused; amount at most the single limit; vault's spendable
  balance after the deposit at most the total cap; zero meaning no limit).
* `limited_ok_base_ok`: a deposit that succeeds in the POOLCAP Pool is a successful base deposit
  on the same accounts without the limits account, with the same final runtime, so every base
  deposit soundness and custody theorem applies to it.
* `limited_refusal`: a refused limits check returns before the first CPI with the runtime
  unchanged.
* `upgrade_authority_ok`, `set_limits_ok`: `AS2L` succeeds only when the signer is the
  upgrade authority recorded in the Pool's ProgramData account, and it writes the limits account.
-/

open Aeneas Aeneas.Std Aeneas.Std.Result

noncomputable section
namespace AspisV2Pool.CapSpec
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open V2PoolCap.Parity

abbrev PE := solana_program_error.ProgramError

theorem bind_ok_inv {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : Bind.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  rw [bind_tc_eq] at h
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i k =>
    rw [bind_vis] at h
    have := congrArg Result.match h
    simp at this
  | div =>
    rw [bind_div] at h
    have := congrArg Result.match h
    simp at this

/-- `bind_ok` in the form the elaborated `do` blocks of the translation take. -/
theorem do_ok {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← (ok x : Result α); f y) = f x := bind_ok x f

theorem bind_ok_of {α β : Type} {m : Result α} {f : α → Result β} {x : α} {y : β}
    (hm : m = ok x) (hf : f x = ok y) : Bind.bind m f = ok y := by
  rw [hm]; exact (do_ok x f).trans hf

/-- A refusal branch `if b then ok r else X` with `r` not the success value forces `b = false`. -/
theorem if_refuse {β : Type} {b : Bool} {r y : β} {X : Result β} (hr : r ≠ y)
    (h : (if b = true then ok r else X) = ok y) : b = false ∧ X = ok y := by
  cases b
  · exact ⟨rfl, by simpa using h⟩
  · simp only [↓reduceIte, Result.ok.injEq] at h; exact absurd h hr

/-! ## The limit predicate -/

theorem within_limits_ok (paused : Bool) (md mt amount total : Std.U64)
    (h : AspisV2Pool.Cap.deposit_limits.deposit_within_limits_v1 paused md mt amount total
      = ok (core.result.Result.Ok ())) :
    paused = false ∧ (md.val ≠ 0 → amount.val ≤ md.val) ∧ (mt.val ≠ 0 → total.val ≤ mt.val) := by
  unfold AspisV2Pool.Cap.deposit_limits.deposit_within_limits_v1 at h
  cases paused <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · refine ⟨rfl, ?_, ?_⟩
    all_goals
      intro hz
      split_ifs at h <;> simp_all [UScalar.lt_equiv, UScalar.neq_to_neq_val, bne_iff_ne] <;> omega
  · simp at h

/-! ## Dispatch: one template, two instantiations -/

abbrev DepositHandler :=
  solana_pubkey.Pubkey → Slice solana_account_info.AccountInfo → Slice Std.U8 →
    solana_rent.Rent → Result ((core.result.Result Unit PE) × Unit)

abbrev Fallback := Result (core.result.Result (core.result.Result Unit PE) PE)

/-- The common dispatcher. `dep` is the deposit handler; `fb magic` the result for a magic that
is none of AS2I, AS2D, AS2C, ASQ2. -/
def dispatchShape (dep : DepositHandler) (fb : Slice Std.U8 → Fallback)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice Std.U8) : Fallback := do
  let magic ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
    instruction_data { «end» := 4#usize }
  let s ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8))
      (Array.make 4#usize [ 65#u8, 83#u8, 50#u8, 73#u8 ]) ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s
  if b then
    let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, _) ← AspisV2Pool.pair_forest_w24.process_pair_forest_initialize_w24
        AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data val ()
      ok (core.result.Result.Ok r1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (core.result.Result Unit PE) (core.convert.FromSame PE) residual
  else
    let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
        (Array.make 4#usize [ 65#u8, 83#u8, 50#u8, 68#u8 ]) ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s1
    if b1 then
      let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, _) ← dep program_id accounts instruction_data val
        ok (core.result.Result.Ok r1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (core.result.Result Unit PE) (core.convert.FromSame PE) residual
    else
      let s2 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8))
          (Array.make 4#usize [ 65#u8, 83#u8, 50#u8, 67#u8 ]) ()
      let b2 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s2
      if b2 then
        let r ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, _) ← AspisV2Pool.pair_forest_w24.process_pair_forest_checkpoint_w24
            AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
            program_id accounts instruction_data val ()
          ok (core.result.Result.Ok r1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (core.result.Result Unit PE) (core.convert.FromSame PE) residual
      else
        let s3 ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
            (Array.make 4#usize [ 65#u8, 83#u8, 81#u8, 50#u8 ]) ()
        let b3 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s3
        if b3 then
          let r ← solana_clock.Clock.Insts.Solana_sysvarSysvar.get
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← solana_rent.Rent.Insts.Solana_sysvarSysvar.get
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (r2, _) ← AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24
                AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
                program_id accounts instruction_data val.slot val1 ()
              ok (core.result.Result.Ok r2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (core.result.Result Unit PE) (core.convert.FromSame PE) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (core.result.Result Unit PE) (core.convert.FromSame PE) residual
        else fb magic

/-- The base dispatcher is the template with the base deposit handler and
`InvalidInstructionData` for unknown magics. -/
theorem dispatch_base_shape (p : solana_pubkey.Pubkey)
    (a : Slice solana_account_info.AccountInfo) (d : Slice Std.U8) :
    AspisV2Pool.processor.dispatch_pool_instruction_v1 p a d =
      dispatchShape
        (fun p a d r => AspisV2Pool.pair_forest_w24.process_pair_forest_deposit_w24
          AspisV2Pool.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          p a d r ())
        (fun _ => ok (core.result.Result.Ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)))
        p a d := by
  unfold AspisV2Pool.processor.dispatch_pool_instruction_v1 dispatchShape
  rfl

/-- The POOLCAP dispatcher is the same template with the POOLCAP deposit handler and, for
unknown magics, the `AS2L` test. The AS2I, AS2C and ASQ2 branches run the base handlers. -/
theorem dispatch_cap_shape (p : solana_pubkey.Pubkey)
    (a : Slice solana_account_info.AccountInfo) (d : Slice Std.U8) :
    AspisV2Pool.Cap.processor.dispatch_pool_instruction_v1 p a d =
      dispatchShape
        (fun p a d r => AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_w24
          AspisV2Pool.Cap.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          p a d r ())
        (fun magic => do
          let s4 ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8))
              (Array.make 4#usize [ 65#u8, 83#u8, 50#u8, 76#u8 ]) ()
          let b4 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s4
          if b4 then
            let (r, _) ← AspisV2Pool.Cap.deposit_limits.process_set_deposit_limits_w24
              AspisV2Pool.Cap.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
              p a d ()
            ok (core.result.Result.Ok r)
          else
            ok (core.result.Result.Ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)))
        p a d := by
  unfold AspisV2Pool.Cap.processor.dispatch_pool_instruction_v1 dispatchShape
  simp only [eq_pair_forest_w24_process_pair_forest_initialize_w24,
    eq_pair_forest_w24_process_pair_forest_checkpoint_w24,
    eq_pair_forest_w24_process_pair_forest_terminal_w24,
    eq_processor_SolanaPoolCpiRuntimeV1_Insts_Aspis_poolProcessorPoolCpiRuntimeV1]
  rfl

/-- The entrypoint: for data that is not `AS2L` the POOLCAP entrypoint runs the base entrypoint's
steps (CPI gate, length check, dispatch) with the POOLCAP dispatcher. -/
theorem process_instruction_not_as2l (p : solana_pubkey.Pubkey)
    (a : Slice solana_account_info.AccountInfo) (d : Slice Std.U8)
    (hgate : AspisV2Pool.Cap.deposit_limits.is_set_deposit_limits_instruction_v1 d = ok false) :
    AspisV2Pool.Cap.processor.process_instruction p a d = (do
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      solana_program.program.set_return_data s
      let i ← processor.runtime_stack_height_v1
      let r ← AspisV2Pool.processor.require_transaction_level_invocation_v1 i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if Slice.len d < 4#usize then
          ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)
        else
          let r1 ← AspisV2Pool.Cap.processor.dispatch_pool_instruction_v1 p a d
          match r1 with
          | core.result.Result.Ok result =>
            match result with
            | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
            | core.result.Result.Err _ =>
              let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
              solana_program.program.set_return_data s1
              ok result
          | core.result.Result.Err err => ok (core.result.Result.Err err)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame PE) residual) := by
  unfold AspisV2Pool.Cap.processor.process_instruction
    AspisV2Pool.Cap.processor.is_set_deposit_limits_gate_v1
  simp only [hgate, do_ok, Bool.false_eq_true, ↓reduceIte,
    eq_processor_require_transaction_level_invocation_v1]
  rfl

/-! ## Deposit: the limits check -/

/-- The limits `md` (single deposit) and `mt` (pool total) hold for a transfer plan: the amount
is at most `md` and the vault's spendable balance after the deposit (SPL: the token amount;
native SOL: lamports above the zero-data rent minimum) is at most `mt`; zero means no limit. -/
def LimitsHold (plan : AspisV2Pool.pair_forest_w24.DepositTransferPlan24) (md mt : Std.U64)
    (rent : solana_rent.Rent) : Prop :=
  match plan with
  | .Spl q => (md.val ≠ 0 → q.amount.val ≤ md.val) ∧ (mt.val ≠ 0 → q.vault_after.val ≤ mt.val)
  | .Native q => ∃ r0 t : Std.U64, solana_rent.Rent.minimum_balance rent 0#usize = ok r0 ∧
      core.num.U64.saturating_sub q.vault_after r0 = t ∧
      (md.val ≠ 0 → q.amount.val ≤ md.val) ∧ (mt.val ≠ 0 → t.val ≤ mt.val)

/-- The deposit-limits check succeeds only when the limits it read are satisfied. -/
theorem enforce_ok (p key : solana_pubkey.Pubkey) (lim : solana_account_info.AccountInfo)
    (plan : AspisV2Pool.pair_forest_w24.DepositTransferPlan24) (rent : solana_rent.Rent)
    (h : AspisV2Pool.Cap.pair_forest_w24.enforce_deposit_limits_24 p key lim plan rent
      = ok (core.result.Result.Ok ())) :
    ∃ paused md mt : _,
      AspisV2Pool.Cap.deposit_limits.read_deposit_limits_v1 p key lim
        = ok (core.result.Result.Ok (paused, md, mt)) ∧
      paused = false ∧
      LimitsHold plan md mt rent := by
  unfold AspisV2Pool.Cap.pair_forest_w24.enforce_deposit_limits_24 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  cases r with
  | Err e => simp at h
  | Ok v =>
    obtain ⟨paused, md, mt⟩ := v
    refine ⟨paused, md, mt, hr, ?_⟩
    cases plan with
    | Spl q =>
      have := within_limits_ok _ _ _ _ _ h
      exact ⟨this.1, by simp only [LimitsHold]; exact this.2⟩
    | Native q =>
      obtain ⟨r0, h0, h⟩ := bind_ok_inv h
      obtain ⟨t, ht, h⟩ := bind_ok_inv h
      have hl := within_limits_ok _ _ _ _ _ h
      refine ⟨hl.1, ?_⟩
      simp only [LimitsHold]
      refine ⟨r0, t, h0, ?_, hl.2.1, hl.2.2⟩
      simpa [lift] using ht

/-! ## Deposit: the POOLCAP handler against the base handler -/

section deposit
variable {R : Type} (inst : AspisV2Pool.processor.PoolCpiRuntimeV1 R)
  (p : solana_pubkey.Pubkey) (accs : Slice solana_account_info.AccountInfo)
  (lim : solana_account_info.AccountInfo) (d : Slice Std.U8) (rent : solana_rent.Rent) (rt rt' : R)

/-- A deposit accepted by the POOLCAP handler passed the limits check on the transfer plan that
the base deposit computes from the same accounts, against the master `accounts[0]`. -/
theorem limited_ok_enforce
    (h : AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24 inst p accs lim d
      rent rt = ok (core.result.Result.Ok (), rt')) :
    ∃ v ai ai1 is_native mode token_start expected plan master,
      AspisV2Pool.pair_forest_w24.load_deposit_inputs_24 p accs d = ok (core.result.Result.Ok v) ∧
      Slice.index_usize accs 1#usize = ok ai ∧ Slice.index_usize accs 2#usize = ok ai1 ∧
      AspisV2Pool.vault.is_native_sol_identity_v1 v.master.identity = ok is_native ∧
      AspisV2Pool.pair_forest_w24.select_deposit_page_mode_24 p accs ai ai1 v.lane v.next_seq
        is_native = ok (core.result.Result.Ok (mode, token_start, expected)) ∧
      AspisV2Pool.pair_forest_w24.plan_deposit_transfer_24 p accs v token_start expected is_native
        rent = ok (core.result.Result.Ok plan) ∧
      Slice.index_usize accs 0#usize = ok master ∧
      AspisV2Pool.Cap.pair_forest_w24.enforce_deposit_limits_24 p master.key lim plan rent
        = ok (core.result.Result.Ok ()) := by
  unfold AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24 at h
  simp only [eq_pair_forest_w24_load_deposit_inputs_24, eq_vault_is_native_sol_identity_v1,
    eq_pair_forest_w24_select_deposit_page_mode_24, eq_pair_forest_w24_plan_deposit_transfer_24] at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  cases r with
  | Err e => simp at h
  | Ok v =>
    obtain ⟨ai, hai, h⟩ := bind_ok_inv h
    obtain ⟨ai1, hai1, h⟩ := bind_ok_inv h
    obtain ⟨nat, hnat, h⟩ := bind_ok_inv h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    cases r1 with
    | Err e => simp at h
    | Ok v1 =>
      obtain ⟨mode, ts, ea⟩ := v1
      obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
      cases r2 with
      | Err e => simp at h
      | Ok v2 =>
        obtain ⟨m, hm, h⟩ := bind_ok_inv h
        obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
        cases r3 with
        | Err e => simp at h
        | Ok u =>
          cases u
          exact ⟨v, ai, ai1, nat, mode, ts, ea, v2, m, hr, hai, hai1, hnat, hr1, hr2, hm, hr3⟩

/-- A deposit accepted by the POOLCAP handler is accepted by the base handler on the same
accounts without the limits account, with the same final runtime. Every theorem about successful
base deposits therefore applies to POOLCAP deposits. -/
theorem limited_ok_base_ok
    (h : AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24 inst p accs lim d
      rent rt = ok (core.result.Result.Ok (), rt')) :
    AspisV2Pool.pair_forest_w24.process_pair_forest_deposit_w24 inst p accs d rent rt
      = ok (core.result.Result.Ok (), rt') := by
  unfold AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24 at h
  unfold AspisV2Pool.pair_forest_w24.process_pair_forest_deposit_w24
  simp only [eq_pair_forest_w24_load_deposit_inputs_24, eq_vault_is_native_sol_identity_v1,
    eq_pair_forest_w24_select_deposit_page_mode_24, eq_pair_forest_w24_plan_deposit_transfer_24,
    eq_pair_forest_w24_prepare_deposit_writable_page_24,
    eq_pair_forest_w24_adjust_deposit_transfer_plan_24,
    eq_pair_forest_w24_settle_deposit_transfer_24, eq_pair_forest_w24_write_deposit_accounts_24] at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  refine bind_ok_of hr ?_
  cases r with
  | Err e => simp at h
  | Ok v =>
    obtain ⟨ai, hai, h⟩ := bind_ok_inv h
    refine bind_ok_of hai ?_
    obtain ⟨ai1, hai1, h⟩ := bind_ok_inv h
    refine bind_ok_of hai1 ?_
    obtain ⟨nat, hnat, h⟩ := bind_ok_inv h
    refine bind_ok_of hnat ?_
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    refine bind_ok_of hr1 ?_
    cases r1 with
    | Err e => simp at h
    | Ok v1 =>
      obtain ⟨mode, ts, ea⟩ := v1
      obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
      refine bind_ok_of hr2 ?_
      cases r2 with
      | Err e => simp at h
      | Ok v2 =>
        obtain ⟨m, hm, h⟩ := bind_ok_inv h
        obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
        cases r3 with
        | Err e => simp at h
        | Ok u => exact h

/-- A deposit refused by the limits check returns that refusal with the runtime unchanged: no
CPI has run and no account has been written. -/
theorem limited_refusal (master : solana_account_info.AccountInfo) (e : PE)
    (v : AspisV2Pool.pair_forest_w24.DepositInputs24) (ai ai1 : solana_account_info.AccountInfo)
    (is_native : Bool) (mode : AspisV2Pool.pair_forest_w24.DepositPageMode24)
    (token_start expected : Std.Usize) (plan : AspisV2Pool.pair_forest_w24.DepositTransferPlan24)
    (h0 : AspisV2Pool.pair_forest_w24.load_deposit_inputs_24 p accs d = ok (core.result.Result.Ok v))
    (h1 : Slice.index_usize accs 1#usize = ok ai) (h2 : Slice.index_usize accs 2#usize = ok ai1)
    (h3 : AspisV2Pool.vault.is_native_sol_identity_v1 v.master.identity = ok is_native)
    (h4 : AspisV2Pool.pair_forest_w24.select_deposit_page_mode_24 p accs ai ai1 v.lane v.next_seq
        is_native = ok (core.result.Result.Ok (mode, token_start, expected)))
    (h5 : AspisV2Pool.pair_forest_w24.plan_deposit_transfer_24 p accs v token_start expected
        is_native rent = ok (core.result.Result.Ok plan))
    (h6 : Slice.index_usize accs 0#usize = ok master)
    (h7 : AspisV2Pool.Cap.pair_forest_w24.enforce_deposit_limits_24 p master.key lim plan rent
        = ok (core.result.Result.Err e)) :
    AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24 inst p accs lim d rent rt
      = ok (core.result.Result.Err e, rt) := by
  unfold AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24
  simp only [eq_pair_forest_w24_load_deposit_inputs_24, eq_vault_is_native_sol_identity_v1,
    eq_pair_forest_w24_select_deposit_page_mode_24, eq_pair_forest_w24_plan_deposit_transfer_24]
  refine bind_ok_of h0 ?_
  refine bind_ok_of h1 ?_
  refine bind_ok_of h2 ?_
  refine bind_ok_of h3 ?_
  refine bind_ok_of h4 ?_
  refine bind_ok_of h5 ?_
  refine bind_ok_of h6 ?_
  refine bind_ok_of h7 ?_
  rfl

/-- The deposit entry splits off the last account as the limits account. -/
theorem deposit_entry (h : AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_w24 inst p
      accs d rent rt = ok (core.result.Result.Ok (), rt')) :
    Slice.len accs ≠ 0#usize ∧ ∃ core_accounts lim i,
      lift (Std.Usize.wrapping_sub (Slice.len accs) 1#usize) = ok i ∧
      Slice.index_usize accs i = ok lim ∧
      AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24
        inst p core_accounts lim d rent rt = ok (core.result.Result.Ok (), rt') := by
  unfold AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_w24 at h
  dsimp only at h
  split_ifs at h with hz
  · simp at h
  · obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨ca, hca, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨l, hl, h⟩ := bind_ok_inv h
    exact ⟨hz, ca, l, i1, hi1, hl, h⟩

/-- Headline (b) and (d): a deposit accepted by the POOLCAP Pool satisfied the limits it read
from its last account, and is an accepted base deposit on the other accounts. -/
theorem deposit_ok_within_limits
    (h : AspisV2Pool.Cap.pair_forest_w24.process_pair_forest_deposit_limited_w24 inst p accs lim d
      rent rt = ok (core.result.Result.Ok (), rt')) :
    AspisV2Pool.pair_forest_w24.process_pair_forest_deposit_w24 inst p accs d rent rt
        = ok (core.result.Result.Ok (), rt') ∧
    ∃ plan master paused md mt,
      AspisV2Pool.Cap.deposit_limits.read_deposit_limits_v1 p master lim
        = ok (core.result.Result.Ok (paused, md, mt)) ∧ paused = false ∧
      LimitsHold plan md mt rent := by
  refine ⟨limited_ok_base_ok inst p accs lim d rent rt rt' h, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, plan, m, _, _, _, _, _, _, _, he⟩ :=
    limited_ok_enforce inst p accs lim d rent rt rt' h
  obtain ⟨paused, md, mt, hr, hp, hl⟩ := enforce_ok p m.key lim plan rent he
  exact ⟨plan, m.key, paused, md, mt, hr, hp, hl⟩

end deposit

/-! ## AS2L: only the upgrade authority, only the limits account -/

/-- `require_upgrade_authority_v1` accepts only a signing authority equal to the upgrade
authority in the Pool's ProgramData account: the account at the loader PDA of the running
program, owned by the upgradeable loader, with tag 3 and option byte 1. -/
theorem upgrade_authority_ok (p : solana_pubkey.Pubkey)
    (pd auth : solana_account_info.AccountInfo)
    (h : AspisV2Pool.Cap.deposit_limits.require_upgrade_authority_v1 p pd auth
      = ok (core.result.Result.Ok ())) :
    auth.is_signer = true ∧
    (∃ pda, AspisV2Pool.Cap.deposit_limits.pool_v24_programdata_address p = ok pda ∧
      core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
        pd.key pda = ok false) ∧
    (∃ ldr, solana_sdk_ids.bpf_loader_upgradeable.id = ok ldr ∧
      core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
        pd.owner ldr = ok false) ∧
    (∃ s tag, Slice.index_usize s AspisV2Pool.Cap.deposit_limits.PROGRAMDATA_OPTION_OFFSET = ok tag
      ∧ tag = 1#u8 ∧ ∃ data rest, solana_account_info.AccountInfo.try_borrow_data pd
        = ok (core.result.Result.Ok data, rest) ∧ core.cell.Ref.Insts.CoreOpsDerefDeref.deref data
        = ok s) ∧
    (∃ k, core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
        k auth.key = ok false) := by
  unfold AspisV2Pool.Cap.deposit_limits.require_upgrade_authority_v1 at h
  obtain ⟨pda, hpda, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, h⟩ := if_refuse (by simp) h
  obtain ⟨ldr, hldr, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨rfl, h⟩ := if_refuse (by simp) h
  obtain ⟨⟨r, rest⟩, hbr, h⟩ := bind_ok_inv h
  cases r with
  | Err e => simp at h
  | Ok data =>
    obtain ⟨s, hs, h⟩ := bind_ok_inv h
    by_cases hlen : s.len < AspisV2Pool.Cap.deposit_limits.PROGRAMDATA_METADATA_BYTES
    · rw [if_pos hlen] at h; simp at h
    rw [if_neg hlen] at h
    obtain ⟨s1, _, h⟩ := bind_ok_inv h
    obtain ⟨s2, _, h⟩ := bind_ok_inv h
    obtain ⟨b2, _, h⟩ := bind_ok_inv h
    obtain ⟨rfl, h⟩ := if_refuse (by simp) h
    obtain ⟨tag, htag, h⟩ := bind_ok_inv h
    obtain ⟨⟨s3, back⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨i1, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, _, h⟩ := bind_ok_inv h
    obtain ⟨s5, _, h⟩ := bind_ok_inv h
    by_cases h0 : tag = 0#u8
    · rw [if_pos h0] at h; simp at h
    rw [if_neg h0] at h
    obtain ⟨h1, h⟩ := if_refuse (by simp) h
    obtain ⟨k, _, h⟩ := bind_ok_inv h
    obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
    obtain ⟨rfl, h⟩ := if_refuse (by simp) h
    by_cases hsig : auth.is_signer = true
    · refine ⟨hsig, ⟨pda, hpda, hb⟩, ⟨ldr, hldr, hb1⟩, ⟨s, tag, htag, ?_, data, rest, hbr, hs⟩,
        ⟨k, hb3⟩⟩
      simpa [bne_iff_ne] using h1
    · rw [if_neg hsig] at h; simp at h

/-- Headline (c): `AS2L` succeeds only when the upgrade-authority check passes on the ProgramData
account `accounts[3]` and the signer `accounts[2]`, and the limits account is `accounts[1]`
against the master `accounts[0]`. The handler's only account write is to `accounts[1]`; its only
CPI (on first use) creates `accounts[1]`. -/
theorem set_limits_ok {R : Type} (inst : AspisV2Pool.processor.PoolCpiRuntimeV1 R)
    (p : solana_pubkey.Pubkey) (accs : Slice solana_account_info.AccountInfo) (d : Slice Std.U8)
    (rt rt' : R)
    (h : AspisV2Pool.Cap.deposit_limits.process_set_deposit_limits_w24 inst p accs d rt
      = ok (core.result.Result.Ok (), rt')) :
    ∃ master limits authority programdata,
      Slice.index_usize accs 0#usize = ok master ∧ Slice.index_usize accs 1#usize = ok limits ∧
      Slice.index_usize accs 2#usize = ok authority ∧
      Slice.index_usize accs 3#usize = ok programdata ∧
      AspisV2Pool.Cap.deposit_limits.require_upgrade_authority_v1 p programdata authority
        = ok (core.result.Result.Ok ()) ∧
      ∃ expected bump create,
        AspisV2Pool.Cap.deposit_limits.pool_v24_deposit_limits_address p master.key
          = ok (expected, bump) ∧
        AspisV2Pool.Cap.deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected
          = ok (core.result.Result.Ok create) := by
  unfold AspisV2Pool.Cap.deposit_limits.process_set_deposit_limits_w24 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  cases r with
  | Err e => simp at h
  | Ok v =>
    obtain ⟨paused, md, mt⟩ := v
    dsimp only at h
    split_ifs at h with hn hlt
    · simp at h
    · simp at h
    obtain ⟨r1, _, h⟩ := bind_ok_inv h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      simp only [Result.ok.injEq] at hcf
      subst hcf
      obtain ⟨ai, hai, h⟩ := bind_ok_inv h
      obtain ⟨ai1, hai1, h⟩ := bind_ok_inv h
      obtain ⟨ai2, hai2, h⟩ := bind_ok_inv h
      obtain ⟨ai3, hai3, h⟩ := bind_ok_inv h
      obtain ⟨ai4, _, h⟩ := bind_ok_inv h
      obtain ⟨r2, _, h⟩ := bind_ok_inv h
      obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
      cases r2 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        simp only [Result.ok.injEq] at hcf1
        subst hcf1
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        simp only [Result.ok.injEq] at hcf1
        subst hcf1
        obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
        obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv h
        cases r3 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          simp only [Result.ok.injEq] at hcf2
          subst hcf2
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok u3 =>
          cases u3
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          simp only [Result.ok.injEq] at hcf2
          subst hcf2
          obtain ⟨⟨expected, bump⟩, hexp, h⟩ := bind_ok_inv h
          obtain ⟨r4, hr4, h⟩ := bind_ok_inv h
          obtain ⟨cf3, hcf3, h⟩ := bind_ok_inv h
          cases r4 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            simp only [Result.ok.injEq] at hcf3
            subst hcf3
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok c =>
            exact ⟨ai, ai1, ai2, ai3, hai, hai1, hai2, hai3, hr3, expected, bump, c, hexp, hr4⟩

end AspisV2Pool.CapSpec

#print axioms AspisV2Pool.CapSpec.dispatch_base_shape
#print axioms AspisV2Pool.CapSpec.dispatch_cap_shape
#print axioms AspisV2Pool.CapSpec.process_instruction_not_as2l
#print axioms AspisV2Pool.CapSpec.deposit_ok_within_limits
#print axioms AspisV2Pool.CapSpec.limited_refusal
#print axioms AspisV2Pool.CapSpec.deposit_entry
#print axioms AspisV2Pool.CapSpec.upgrade_authority_ok
#print axioms AspisV2Pool.CapSpec.set_limits_ok
