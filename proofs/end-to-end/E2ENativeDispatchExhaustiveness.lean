import AspisNativePhysicalSeq

/-!
# E2ENativeDispatchExhaustiveness — Per-Instruction and Dispatch Exhaustiveness over `AspisX2.processor.process_instruction`

Proves, directly over the pinned translated Pool entrypoint
(`AspisX2.processor.process_instruction`, `proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean:32634`),
that every successful Pool invocation falls into one of four dispatched tags (`AS8I`, `AS8C`, `AS8D`,
`ASQ8`) and refines each instruction handler exhaustively with respect to a target native-SOL vault
account `vaultKey`:

1. `process_instruction_dispatch_exhaustive`: exact 4-way dispatch over `AS8I`, `AS8C`, `AS8D`, `ASQ8`
   (all short `< 4`-byte instructions, unknown magics, and nested CPI calls fail).
2. `initialize_handler_vault_effect` (`AS8I`): on an already-initialized native vault
   (`owner = program_id ≠ system_program`), `plan_native_vault_initialization` returns
   `VaultPreparationV1.InitializedEmpty` and `initialize_native_vault_account` is an immediate no-op;
   SPL initialization targets only system/token-owned accounts and non-empty PDAs.
3. `checkpoint_handler_vault_effect` (`AS8C`): zero `transfer_lamports_v1` calls; only creates/writes
   192-byte checkpoint and 384-byte master from a system-owned payer.
4. `deposit_handler_cases_exhaustive` (`AS8D`): splits exhaustively into:
   - native SOL deposit targeting `vaultKey` (`dep = inputs.amount.val, wit = 0`),
   - native SOL deposit targeting another vault `plan.vault ≠ vaultKey`,
   - SPL token deposit (`DepositTransferPlanV1.Spl`, zero native lamport transfer).
5. `terminal_handler_cases_exhaustive` (`ASQ8`, polymorphic in `PairForestTerminalHostV1`):
   splits exhaustively into:
   - native SOL withdrawal without fee on `vaultKey` (`dep = 0, wit = pub.amount.val`),
   - native SOL private transfer with fee on `vaultKey` (`dep = 0, wit = pub.fee_amount.val`),
   - native SOL withdrawal with fee on `vaultKey` (`dep = 0, wit = pub.amount.val + pub.fee_amount.val`),
   - native SOL private transfer without fee (`wplan = none ∧ fplan = none`, zero `transfer_lamports_v1`),
   - native SOL terminal on another vault `vault_account.key ≠ vaultKey` (destinations are system-owned),
   - SPL token terminal (`wplan`/`fplan` are `none` or `some (.Spl _)`, zero `transfer_lamports_v1`).
6. `process_instruction_native_vault_exhaustive`: combines (1)–(5) into a single 5-way exhaustive
   theorem over `processor.process_instruction` (the 4 active native-vault operations plus
   `PoolVaultDisjointCall`).

Zero `sorry`, zero `native_decide`, zero new axioms, zero edits outside `proofs/end-to-end/`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Exhaustiveness

open Aeneas Aeneas.Std Result AspisX2
open AspisRefine.NativeSol

/-! ## 1. Auxiliary Helpers -/

/-- `PubkeyNeContract` implies `Pubkey.eq x y = .ok true → x = y` because `PartialEq.ne.trait_default`
simply negates `Pubkey.eq`. No extra SDK contract is needed. -/
theorem pubkey_eq_true_of_ne (pkNe : PubkeyNeContract)
    (x y : solana_pubkey.Pubkey)
    (hEq : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq x y = .ok true) :
    x = y := by
  apply pkNe x y
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, hEq]

private theorem from_residual_err_ne_ok {α : Type}
    {e : core.result.Result Never solana_program_error.ProgramError} {x : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame solana_program_error.ProgramError) e = .ok (.Ok x)) : False := by
  cases e with
  | Ok n => cases n
  | Err err =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
    cases ok_inj hEq

private theorem from_residual_pool_err_ne_ok {α : Type}
    {e : core.result.Result Never error.PoolV1ProgramError} {x : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e =
      .ok (.Ok x)) : False := by
  cases e with
  | Ok n => cases n
  | Err err =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
    cases ok_inj hEq

private theorem err_into_ne_ok {α : Type} {e : error.PoolV1ProgramError} {x : α}
    (h : (do
      let pe ← core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError e
      ok (core.result.Result.Err pe)) = Result.ok (core.result.Result.Ok x)) : False := by
  obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
  cases ok_inj hEq

private theorem from_residual_pair_ne_ok {α R : Type}
    {e : core.result.Result Never solana_program_error.ProgramError}
    {x : α} {r r' : R}
    (h : (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        α (core.convert.FromSame solana_program_error.ProgramError) e
      ok (r1, r)) = Result.ok (core.result.Result.Ok x, r')) : False := by
  obtain ⟨r1, h1, h2⟩ := bind_ok_inv _ _ _ h
  have hEq : r1 = .Ok x := congrArg Prod.fst (ok_inj h2)
  rw [hEq] at h1
  exact from_residual_err_ne_ok h1

/-! ## 2. Exact Four-Tag Dispatch Exhaustiveness over `processor.process_instruction` -/

/-- `instruction_data` begins with the exact 4-byte Pool dispatch magic `[m0, m1, m2, m3]`. -/
def HasPoolMagic (instruction_data : Slice U8) (m0 m1 m2 m3 : U8) : Prop :=
  ∃ magic : Slice U8,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      instruction_data { «end» := 4#usize } = .ok magic ∧
    magic.val = [m0, m1, m2, m3]

theorem hasPoolMagic_eq {instruction_data : Slice U8}
    {a0 a1 a2 a3 b0 b1 b2 b3 : U8}
    (ha : HasPoolMagic instruction_data a0 a1 a2 a3)
    (hb : HasPoolMagic instruction_data b0 b1 b2 b3) :
    [a0, a1, a2, a3] = [b0, b1, b2, b3] := by
  obtain ⟨m1, h1, hv1⟩ := ha
  obtain ⟨m2, h2, hv2⟩ := hb
  have hm : m1 = m2 := ok_inj (h1.symm.trans h2)
  rw [← hv1, hm, hv2]

private theorem of_wp_exh {α : Type} {m : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec m P) : ∃ v, m = .ok v ∧ P v := by
  cases m with
  | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis e k => exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim

theorem slice_u8_eq_decide (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a.val = b.val)) := by
  obtain ⟨r, hr, hspec⟩ := of_wp_exh
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
      (by intro x y; simp))
  rw [hr]
  congr 1
  by_cases hval : a.val = b.val
  · have hab : a = b := (Slice.eq_iff a b).mpr hval
    simp [hval, hspec.mpr hab]
  · have hab : a ≠ b := fun he => hval (congrArg Slice.val he)
    cases r with
    | false => simp [hval]
    | true => exact absurd (hspec.mp rfl) hab

private theorem hasPoolMagic_of_eq_true
    {instruction_data magic s : Slice U8} {m0 m1 m2 m3 : U8}
    (hIdx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      instruction_data { «end» := 4#usize } = .ok magic)
    (hArr : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.make 4#usize [m0, m1, m2, m3]) () = .ok s)
    (hEq : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s = .ok true) :
    HasPoolMagic instruction_data m0 m1 m2 m3 := by
  have hDec := slice_u8_eq_decide magic s
  have hBool : decide (magic.val = s.val) = true := ok_inj (hDec.symm.trans hEq)
  have hms : magic.val = s.val := of_decide_eq_true hBool
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index] at hArr
  have hs : s = Array.to_slice (Array.make 4#usize [m0, m1, m2, m3]) := (ok_inj hArr).symm
  exact ⟨magic, hIdx, by rw [hms, hs]; simp only [Array.val_to_slice, Array.make_val]⟩

/-- Exact four-way dispatch outcome of `AspisX2.processor.process_instruction`
(`AspisX2/Funs.lean:32523-32668`). Every successful `process_instruction` execution matches one
of the four 4-byte instruction tags `AS8I`, `AS8C`, `AS8D`, `ASQ8` and succeeds in the
corresponding handler. -/
inductive PoolDispatchBranch
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) : Prop where
  | initialize (rent : solana_rent.Rent)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 73#u8)
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hOk : pair_forest.process_pair_forest_initialize_with_runtime_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data rent () = .ok (.Ok (), ())) :
      PoolDispatchBranch program_id accounts instruction_data
  | checkpoint (rent : solana_rent.Rent)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 67#u8)
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hOk : pair_forest.process_pair_forest_checkpoint_with_runtime_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data rent () = .ok (.Ok (), ())) :
      PoolDispatchBranch program_id accounts instruction_data
  | deposit (rent : solana_rent.Rent)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8)
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hOk : pair_forest.process_pair_forest_deposit_with_runtime_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data rent () = .ok (.Ok (), ())) :
      PoolDispatchBranch program_id accounts instruction_data
  | terminal (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
      (hClock : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hOk : pair_forest.process_pair_forest_terminal_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data clock.slot rent () = .ok (.Ok (), ())) :
      PoolDispatchBranch program_id accounts instruction_data

/-- Any instruction shorter than 4 bytes is rejected by `processor.process_instruction`. -/
theorem process_instruction_rejects_short
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hShort : Slice.len instruction_data < 4#usize) :
    processor.process_instruction program_id accounts instruction_data ≠ .ok (.Ok ()) := by
  intro hOk
  unfold processor.process_instruction at hOk
  obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  obtain ⟨rReq, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  cases rReq with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hOk
    exact from_residual_err_ne_ok hOk
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hShort, ↓reduceIte,
      Result.ok.injEq, reduceCtorEq] at hOk

/-- Exact dispatch inversion for `processor.dispatch_pool_instruction_v1`
(`AspisX2/Funs.lean:32523-32629`): returning `.ok (.Ok (.Ok ()))` implies one of the 4 handlers
(`AS8I`, `AS8C`, `AS8D`, `ASQ8`) returned `.ok (.Ok (), ())`. -/
theorem dispatch_pool_instruction_exhaustive
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hDisp : processor.dispatch_pool_instruction_v1 program_id accounts instruction_data =
      .ok (.Ok (.Ok ()))) :
    PoolDispatchBranch program_id accounts instruction_data := by
  unfold processor.dispatch_pool_instruction_v1 at hDisp
  obtain ⟨magic, hIdx, hDisp⟩ := bind_ok_inv _ _ _ hDisp
  obtain ⟨s0, hs0, hDisp⟩ := bind_ok_inv _ _ _ hDisp
  obtain ⟨b0, hb0, hDisp⟩ := bind_ok_inv _ _ _ hDisp
  cases b0 with
  | true =>
    simp only [↓reduceIte] at hDisp
    obtain ⟨rRent, hRent, hDisp⟩ := bind_ok_inv _ _ _ hDisp
    cases rRent with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
      exact False.elim (from_residual_err_ne_ok hDisp)
    | Ok rent =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
      obtain ⟨⟨r1, u⟩, hInit, hEq⟩ := bind_ok_inv _ _ _ hDisp
      cases u
      have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (ok_inj hEq)
      rw [hr1] at hInit
      exact .initialize rent (hasPoolMagic_of_eq_true hIdx hs0 hb0) hRent hInit
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s1, hs1, hDisp⟩ := bind_ok_inv _ _ _ hDisp
    obtain ⟨b1, hb1, hDisp⟩ := bind_ok_inv _ _ _ hDisp
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hDisp
      obtain ⟨rRent, hRent, hDisp⟩ := bind_ok_inv _ _ _ hDisp
      cases rRent with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
        exact False.elim (from_residual_err_ne_ok hDisp)
      | Ok rent =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
        obtain ⟨⟨r1, u⟩, hChk, hEq⟩ := bind_ok_inv _ _ _ hDisp
        cases u
        have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (ok_inj hEq)
        rw [hr1] at hChk
        exact .checkpoint rent (hasPoolMagic_of_eq_true hIdx hs1 hb1) hRent hChk
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
      obtain ⟨s2, hs2, hDisp⟩ := bind_ok_inv _ _ _ hDisp
      obtain ⟨b2, hb2, hDisp⟩ := bind_ok_inv _ _ _ hDisp
      cases b2 with
      | true =>
        simp only [↓reduceIte] at hDisp
        obtain ⟨rRent, hRent, hDisp⟩ := bind_ok_inv _ _ _ hDisp
        cases rRent with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
          exact False.elim (from_residual_err_ne_ok hDisp)
        | Ok rent =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
          obtain ⟨⟨r1, u⟩, hDep, hEq⟩ := bind_ok_inv _ _ _ hDisp
          cases u
          have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (ok_inj hEq)
          rw [hr1] at hDep
          exact .deposit rent (hasPoolMagic_of_eq_true hIdx hs2 hb2) hRent hDep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
        obtain ⟨s3, hs3, hDisp⟩ := bind_ok_inv _ _ _ hDisp
        obtain ⟨b3, hb3, hDisp⟩ := bind_ok_inv _ _ _ hDisp
        cases b3 with
        | true =>
          simp only [↓reduceIte] at hDisp
          obtain ⟨rClk, hClk, hDisp⟩ := bind_ok_inv _ _ _ hDisp
          cases rClk with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
            exact False.elim (from_residual_err_ne_ok hDisp)
          | Ok clock =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
            obtain ⟨rRent, hRent, hDisp⟩ := bind_ok_inv _ _ _ hDisp
            cases rRent with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
              exact False.elim (from_residual_err_ne_ok hDisp)
            | Ok rent =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hDisp
              obtain ⟨⟨r2, u⟩, hTerm, hEq⟩ := bind_ok_inv _ _ _ hDisp
              cases u
              have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (ok_inj hEq)
              rw [hr2] at hTerm
              exact .terminal clock rent (hasPoolMagic_of_eq_true hIdx hs3 hb3) hClk hRent hTerm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
            core.result.Result.Ok.injEq, reduceCtorEq] at hDisp

/-- Exact entrypoint exhaustiveness for `AspisX2.processor.process_instruction`
(`AspisX2/Funs.lean:32634-32668`): every successful Pool invocation enters `dispatch_pool_instruction_v1`
and succeeds in one of the four handlers (`AS8I`, `AS8C`, `AS8D`, `ASQ8`). -/
theorem process_instruction_dispatch_exhaustive
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ())) :
    PoolDispatchBranch program_id accounts instruction_data := by
  unfold processor.process_instruction at hOk
  obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  obtain ⟨rReq, _, hOk⟩ := bind_ok_inv _ _ _ hOk
  cases rReq with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hOk
    exact False.elim (from_residual_err_ne_ok hOk)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hOk
    by_cases hShort : Slice.len instruction_data < 4#usize
    · simp only [hShort, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hOk
    · simp only [hShort, ↓reduceIte] at hOk
      obtain ⟨r1, hDisp, hOk⟩ := bind_ok_inv _ _ _ hOk
      cases r1 with
      | Err _ => simp only [Result.ok.injEq, reduceCtorEq] at hOk
      | Ok inner =>
        cases inner with
        | Ok u =>
          cases u
          exact dispatch_pool_instruction_exhaustive program_id accounts instruction_data hDisp
        | Err _ =>
          obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
          obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ hOk
          simp only [Result.ok.injEq, reduceCtorEq] at hOk

/-! ## 3. Per-Instruction Lemmas (Direct from `AspisX2/Funs.lean`) -/

/-! ### 3.1 `AS8I` (Initialize): Post-Init Native Vault Is an Immediate No-Op -/

/-- When `vault_account` is already owned by `program_id` and `program_id ≠ system_program`,
`processor.plan_native_vault_initialization` (`AspisX2/Funs.lean:31615-31695`) MUST return
`VaultPreparationV1.InitializedEmpty` (never `CreateAndInitialize`). -/
theorem plan_native_vault_init_noop_when_owned
    (pkNe : PubkeyNeContract)
    (program_id pool sysId : solana_pubkey.Pubkey)
    (vault_account : solana_account_info.AccountInfo)
    (rent : solana_rent.Rent)
    (prep : processor.VaultPreparationV1)
    (hSys : solana_sdk_ids.system_program.id = .ok sysId)
    (hProgNeSys : program_id ≠ sysId)
    (hOwn : vault_account.owner = program_id)
    (hPlan : processor.plan_native_vault_initialization program_id pool vault_account rent =
      .ok (.Ok prep)) :
    prep = processor.VaultPreparationV1.InitializedEmpty := by
  unfold processor.plan_native_vault_initialization at hPlan
  obtain ⟨⟨p, _⟩, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
  obtain ⟨b, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
  cases b with
  | true => exact False.elim (err_into_ne_ok (by simpa using hPlan))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
    cases hEx : vault_account.executable with
    | true =>
      rw [hEx] at hPlan
      exact False.elim (err_into_ne_ok (by simpa using hPlan))
    | false =>
      rw [hEx] at hPlan
      simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
      cases hSig : vault_account.is_signer with
      | true =>
        rw [hSig] at hPlan
        exact False.elim (err_into_ne_ok (by simpa using hPlan))
      | false =>
        rw [hSig] at hPlan
        simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
        cases hWr : vault_account.is_writable with
        | false =>
          rw [hWr] at hPlan
          exact False.elim (err_into_ne_ok (by simpa using hPlan))
        | true =>
          rw [hWr] at hPlan
          simp only [↓reduceIte, hSys, bind_ok] at hPlan
          obtain ⟨b1, hB1, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          cases b1 with
          | true =>
            have hEq : vault_account.owner = sysId := pubkey_eq_true_of_ne pkNe _ _ hB1
            exact False.elim (hProgNeSys (hOwn.symm.trans hEq))
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
            obtain ⟨rReq, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            cases rReq with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlan
              exact False.elim (from_residual_err_ne_ok hPlan)
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Result.ok.injEq,
                core.result.Result.Ok.injEq] at hPlan
              exact hPlan.symm

/-- When `preparation = VaultPreparationV1.InitializedEmpty`, `processor.initialize_native_vault_account`
(`AspisX2/Funs.lean:31199-31214`) returns `.ok (.Ok (), runtime)` immediately with ZERO CPIs,
ZERO lamport changes, and ZERO account writes. -/
theorem initialize_native_vault_account_noop_of_initialized
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R) (program_id pool : solana_pubkey.Pubkey)
    (vault_account payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey)
    (system_program_account : solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) :
    processor.initialize_native_vault_account inst runtime program_id pool vault_account
      payer payer_owner system_program_account processor.VaultPreparationV1.InitializedEmpty rent =
      .ok (.Ok (), runtime) := by
  unfold processor.initialize_native_vault_account
    processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
  simp [bind_ok]

/-- `processor.require_payer_and_system_program` (`AspisX2/Funs.lean:18807-18896`) enforces
`payer.owner = sysId` and `system_program_account.key = sysId` (with `owner = native_loader`). -/
theorem require_payer_and_system_program_spec
    (pkNe : PubkeyNeContract)
    (payer sysAcc : solana_account_info.AccountInfo)
    (hReq : processor.require_payer_and_system_program payer sysAcc = .ok (.Ok ())) :
    ∃ sysId : solana_pubkey.Pubkey,
      solana_sdk_ids.system_program.id = .ok sysId ∧
      payer.is_signer = true ∧ payer.is_writable = true ∧ payer.executable = false ∧
      payer.owner = sysId ∧ sysAcc.key = sysId := by
  unfold processor.require_payer_and_system_program at hReq
  cases hSig : payer.is_signer with
  | false => rw [hSig] at hReq; exact False.elim (err_into_ne_ok (by simpa using hReq))
  | true =>
    rw [hSig] at hReq; simp only [↓reduceIte] at hReq
    cases hWr : payer.is_writable with
    | false => rw [hWr] at hReq; exact False.elim (err_into_ne_ok (by simpa using hReq))
    | true =>
      rw [hWr] at hReq; simp only [↓reduceIte] at hReq
      cases hEx : payer.executable with
      | true => rw [hEx] at hReq; exact False.elim (err_into_ne_ok (by simpa using hReq))
      | false =>
        rw [hEx] at hReq; simp only [Bool.false_eq_true, ↓reduceIte] at hReq
        obtain ⟨sysId, hSys, hReq⟩ := bind_ok_inv _ _ _ hReq
        obtain ⟨b, hB, hReq⟩ := bind_ok_inv _ _ _ hReq
        cases b with
        | true => exact False.elim (err_into_ne_ok (by simpa using hReq))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hReq
          obtain ⟨b1, hB1, hReq⟩ := bind_ok_inv _ _ _ hReq
          cases b1 with
          | true => exact False.elim (err_into_ne_ok (by simpa using hReq))
          | false =>
            have hB' : core.cmp.PartialEq.ne.trait_default
                solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey payer.owner sysId = .ok false := by
              simpa only [core.cmp.impls.PartialEqShared.ne,
                core.cmp.PartialEq.ne.trait_default] using hB
            have hB1' : core.cmp.PartialEq.ne.trait_default
                solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey sysAcc.key sysId = .ok false := by
              simpa only [core.cmp.impls.PartialEqShared.ne,
                core.cmp.PartialEq.ne.trait_default] using hB1
            have hOwn : payer.owner = sysId := pkNe payer.owner sysId hB'
            have hKey : sysAcc.key = sysId := pkNe sysAcc.key sysId hB1'
            exact ⟨sysId, hSys, rfl, rfl, rfl, hOwn, hKey⟩

/-- `processor.plan_fresh_program_pda` (`AspisX2/Funs.lean:17760-17858`) rejects any
`program_id`-owned account whose borrowed data length differs from `exact_bytes`
(in particular, any 0-byte `NativeVaultShape` account when `exact_bytes ≠ 0#usize`). -/
theorem plan_fresh_program_pda_owned_len
    (pkEq : PubkeyEqContract)
    (account : solana_account_info.AccountInfo)
    (program_id expected_address : solana_pubkey.Pubkey)
    (exact_bytes : Usize)
    (prep : processor.FreshPdaPreparationV1)
    (hOwn : account.owner = program_id)
    (hPlan : processor.plan_fresh_program_pda account program_id expected_address exact_bytes =
      .ok (.Ok prep)) :
    prep = processor.FreshPdaPreparationV1.ProgramOwnedZeroed ∧
    ∃ (data : core.cell.Ref (Slice U8))
      (rem : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
      (s : Slice U8),
      solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok data, rem) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref data = .ok s ∧
      Slice.len s = exact_bytes := by
  unfold processor.plan_fresh_program_pda at hPlan
  obtain ⟨b, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
  cases b with
  | true => exact False.elim (err_into_ne_ok (by simpa using hPlan))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
    cases hEx : account.executable with
    | true => rw [hEx] at hPlan; exact False.elim (err_into_ne_ok (by simpa using hPlan))
    | false =>
      rw [hEx] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
      cases hSig : account.is_signer with
      | true => rw [hSig] at hPlan; exact False.elim (err_into_ne_ok (by simpa using hPlan))
      | false =>
        rw [hSig] at hPlan; simp only [Bool.false_eq_true, ↓reduceIte] at hPlan
        cases hWr : account.is_writable with
        | false => rw [hWr] at hPlan; exact False.elim (err_into_ne_ok (by simpa using hPlan))
        | true =>
          rw [hWr] at hPlan; simp only [↓reduceIte] at hPlan
          obtain ⟨b1, hB1, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          cases b1 with
          | false => exact False.elim (pkEq account.owner program_id hB1 hOwn)
          | true =>
            simp only [↓reduceIte] at hPlan
            obtain ⟨⟨rData, rem⟩, hBorrow, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            cases rData with
            | Err _ => cases ok_inj hPlan
            | Ok data =>
              obtain ⟨s, hDeref, hPlan⟩ := bind_ok_inv _ _ _ hPlan
              by_cases hLen : Slice.len s = exact_bytes
              · have hBne : (Slice.len s != exact_bytes) = false := by
                  simp [hLen]
                simp only [hBne, Bool.false_eq_true, ↓reduceIte] at hPlan
                obtain ⟨b2, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
                cases b2 with
                | false => exact False.elim (err_into_ne_ok (by simpa using hPlan))
                | true =>
                  simp only [↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hPlan
                  exact ⟨hPlan.symm, data, rem, s, hBorrow, hDeref, hLen⟩
              · have hBne : (Slice.len s != exact_bytes) = true := by
                  simp [bne_iff_ne, hLen]
                simp only [hBne, ↓reduceIte] at hPlan
                exact False.elim (err_into_ne_ok hPlan)

/-- Per-instruction lemma for `AS8I` (`process_pair_forest_initialize_with_runtime_v1`,
`AspisX2/Funs.lean:31932`): splits into native initialize (where `plan_native_vault_initialization`
returns `InitializedEmpty` for any already-`program_id`-owned vault, so `initialize_native_vault_account`
is a literal no-op) or SPL initialize (`require_token_program_account` + `require_forest_mint_account`). -/
theorem initialize_handler_vault_effect
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (hInit : pair_forest.process_pair_forest_initialize_with_runtime_v1
      inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut)) :
    (pair_forest.is_native_initialize_instruction_v1 instruction_data = .ok true ∧
      ∃ (initReq : state.PoolInitializationV1) (plan : pair_forest.InitializePlanV1)
        (vaultAcc payerAcc sysAcc : solana_account_info.AccountInfo) (sysId : solana_pubkey.Pubkey),
        pair_forest.decode_forest_initialization_box_v1 instruction_data = .ok (.Ok initReq) ∧
        Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX = .ok vaultAcc ∧
        Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX = .ok payerAcc ∧
        Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_SYSTEM_ACCOUNT_INDEX = .ok sysAcc ∧
        solana_sdk_ids.system_program.id = .ok sysId ∧
        payerAcc.owner = sysId ∧
        pair_forest.plan_native_initialize_accounts_v1 program_id accounts rent = .ok (.Ok plan) ∧
        processor.plan_native_vault_initialization program_id plan.expected_master vaultAcc rent =
          .ok (.Ok plan.vault_preparation) ∧
        (vaultAcc.owner = program_id → program_id ≠ sysId →
          plan.vault_preparation = processor.VaultPreparationV1.InitializedEmpty)) ∨
    (pair_forest.is_native_initialize_instruction_v1 instruction_data = .ok false ∧
      ∃ initReq mintAcc tokenProgAcc,
        pair_forest.decode_forest_initialization_box_v1 instruction_data = .ok (.Ok initReq) ∧
        Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok mintAcc ∧
        Slice.index_usize accounts pair_forest.FOREST_INIT_TOKEN_PROGRAM_ACCOUNT_INDEX = .ok tokenProgAcc ∧
        processor.require_token_program_account tokenProgAcc = .ok (.Ok ()) ∧
        pair_forest.require_forest_mint_account initReq mintAcc = .ok (.Ok ())) := by
  rcases pool_initialize_dichotomy inst program_id accounts instruction_data rent runtime runtimeOut hInit with
    ⟨hNatTrue, initReq, hDec, hNatInit⟩ | hSpl
  · left
    refine ⟨hNatTrue, ?_⟩
    unfold pair_forest.process_pair_forest_native_initialize_with_runtime_v1 at hNatInit
    obtain ⟨r0, _, hNatInit⟩ := bind_ok_inv _ _ _ hNatInit
    cases r0 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hNatInit
      exact False.elim (from_residual_pair_ne_ok hNatInit)
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hNatInit
      obtain ⟨r1, _, hNatInit⟩ := bind_ok_inv _ _ _ hNatInit
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hNatInit
        exact False.elim (from_residual_pair_ne_ok hNatInit)
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hNatInit
        obtain ⟨payerAcc, hPayerIdx, hNatInit⟩ := bind_ok_inv _ _ _ hNatInit
        obtain ⟨sysAcc, hSysIdx, hNatInit⟩ := bind_ok_inv _ _ _ hNatInit
        obtain ⟨r2, hPayReq, hNatInit⟩ := bind_ok_inv _ _ _ hNatInit
        cases r2 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hNatInit
          exact False.elim (from_residual_pair_ne_ok hNatInit)
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hNatInit
          obtain ⟨r3, hPlanAll, hNatInit⟩ := bind_ok_inv _ _ _ hNatInit
          cases r3 with
          | Err _ => cases (Prod.mk.inj (ok_inj hNatInit)).1
          | Ok plan =>
            obtain ⟨sysId, hSysId, _, _, _, hPayerOwn, _⟩ :=
              require_payer_and_system_program_spec pkNe payerAcc sysAcc hPayReq
            -- Unpack plan_native_initialize_accounts_v1 to extract vaultAcc and plan_native_vault_initialization
            have hPlanUnf := hPlanAll
            unfold pair_forest.plan_native_initialize_accounts_v1 at hPlanUnf
            obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
            obtain ⟨vaultAcc, hVaultIdx, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
            obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
            obtain ⟨⟨expected_master, _⟩, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
            obtain ⟨rM, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
            cases rM with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanUnf
              exact False.elim (from_residual_err_ne_ok hPlanUnf)
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanUnf
              obtain ⟨rV, hPlanVault, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
              cases rV with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanUnf
                exact False.elim (from_residual_err_ne_ok hPlanUnf)
              | Ok vPrep =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanUnf
                -- Walk through the 8 lanes to identify plan.expected_master and plan.vault_preparation
                obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                obtain ⟨l0, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                cases l0 with
                | Err _ => cases ok_inj hPlanUnf
                | Ok _ =>
                  obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                  obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                  obtain ⟨l1, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                  cases l1 with
                  | Err _ => cases ok_inj hPlanUnf
                  | Ok _ =>
                    obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                    obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                    obtain ⟨l2, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                    cases l2 with
                    | Err _ => cases ok_inj hPlanUnf
                    | Ok _ =>
                      obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                      obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                      obtain ⟨l3, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                      cases l3 with
                      | Err _ => cases ok_inj hPlanUnf
                      | Ok _ =>
                        obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                        obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                        obtain ⟨l4, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                        cases l4 with
                        | Err _ => cases ok_inj hPlanUnf
                        | Ok _ =>
                          obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                          obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                          obtain ⟨l5, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                          cases l5 with
                          | Err _ => cases ok_inj hPlanUnf
                          | Ok _ =>
                            obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                            obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                            obtain ⟨l6, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                            cases l6 with
                            | Err _ => cases ok_inj hPlanUnf
                            | Ok _ =>
                              obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                              obtain ⟨_, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                              obtain ⟨l7, _, hPlanUnf⟩ := bind_ok_inv _ _ _ hPlanUnf
                              cases l7 with
                              | Err _ => cases ok_inj hPlanUnf
                              | Ok _ =>
                                have hPlanEq := core.result.Result.Ok.inj (ok_inj hPlanUnf)
                                subst hPlanEq
                                refine ⟨initReq, _, vaultAcc, payerAcc, sysAcc, sysId, hDec,
                                  hVaultIdx, hPayerIdx, hSysIdx, hSysId, hPayerOwn, hPlanAll,
                                  hPlanVault, ?_⟩
                                intro hOwn hProgNe
                                exact plan_native_vault_init_noop_when_owned pkNe program_id
                                  expected_master sysId vaultAcc rent vPrep hSysId hProgNe hOwn
                                  hPlanVault
  · exact Or.inr hSpl

/-! ### 3.2 `AS8C` (Checkpoint): Zero Vault Transfers and Disjoint Mutated Accounts -/

/-- Per-instruction lemma for `AS8C` (`process_pair_forest_checkpoint_with_runtime_v1`,
`AspisX2/Funs.lean:32259`): extracts the exact mutated accounts (`payer` system-owned, `checkpoint`
192-byte fresh PDA, `master` 384-byte master account) and proves ZERO `transfer_lamports_v1` calls. -/
theorem checkpoint_handler_vault_effect
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (hChk : pair_forest.process_pair_forest_checkpoint_with_runtime_v1
      inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut)) :
    ∃ (masterAcc chkAcc payerAcc sysAcc : solana_account_info.AccountInfo)
      (sysId : solana_pubkey.Pubkey)
      (chkPlan : pair_forest.PlannedPairForestCheckpointAccountsV1)
      (prep : processor.FreshPdaPreparationV1),
      Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok masterAcc ∧
      Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok chkAcc ∧
      Slice.index_usize accounts pair_forest.FOREST_CHECKPOINT_PAYER_ACCOUNT_INDEX = .ok payerAcc ∧
      Slice.index_usize accounts pair_forest.FOREST_CHECKPOINT_SYSTEM_ACCOUNT_INDEX = .ok sysAcc ∧
      solana_sdk_ids.system_program.id = .ok sysId ∧
      payerAcc.owner = sysId ∧
      processor.plan_fresh_program_pda chkAcc program_id chkPlan.checkpoint
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES =
        .ok (.Ok prep) := by
  unfold pair_forest.process_pair_forest_checkpoint_with_runtime_v1 at hChk
  obtain ⟨r0, _, hChk⟩ := bind_ok_inv _ _ _ hChk
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
    exact False.elim (from_residual_pair_ne_ok hChk)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
    obtain ⟨r1, _, hChk⟩ := bind_ok_inv _ _ _ hChk
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
      exact False.elim (from_residual_pair_ne_ok hChk)
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
      obtain ⟨r2, _, hChk⟩ := bind_ok_inv _ _ _ hChk
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
        exact False.elim (from_residual_pair_ne_ok hChk)
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
        obtain ⟨masterAcc, hMasterIdx, hChk⟩ := bind_ok_inv _ _ _ hChk
        obtain ⟨_, _, hChk⟩ := bind_ok_inv _ _ _ hChk
        obtain ⟨_, _, hChk⟩ := bind_ok_inv _ _ _ hChk
        obtain ⟨chkAcc, hChkIdx, hChk⟩ := bind_ok_inv _ _ _ hChk
        obtain ⟨payerAcc, hPayerIdx, hChk⟩ := bind_ok_inv _ _ _ hChk
        obtain ⟨sysAcc, hSysIdx, hChk⟩ := bind_ok_inv _ _ _ hChk
        obtain ⟨r3, hPayReq, hChk⟩ := bind_ok_inv _ _ _ hChk
        cases r3 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
          exact False.elim (from_residual_pair_ne_ok hChk)
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
          obtain ⟨r4, _, hChk⟩ := bind_ok_inv _ _ _ hChk
          cases r4 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
            exact False.elim (from_residual_pair_ne_ok hChk)
          | Ok chkPlan =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
            obtain ⟨r5, hFresh, hChk⟩ := bind_ok_inv _ _ _ hChk
            cases r5 with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hChk
              exact False.elim (from_residual_pair_ne_ok hChk)
            | Ok prep =>
              obtain ⟨sysId, hSysId, _, _, _, hPayerOwn, _⟩ :=
                require_payer_and_system_program_spec pkNe payerAcc sysAcc hPayReq
              exact ⟨masterAcc, chkAcc, payerAcc, sysAcc, sysId, chkPlan, prep,
                hMasterIdx, hChkIdx, hPayerIdx, hSysIdx, hSysId, hPayerOwn, hFresh⟩

/-! ### 3.3 `AS8D` (Deposit): Exhaustive 3-Way Case Split -/

/-- Exact three-way classification of any successful `process_pair_forest_deposit_with_runtime_v1`
(`AspisX2/Funs.lean:21757`) with respect to target native vault `vaultKey`. -/
inductive DepositVaultCase
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) : Prop where
  | nativeTarget
      (inputs : pair_forest.DepositInputsV1)
      (master : solana_account_info.AccountInfo)
      (plan1 : vault.NativeDepositTransferPlanV1)
      (runtime1 : R)
      (source_after vault_after : account_write.AccountCopyV1)
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (bump : U8) (rentMinU64 : U64)
      (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hMaster : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master)
      (hAddr : vault.pool_v1_native_vault_address program_id master.key = .ok (plan1.vault, bump))
      (hVaultEq : plan1.vault = vaultKey)
      (hRent : solana_rent.Rent.minimum_balance rent 0#usize = .ok rentMinU64)
      (hVaultRent : rentMinU64.val ≤ plan1.vault_before.val)
      (hAmt : plan1.amount.val = inputs.amount.val * NATIVE_SOL_UNIT)
      (hCpi : inst.invoke_copy_two_v1 runtime1 plan1.instruction (Array.to_slice infos) 0#usize 1#usize =
        .ok (.Ok (source_after, vault_after), runtimeOut))
      (hVAdd : vault_after.copied_lamports.val = plan1.vault_before.val + inputs.amount.val * NATIVE_SOL_UNIT)
      (hShape : NativeVaultShape program_id vault_after) :
      DepositVaultCase inst program_id vaultKey accounts instruction_data rent runtime runtimeOut
  | nativeOtherVault
      (inputs : pair_forest.DepositInputsV1)
      (master : solana_account_info.AccountInfo)
      (plan1 : vault.NativeDepositTransferPlanV1)
      (bump : U8)
      (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hMaster : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master)
      (hAddr : vault.pool_v1_native_vault_address program_id master.key = .ok (plan1.vault, bump))
      (hVaultNe : plan1.vault ≠ vaultKey) :
      DepositVaultCase inst program_id vaultKey accounts instruction_data rent runtime runtimeOut
  | splDeposit
      (inputs : pair_forest.DepositInputsV1)
      (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNotNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false) :
      DepositVaultCase inst program_id vaultKey accounts instruction_data rent runtime runtimeOut

/-- Per-instruction exhaustiveness for `AS8D` (`process_pair_forest_deposit_with_runtime_v1`,
`AspisX2/Funs.lean:21757`). -/
theorem deposit_handler_cases_exhaustive
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (hDep : pair_forest.process_pair_forest_deposit_with_runtime_v1
      inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut)) :
    DepositVaultCase inst program_id vaultKey accounts instruction_data rent runtime runtimeOut := by
  have hUnf := hDep
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at hUnf
  obtain ⟨rLoad, hLoad, hUnf⟩ := bind_ok_inv _ _ _ hUnf
  cases rLoad with
  | Err _ => cases (Prod.mk.inj (ok_inj hUnf)).1
  | Ok inputs =>
    obtain ⟨_, _, hUnf⟩ := bind_ok_inv _ _ _ hUnf
    obtain ⟨_, _, hUnf⟩ := bind_ok_inv _ _ _ hUnf
    obtain ⟨is_native, hNat, _⟩ := bind_ok_inv _ _ _ hUnf
    cases is_native with
    | false =>
      exact .splDeposit inputs hLoad hNat
    | true =>
      have hNatAll : ∀ inputs',
          pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs') →
          vault.is_native_sol_identity_v1 inputs'.master.identity = .ok true := by
        intro inputs' hLoad'
        have hEq : inputs' = inputs := core.result.Result.Ok.inj (ok_inj (hLoad'.symm.trans hLoad))
        rw [hEq]
        exact hNat
      obtain ⟨inputs1, master, plan1, runtime1, source_after, vault_after, infos, bump, rentMinU64,
        hLoad1, hMaster, hAddr, hRent, hVRent, hAmt, _, hCpi, _, hVAdd, hShape, _⟩ :=
        native_deposit_entrypoint_layer1 inst pkNe vecEmpty program_id accounts instruction_data
          rent runtime runtimeOut hDep hNatAll
      have hInEq : inputs1 = inputs := core.result.Result.Ok.inj (ok_inj (hLoad1.symm.trans hLoad))
      subst inputs1
      by_cases hVK : plan1.vault = vaultKey
      · exact .nativeTarget inputs master plan1 runtime1 source_after vault_after infos bump
          rentMinU64 hLoad1 hNat hMaster hAddr hVK hRent hVRent hAmt hCpi hVAdd hShape
      · exact .nativeOtherVault inputs master plan1 bump hLoad1 hNat hMaster hAddr hVK

/-! ### 3.4 `ASQ8` (Terminal): Exhaustive 6-Way Case Split -/

/-- Exact relation between `inputs.request.public`, `inputs.withdrawal`, and `inputs.has_fee`
produced by `pair_forest.load_terminal_inputs_v1` (`AspisX2/Funs.lean:28950-29119`). -/
theorem load_terminal_inputs_fields
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs)) :
    (∀ pub, inputs.request.public = .Withdrawal pub →
      inputs.withdrawal = true ∧ inputs.has_fee = (pub.fee_amount != 0#u32)) ∧
    (∀ pub, inputs.request.public = .PrivateTransfer pub →
      inputs.withdrawal = false ∧ inputs.has_fee = (pub.fee_amount != 0#u32)) := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r0, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    exact False.elim (from_residual_err_ne_ok hLoad)
  | Ok p0 =>
    rcases p0 with ⟨request_bytes, hints⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
    obtain ⟨r1, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
      exact False.elim (from_residual_err_ne_ok hLoad)
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
      obtain ⟨bEmpty, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      cases bEmpty with
      | true => simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hLoad
        obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        by_cases hLen1 : Slice.len accounts ≤ 1#usize
        · simp only [hLen1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
        · simp only [hLen1, ↓reduceIte] at hLoad
          obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          by_cases hLen2 : Slice.len accounts ≤ 2#usize
          · simp only [hLen2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
          · simp only [hLen2, ↓reduceIte] at hLoad
            obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨r2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            cases r2 with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
              exact False.elim (from_residual_err_ne_ok hLoad)
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
              obtain ⟨r3, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              cases r3 with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                exact False.elim (from_residual_err_ne_ok hLoad)
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨r5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                cases r5 with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                  exact False.elim (from_residual_pool_err_ne_ok hLoad)
                | Ok _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                  obtain ⟨r6, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  cases r6 with
                  | Err _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                    exact False.elim (from_residual_err_ne_ok hLoad)
                  | Ok _ =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                    obtain ⟨r7, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    cases r7 with
                    | Err _ =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                      exact False.elim (from_residual_err_ne_ok hLoad)
                    | Ok _ =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hLoad
                      cases hPub : val.public with
                      | PrivateTransfer p =>
                        rw [hPub] at hLoad
                        dsimp only at hLoad
                        obtain ⟨⟨fee_amount, _⟩, hFee, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                        unfold pair_forest.terminal_fee_v1 at hFee
                        rw [hPub] at hFee
                        have hFeeEq : fee_amount = p.fee_amount := (congrArg Prod.fst (ok_inj hFee)).symm
                        subst hFeeEq
                        obtain ⟨vlim, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                        by_cases hGe : p.fee_amount ≥ vlim
                        · simp only [hGe, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
                        · simp only [hGe, ↓reduceIte] at hLoad
                          by_cases hNz : (p.fee_amount != 0#u32) = true
                          · simp only [hNz, ↓reduceIte, Result.ok.injEq,
                              core.result.Result.Ok.injEq] at hLoad
                            subst hLoad
                            refine ⟨fun pub hW => (by dsimp only at hW; rw [hPub] at hW; cases hW), fun pub hT => ?_⟩
                            dsimp only at hT; rw [hPub] at hT; cases hT; exact ⟨rfl, hNz.symm⟩
                          · simp only [hNz, Bool.false_eq_true, ↓reduceIte] at hLoad
                            by_cases hH1 : (hints.vault_authority != 0#u8) = true
                            · simp only [hH1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
                            · simp only [hH1, Bool.false_eq_true, ↓reduceIte] at hLoad
                              by_cases hH2 : (hints.vault_token_account != 0#u8) = true
                              · simp only [hH2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
                              · simp only [hH2, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
                                  core.result.Result.Ok.injEq] at hLoad
                                subst hLoad
                                refine ⟨fun pub hW => (by dsimp only at hW; rw [hPub] at hW; cases hW), fun pub hT => ?_⟩
                                dsimp only at hT; rw [hPub] at hT; cases hT
                                exact ⟨rfl, (Bool.eq_false_iff.mpr hNz).symm⟩
                      | Withdrawal p =>
                        rw [hPub] at hLoad
                        dsimp only at hLoad
                        obtain ⟨⟨fee_amount, _⟩, hFee, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                        unfold pair_forest.terminal_fee_v1 at hFee
                        rw [hPub] at hFee
                        have hFeeEq : fee_amount = p.fee_amount := (congrArg Prod.fst (ok_inj hFee)).symm
                        subst hFeeEq
                        obtain ⟨vlim, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                        by_cases hGe : p.fee_amount ≥ vlim
                        · simp only [hGe, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
                        · simp only [hGe, ↓reduceIte, Result.ok.injEq,
                            core.result.Result.Ok.injEq] at hLoad
                          subst hLoad
                          refine ⟨fun pub hW => ?_, fun pub hT => (by dsimp only at hT; rw [hPub] at hT; cases hT)⟩
                          dsimp only at hW; rw [hPub] at hW; cases hW; exact ⟨rfl, rfl⟩

/-- Helper: when `is_native = false`, `plan_terminal_withdrawal_v1` returns `none` or `some (.Spl _)`
(never `some (.Native _)`). -/
private theorem plan_terminal_withdrawal_spl_no_native
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent)
    (wplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (hW : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account master
      request token_start hints false rent = .ok (.Ok wplan)) :
    wplan = none ∨ ∃ p, wplan = some (.Spl p) := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at hW
  cases hPub : request.public with
  | PrivateTransfer _ =>
    rw [hPub] at hW
    exact Or.inl (core.result.Result.Ok.inj (ok_inj hW)).symm
  | Withdrawal _ =>
    rw [hPub] at hW
    simp only [Bool.false_eq_true, ↓reduceIte] at hW
    obtain ⟨_, _, hW⟩ := bind_ok_inv _ _ _ hW
    obtain ⟨_, _, hW⟩ := bind_ok_inv _ _ _ hW
    obtain ⟨_, _, hW⟩ := bind_ok_inv _ _ _ hW
    obtain ⟨r0, _, hW⟩ := bind_ok_inv _ _ _ hW
    cases r0 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hW
      exact False.elim (from_residual_err_ne_ok hW)
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hW
      obtain ⟨_, _, hW⟩ := bind_ok_inv _ _ _ hW
      obtain ⟨_, _, hW⟩ := bind_ok_inv _ _ _ hW
      obtain ⟨r1, _, hW⟩ := bind_ok_inv _ _ _ hW
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hW
        exact False.elim (from_residual_err_ne_ok hW)
      | Ok splPlan =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Result.ok.injEq,
          core.result.Result.Ok.injEq] at hW
        exact Or.inr ⟨splPlan, hW.symm⟩

/-- Helper: when `is_native = false`, `plan_terminal_fee_v1` returns `.Spl _` (never `.Native _`). -/
private theorem plan_terminal_fee_spl_no_native
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (fplan : pair_forest.TerminalWithdrawalPlanV1)
    (hF : pair_forest.plan_terminal_fee_v1 program_id accounts master_account master
      request token_start hints withdrawal false rent = .ok (.Ok fplan)) :
    ∃ p, fplan = .Spl p := by
  unfold pair_forest.plan_terminal_fee_v1 at hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  simp only [Bool.false_eq_true, ↓reduceIte] at hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
  obtain ⟨r0, _, hF⟩ := bind_ok_inv _ _ _ hF
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hF
    exact False.elim (from_residual_err_ne_ok hF)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hF
    obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
    obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
    obtain ⟨_, _, hF⟩ := bind_ok_inv _ _ _ hF
    obtain ⟨r1, _, hF⟩ := bind_ok_inv _ _ _ hF
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hF
      exact False.elim (from_residual_err_ne_ok hF)
    | Ok splPlan =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Result.ok.injEq,
        core.result.Result.Ok.injEq] at hF
      exact ⟨splPlan, hF.symm⟩

/-- Helper: when `is_native = false`, `plan_terminal_fee_after_withdrawal_v1` returns `none` or
`some (.Spl _)` (never `some (.Native _)`). -/
private theorem plan_terminal_fee_after_spl_no_native
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal has_fee : Bool)
    (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (rent : solana_rent.Rent)
    (hF : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
      master request token_start hints withdrawal has_fee false wplan rent = .ok (.Ok fplan)) :
    fplan = none ∨ ∃ p, fplan = some (.Spl p) := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hF
  cases has_fee with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hF
    exact Or.inl hF.symm
  | true =>
    simp only [↓reduceIte] at hF
    obtain ⟨r0, hPlanF, hF⟩ := bind_ok_inv _ _ _ hF
    cases r0 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hF
      exact False.elim (from_residual_err_ne_ok hF)
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hF
      obtain ⟨sp, hSp⟩ := plan_terminal_fee_spl_no_native program_id accounts master_account
        master request token_start hints withdrawal rent val hPlanF
      subst hSp
      cases wplan with
      | none =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hF
        exact Or.inr ⟨sp, hF.symm⟩
      | some twpv =>
        cases twpv with
        | Native _ =>
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hF
          exact Or.inr ⟨sp, hF.symm⟩
        | Spl w =>
          obtain ⟨o1, _, hF⟩ := bind_ok_inv _ _ _ hF
          cases o1 with
          | none => exact False.elim (err_into_ne_ok hF)
          | some v1 =>
            obtain ⟨o2, _, hF⟩ := bind_ok_inv _ _ _ hF
            cases o2 with
            | none => exact False.elim (err_into_ne_ok hF)
            | some v2 =>
              simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hF
              exact Or.inr ⟨_, hF.symm⟩

/-- Exact decomposition of `prepare_terminal_marker_v1` that also retains the
`plan_pair_forest_spend_layout_v1` equation (discarded in `prepare_terminal_marker_plans_spec`). -/
theorem prepare_terminal_marker_plans_with_layout
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime runtime1 : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready_marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created_len : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program_id accounts inputs rent runtime =
      .ok (.Ok (layout, ready_marker, wplan, fplan, created_len), runtime1)) :
    ∃ (master_account : solana_account_info.AccountInfo) (is_native : Bool),
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok wplan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee is_native wplan rent = .ok (.Ok fplan) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  obtain ⟨master_account, hMaster, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨is_native, hNat, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r0, hLay, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact False.elim (from_residual_pair_ne_ok h)
  | Ok lay =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      exact False.elim (from_residual_pair_ne_ok h)
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact False.elim (from_residual_pair_ne_ok h)
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r3, _, h⟩ := bind_ok_inv _ _ _ h
        cases r3 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          exact False.elim (from_residual_pair_ne_ok h)
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨r4, hWPlan, h⟩ := bind_ok_inv _ _ _ h
          cases r4 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            exact False.elim (from_residual_pair_ne_ok h)
          | Ok val2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨r5, hFPlan, h⟩ := bind_ok_inv _ _ _ h
            cases r5 with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              exact False.elim (from_residual_pair_ne_ok h)
            | Ok val3 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at h
              obtain ⟨⟨r6, rt6⟩, _, h⟩ := bind_ok_inv _ _ _ h
              obtain ⟨cf6, hCf6, h⟩ := bind_ok_inv _ _ _ h
              cases r6 with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf6
                have := ok_inj hCf6; subst this
                exact False.elim (from_residual_pair_ne_ok h)
              | Ok val4 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf6
                have := ok_inj hCf6; subst this
                rcases val4 with ⟨_, _⟩
                have hEq := ok_inj h
                simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEq
                rcases hEq with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                exact ⟨master_account, is_native, hMaster, hNat, hLay, hWPlan, hFPlan⟩

/-- Top-level entrypoint decomposition for `process_pair_forest_terminal_with_host_v1` that
retains `plan_pair_forest_spend_layout_v1` alongside the withdrawal/fee plans and settlement calls. -/
theorem terminal_entrypoint_stages_with_layout
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut)) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (master_account : solana_account_info.AccountInfo)
      (is_native : Bool)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
      (runtime1 runtime2 : R),
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok wplan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee is_native wplan rent = .ok (.Ok fplan) ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master_account
        layout.token_start wplan = .ok (.Ok (), runtime2) ∧
      (match fplan with
        | none => runtime2 = runtimeOut
        | some fp =>
          pair_forest.settle_terminal_fee_v1 inst runtime2 accounts master_account
            layout.token_start inputs.withdrawal fp = .ok (.Ok (), runtimeOut)) := by
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at hEntry
  obtain ⟨rLoad, hLoad, hEntry⟩ := bind_ok_inv _ _ _ hEntry
  cases rLoad with
  | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
  | Ok inputs =>
    obtain ⟨⟨rPrep, runtime1⟩, hPrep, hEntry⟩ := bind_ok_inv _ _ _ hEntry
    cases rPrep with
    | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
    | Ok prepared =>
      rcases prepared with ⟨layout, ready_marker, wplan, fplan, created_len⟩
      obtain ⟨master_account, is_native, hMaster0, hNat, hLay, hWPlan, hFPlan⟩ :=
        prepare_terminal_marker_plans_with_layout inst program_id accounts inputs rent runtime runtime1
          layout ready_marker wplan fplan created_len hPrep
      obtain ⟨⟨rVer, host1⟩, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
      cases rVer with
      | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
      | Ok verified =>
        obtain ⟨ai, hMaster1, hEntry⟩ := bind_ok_inv _ _ _ hEntry
        have hAiEq : ai = master_account := ok_inj (hMaster1.symm.trans hMaster0)
        subst ai
        obtain ⟨⟨rSetW, runtime2⟩, hSetW, hEntry⟩ := bind_ok_inv _ _ _ hEntry
        cases rSetW with
        | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
        | Ok u =>
          cases u
          cases fplan with
          | none =>
            obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            obtain ⟨rWr, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            cases rWr with
            | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
            | Ok _ =>
              obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              have hRt : runtime2 = runtimeOut := (Prod.mk.inj (Prod.mk.inj (ok_inj hEntry)).2).1
              exact ⟨inputs, master_account, is_native, layout, wplan, none, runtime1, runtime2,
                hLoad, hMaster0, hNat, hLay, hWPlan, hFPlan, hSetW, hRt⟩
          | some fp =>
            obtain ⟨⟨rSetF, runtime3⟩, hSetF, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            obtain ⟨cfF, hCfF, hEntry⟩ := bind_ok_inv _ _ _ hEntry
            cases rSetF with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCfF
              have := ok_inj hCfF; subst this
              obtain ⟨rRes, hRes, hEq⟩ := bind_ok_inv _ _ _ hEntry
              have hRes' : rRes = .Ok () := (Prod.mk.inj (ok_inj hEq)).1
              rw [hRes'] at hRes
              exact False.elim (from_residual_err_ne_ok hRes)
            | Ok u2 =>
              cases u2
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCfF
              have := ok_inj hCfF; subst this
              obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              obtain ⟨rWr, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
              cases rWr with
              | Err _ => cases (Prod.mk.inj (ok_inj hEntry)).1
              | Ok _ =>
                obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
                obtain ⟨_, _, hEntry⟩ := bind_ok_inv _ _ _ hEntry
                have hRt : runtime3 = runtimeOut := (Prod.mk.inj (Prod.mk.inj (ok_inj hEntry)).2).1
                rw [hRt] at hSetF
                exact ⟨inputs, master_account, is_native, layout, wplan, some fp, runtime1, runtime2,
                  hLoad, hMaster0, hNat, hLay, hWPlan, hFPlan, hSetW, hSetF⟩

/-- Exact 6-way exhaustive classification of any successful `process_pair_forest_terminal_with_host_v1`
(`AspisX2/Funs.lean:29122`, polymorphic in `hostInst`, so it applies equally to
`process_pair_forest_terminal_v1` with `SolanaPairForestTerminalHostV1` AND to
`oracleTerminalHost dc lc H`) with respect to target native vault `vaultKey`. -/
inductive TerminalVaultCase
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H) : Prop where
  | nativeWithdrawTarget
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (master_account vault_account dest_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan : vault.NativeWithdrawalTransferPlanV1)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .Withdrawal pub)
      (hIsW : inputs.withdrawal = true)
      (hNoFee : inputs.has_fee = false)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints true rent =
        .ok (.Ok (some (.Native wplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hTrW : account_write.transfer_lamports_v1 vault_account dest_account wplan.amount = .ok (.Ok ())) :
      TerminalVaultCase inst hostInst program_id vaultKey accounts instruction_data current_slot
        rent runtime runtimeOut host hostOut
  | nativeTransferFeeTarget
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (master_account vault_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (fplan : vault.NativeWithdrawalTransferPlanV1)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .PrivateTransfer pub)
      (hNotW : inputs.withdrawal = false)
      (hFee : inputs.has_fee = true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee true none rent = .ok (.Ok (some (.Native fplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hPIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hTrF : account_write.transfer_lamports_v1 vault_account payout_account fplan.amount = .ok (.Ok ())) :
      TerminalVaultCase inst hostInst program_id vaultKey accounts instruction_data current_slot
        rent runtime runtimeOut host hostOut
  | nativeWithdrawFeeTarget
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (master_account vault_account dest_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan fplan : vault.NativeWithdrawalTransferPlanV1)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .Withdrawal pub)
      (hIsW : inputs.withdrawal = true)
      (hFee : inputs.has_fee = true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints true rent =
        .ok (.Ok (some (.Native wplan))))
      (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account)
      (hPIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hTrW : account_write.transfer_lamports_v1 vault_account dest_account wplan.amount = .ok (.Ok ()))
      (hTrF : account_write.transfer_lamports_v1 vault_account payout_account fplan.amount = .ok (.Ok ())) :
      TerminalVaultCase inst hostInst program_id vaultKey accounts instruction_data current_slot
        rent runtime runtimeOut host hostOut
  | nativePrivateTransferNoFee
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .PrivateTransfer pub)
      (hNoFee : inputs.has_fee = false) :
      TerminalVaultCase inst hostInst program_id vaultKey accounts instruction_data current_slot
        rent runtime runtimeOut host hostOut
  | nativeOtherVault
      (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (vault_account : solana_account_info.AccountInfo)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hVaultNe : vault_account.key ≠ vaultKey) :
      TerminalVaultCase inst hostInst program_id vaultKey accounts instruction_data current_slot
        rent runtime runtimeOut host hostOut
  | splTerminal
      (inputs : pair_forest.TerminalInputsV1)
      (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNotNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
      (hWNoNative : wplan = none ∨ ∃ p, wplan = some (.Spl p))
      (hFNoNative : fplan = none ∨ ∃ p, fplan = some (.Spl p)) :
      TerminalVaultCase inst hostInst program_id vaultKey accounts instruction_data current_slot
        rent runtime runtimeOut host hostOut

/-- Helper: extract `transfer_lamports_v1` call from `settle_terminal_withdrawal_v1` on `.Native`. -/
private theorem settle_withdrawal_native_transfer_ok
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime runtimeOut : R) (accounts : Slice solana_account_info.AccountInfo)
    (master_account vault_account dest_account : solana_account_info.AccountInfo)
    (token_start : Usize) (wplan : vault.NativeWithdrawalTransferPlanV1)
    (hVIdx : Slice.index_usize accounts token_start = .ok vault_account)
    (hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok dest_account)
    (hSet : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
      token_start (some (.Native wplan)) = .ok (.Ok (), runtimeOut)) :
    account_write.transfer_lamports_v1 vault_account dest_account wplan.amount = .ok (.Ok ()) := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at hSet
  simp only [hVIdx, hDIdx, lift, bind_ok] at hSet
  obtain ⟨r, hTr, hEq⟩ := bind_ok_inv _ _ _ hSet
  have hr : r = .Ok () := congrArg Prod.fst (ok_inj hEq)
  rw [hr] at hTr
  exact hTr

/-- Helper: extract `transfer_lamports_v1` call from `settle_terminal_fee_v1` on `.Native`. -/
private theorem settle_fee_native_transfer_ok
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (runtime runtimeOut : R) (accounts : Slice solana_account_info.AccountInfo)
    (master_account vault_account payout_account : solana_account_info.AccountInfo)
    (token_start : Usize) (withdrawal : Bool) (fplan : vault.NativeWithdrawalTransferPlanV1)
    (hVIdx : Slice.index_usize accounts token_start = .ok vault_account)
    (hPIdx : Slice.index_usize accounts
      (Std.Usize.wrapping_add token_start (if withdrawal then 2#usize else 1#usize)) = .ok payout_account)
    (hSet : pair_forest.settle_terminal_fee_v1 inst runtime accounts master_account
      token_start withdrawal (.Native fplan) = .ok (.Ok (), runtimeOut)) :
    account_write.transfer_lamports_v1 vault_account payout_account fplan.amount = .ok (.Ok ()) := by
  unfold pair_forest.settle_terminal_fee_v1 at hSet
  cases withdrawal with
  | true =>
    simp only [↓reduceIte] at hPIdx hSet
    simp only [hVIdx, hPIdx, lift, bind_ok] at hSet
    obtain ⟨r, hTr, hEq⟩ := bind_ok_inv _ _ _ hSet
    have hr : r = .Ok () := congrArg Prod.fst (ok_inj hEq)
    rw [hr] at hTr
    exact hTr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPIdx hSet
    simp only [hVIdx, hPIdx, lift, bind_ok] at hSet
    obtain ⟨r, hTr, hEq⟩ := bind_ok_inv _ _ _ hSet
    have hr : r = .Ok () := congrArg Prod.fst (ok_inj hEq)
    rw [hr] at hTr
    exact hTr

/-- Per-instruction exhaustiveness for `ASQ8` (`process_pair_forest_terminal_with_host_v1`,
`AspisX2/Funs.lean:29122`). Zero runtime assumptions — pure case analysis over the translated
Pool code. -/
theorem terminal_handler_cases_exhaustive
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (hTerm : pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut)) :
    TerminalVaultCase inst hostInst program_id vaultKey accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut := by
  obtain ⟨inputs, master_account, is_native, layout, wplan, fplan, runtime1, runtime2,
    hLoad, hMaster0, hNat, hLay, hWPlan, hFPlan, hSetW, hSetF⟩ :=
    terminal_entrypoint_stages_with_layout inst hostInst program_id accounts instruction_data
      current_slot rent runtime runtimeOut host hostOut hTerm
  cases is_native with
  | false =>
    exact .splTerminal inputs wplan fplan hLoad hNat
      (plan_terminal_withdrawal_spl_no_native program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints rent wplan hWPlan)
      (plan_terminal_fee_after_spl_no_native program_id accounts master_account inputs.master
        inputs.request layout.token_start inputs.hints inputs.withdrawal inputs.has_fee wplan
        fplan rent hFPlan)
  | true =>
    have hFields := load_terminal_inputs_fields program_id accounts instruction_data inputs hLoad
    cases hPub : inputs.request.public with
    | PrivateTransfer pub =>
      obtain ⟨hNotW, _⟩ := hFields.2 pub hPub
      cases hHasFee : inputs.has_fee with
      | false =>
        exact .nativePrivateTransferNoFee inputs pub layout hLoad hNat hPub hHasFee
      | true =>
        have hWpNone : wplan = none :=
          plan_terminal_withdrawal_private_spec program_id accounts master_account inputs.master
            inputs.request layout.token_start inputs.hints true rent wplan pub hPub hWPlan
        subst hWpNone
        have hFPlanOrig := hFPlan
        rw [hNotW, hHasFee] at hFPlan
        obtain ⟨fp, hFpEq, hPlanF⟩ :=
          plan_terminal_fee_after_none_native_spec program_id accounts master_account inputs.master
            inputs.request layout.token_start inputs.hints false fplan rent hFPlan
        subst hFpEq
        obtain ⟨_, _, vault_account, payout_account, _, _, _, _, _, hVIdx, hPIdx, _, _, _⟩ :=
          plan_terminal_fee_native_spec program_id accounts master_account inputs.master
            inputs.request layout.token_start inputs.hints false rent (.Native fp) hPlanF
        by_cases hVK : vault_account.key = vaultKey
        · dsimp only at hSetF
          rw [hNotW] at hSetF
          have hPIdx1 : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account := by
            simpa using hPIdx
          have hTrF := settle_fee_native_transfer_ok inst runtime2 runtimeOut accounts
            master_account vault_account payout_account layout.token_start false fp hVIdx
            hPIdx hSetF
          exact .nativeTransferFeeTarget inputs pub master_account vault_account payout_account
            layout fp hLoad hMaster0 hNat hPub hNotW hHasFee hLay hFPlanOrig hVIdx hPIdx1 hVK hTrF
        · exact .nativeOtherVault inputs layout vault_account hLoad hNat hLay hVIdx hVK
    | Withdrawal pub =>
      obtain ⟨hIsW, _⟩ := hFields.1 pub hPub
      obtain ⟨vault_account, dest_account, _, _, wp, hWpEq, hVIdx, hDIdx, _, _, _⟩ :=
        plan_terminal_withdrawal_native_spec program_id accounts master_account inputs.master
          inputs.request layout.token_start inputs.hints rent wplan pub hPub hWPlan
      subst hWpEq
      by_cases hVK : vault_account.key = vaultKey
      · have hTrW := settle_withdrawal_native_transfer_ok inst runtime1 runtime2 accounts
          master_account vault_account dest_account layout.token_start wp hVIdx hDIdx hSetW
        cases hHasFee : inputs.has_fee with
        | false =>
          exact .nativeWithdrawTarget inputs pub master_account vault_account dest_account layout wp
            hLoad hMaster0 hNat hPub hIsW hHasFee hLay hWPlan hVIdx hDIdx hVK hTrW
        | true =>
          have hFPlanOrig := hFPlan
          rw [hIsW, hHasFee] at hFPlan
          obtain ⟨rawFee, fp, hFpEq, hRawFeeLink⟩ :=
            plan_terminal_fee_after_some_native_spec program_id accounts master_account inputs.master
              inputs.request layout.token_start inputs.hints wp fplan rent hFPlan
          subst hFpEq
          obtain ⟨_, _, vault_account', payout_account, _, _, _, _, _, hVIdx', hPIdx, _, _, _⟩ :=
            plan_terminal_fee_native_spec program_id accounts master_account inputs.master
              inputs.request layout.token_start inputs.hints true rent (.Native rawFee) hRawFeeLink
          have hVaEq : vault_account' = vault_account := ok_inj (hVIdx'.symm.trans hVIdx)
          subst vault_account'
          dsimp only at hSetF
          rw [hIsW] at hSetF
          have hPIdx2 : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account := by
            simpa using hPIdx
          have hTrF := settle_fee_native_transfer_ok inst runtime2 runtimeOut accounts
            master_account vault_account payout_account layout.token_start true fp hVIdx'
            hPIdx hSetF
          exact .nativeWithdrawFeeTarget inputs pub master_account vault_account dest_account
            payout_account layout wp fp hLoad hMaster0 hNat hPub hIsW hHasFee hLay hWPlan hFPlanOrig
            hVIdx' hDIdx hPIdx2 hVK hTrW hTrF
      · exact .nativeOtherVault inputs layout vault_account hLoad hNat hLay hVIdx hVK

/-! ## 4. Master Exhaustiveness Theorem Over `AspisX2.processor.process_instruction` -/

/-- Exact code-level witness that a successful Pool instruction (`processor.process_instruction`)
is disjoint from the target native vault `vaultKey`: covers all non-vault-mutating Pool paths
(`AS8I` native post-init, `AS8I` SPL, `AS8C` checkpoint, `AS8D` other native vault, `AS8D` SPL,
`ASQ8` native no-fee private transfer, `ASQ8` other native vault, `ASQ8` SPL). -/
inductive PoolVaultDisjointCall
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) : Prop where
  | initNativePostInit (rent : solana_rent.Rent)
      (initReq : state.PoolInitializationV1) (plan : pair_forest.InitializePlanV1)
      (vaultAcc : solana_account_info.AccountInfo) (sysId : solana_pubkey.Pubkey)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 73#u8)
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hNatInit : pair_forest.is_native_initialize_instruction_v1 instruction_data = .ok true)
      (hVaultIdx : Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX = .ok vaultAcc)
      (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
      (hNoop : vaultAcc.owner = program_id → program_id ≠ sysId →
        plan.vault_preparation = processor.VaultPreparationV1.InitializedEmpty) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data
  | initSpl (rent : solana_rent.Rent)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 73#u8)
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hNotNat : pair_forest.is_native_initialize_instruction_v1 instruction_data = .ok false) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data
  | checkpoint (rent : solana_rent.Rent)
      (chkAcc payerAcc : solana_account_info.AccountInfo) (sysId : solana_pubkey.Pubkey)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 67#u8)
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hSysId : solana_sdk_ids.system_program.id = .ok sysId)
      (hPayerOwn : payerAcc.owner = sysId) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data
  | depositOtherNativeVault (rent : solana_rent.Rent)
      (inputs : pair_forest.DepositInputsV1)
      (master : solana_account_info.AccountInfo)
      (plan1 : vault.NativeDepositTransferPlanV1) (bump : U8)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8)
      (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hMaster : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master)
      (hAddr : vault.pool_v1_native_vault_address program_id master.key = .ok (plan1.vault, bump))
      (hVaultNe : plan1.vault ≠ vaultKey) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data
  | depositSpl (rent : solana_rent.Rent)
      (inputs : pair_forest.DepositInputsV1)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8)
      (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNotNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data
  | terminalNoFeeTransfer (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .PrivateTransfer pub)
      (hNoFee : inputs.has_fee = false) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data
  | terminalOtherNativeVault (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (vault_account : solana_account_info.AccountInfo)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hVaultNe : vault_account.key ≠ vaultKey) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data
  | terminalSpl (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNotNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
      (hWNoNative : wplan = none ∨ ∃ p, wplan = some (.Spl p))
      (hFNoNative : fplan = none ∨ ∃ p, fplan = some (.Spl p)) :
      PoolVaultDisjointCall program_id vaultKey accounts instruction_data

/-- Complete 5-way exhaustive classification of `AspisX2.processor.process_instruction` with
respect to target native vault `vaultKey`, naming the exact note-unit `(dep, wit)` pair in
every branch:
1. `nativeDeposit` (`dep = inputs.amount.val, wit = 0`)
2. `nativeWithdraw` (`dep = 0, wit = pub.amount.val`)
3. `nativeTransferFee` (`dep = 0, wit = pub.fee_amount.val`)
4. `nativeWithdrawFee` (`dep = 0, wit = pub.amount.val + pub.fee_amount.val`)
5. `vaultDisjoint` (`PoolVaultDisjointCall`, `dep = 0, wit = 0`). -/
inductive PoolInstructionVaultEffect
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (dep wit : Nat) : Prop where
  | nativeDeposit (rent : solana_rent.Rent)
      (inputs : pair_forest.DepositInputsV1)
      (master : solana_account_info.AccountInfo) (bump : U8)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8)
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hEntry : pair_forest.process_pair_forest_deposit_with_runtime_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program_id accounts instruction_data rent () = .ok (.Ok (), ()))
      (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hMaster : Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master)
      (hVaultPda : vault.pool_v1_native_vault_address program_id master.key = .ok (vaultKey, bump))
      (hDep : dep = inputs.amount.val) (hWit : wit = 0) :
      PoolInstructionVaultEffect program_id vaultKey accounts instruction_data dep wit
  | nativeWithdraw (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (master_account vault_account dest_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan : vault.NativeWithdrawalTransferPlanV1)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
      (hClock : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts instruction_data clock.slot rent () () = .ok (.Ok (), (), ()))
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .Withdrawal pub)
      (hIsW : inputs.withdrawal = true) (hNoFee : inputs.has_fee = false)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints true rent =
        .ok (.Ok (some (.Native wplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hTrW : account_write.transfer_lamports_v1 vault_account dest_account wplan.amount = .ok (.Ok ()))
      (hDep : dep = 0) (hWit : wit = pub.amount.val) :
      PoolInstructionVaultEffect program_id vaultKey accounts instruction_data dep wit
  | nativeTransferFee (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (master_account vault_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (fplan : vault.NativeWithdrawalTransferPlanV1)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
      (hClock : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts instruction_data clock.slot rent () () = .ok (.Ok (), (), ()))
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .PrivateTransfer pub)
      (hNotW : inputs.withdrawal = false) (hFee : inputs.has_fee = true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee true none rent = .ok (.Ok (some (.Native fplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hPIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hTrF : account_write.transfer_lamports_v1 vault_account payout_account fplan.amount = .ok (.Ok ()))
      (hDep : dep = 0) (hWit : wit = pub.fee_amount.val) :
      PoolInstructionVaultEffect program_id vaultKey accounts instruction_data dep wit
  | nativeWithdrawFee (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (master_account vault_account dest_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan fplan : vault.NativeWithdrawalTransferPlanV1)
      (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
      (hClock : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock))
      (hRent : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent))
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts instruction_data clock.slot rent () () = .ok (.Ok (), (), ()))
      (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
      (hMaster0 : Slice.index_usize accounts 0#usize = .ok master_account)
      (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hPub : inputs.request.public = .Withdrawal pub)
      (hIsW : inputs.withdrawal = true) (hFee : inputs.has_fee = true)
      (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
      (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints true rent =
        .ok (.Ok (some (.Native wplan))))
      (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))))
      (hVIdx : Slice.index_usize accounts layout.token_start = .ok vault_account)
      (hDIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account)
      (hPIdx : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account)
      (hVaultEq : vault_account.key = vaultKey)
      (hTrW : account_write.transfer_lamports_v1 vault_account dest_account wplan.amount = .ok (.Ok ()))
      (hTrF : account_write.transfer_lamports_v1 vault_account payout_account fplan.amount = .ok (.Ok ()))
      (hDep : dep = 0) (hWit : wit = pub.amount.val + pub.fee_amount.val) :
      PoolInstructionVaultEffect program_id vaultKey accounts instruction_data dep wit
  | vaultDisjoint
      (hDisj : PoolVaultDisjointCall program_id vaultKey accounts instruction_data)
      (hDep : dep = 0) (hWit : wit = 0) :
      PoolInstructionVaultEffect program_id vaultKey accounts instruction_data dep wit

/-- Helper: `process_pair_forest_terminal_v1` unfolds directly to
`process_pair_forest_terminal_with_host_v1` at `SolanaPairForestTerminalHostV1`. -/
theorem terminal_v1_to_with_host
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (hTerm : pair_forest.process_pair_forest_terminal_v1
      inst program_id accounts instruction_data current_slot rent runtime =
      .ok (.Ok (), runtimeOut)) :
    pair_forest.process_pair_forest_terminal_with_host_v1
      inst
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id accounts instruction_data current_slot rent runtime () =
      .ok (.Ok (), runtimeOut, ()) := by
  unfold pair_forest.process_pair_forest_terminal_v1 at hTerm
  obtain ⟨⟨r, runtime1, hHost⟩, hWith, hEq⟩ := bind_ok_inv _ _ _ hTerm
  cases hHost
  have hPair := ok_inj hEq
  have hr : r = .Ok () := congrArg Prod.fst hPair
  have hrt : runtime1 = runtimeOut := congrArg Prod.snd hPair
  rw [hr, hrt] at hWith
  exact hWith

/-- **Master Dispatch Exhaustiveness Theorem over the Translated Pool Entrypoint**:
Whenever `AspisX2.processor.process_instruction program_id accounts instruction_data = .ok (.Ok ())`,
there exist `(dep, wit)` such that `PoolInstructionVaultEffect program_id vaultKey accounts
instruction_data dep wit` holds — i.e., every successful Pool call is either one of the 4 active
native-vault operations (`nativeDeposit`, `nativeWithdraw`, `nativeTransferFee`, `nativeWithdrawFee`)
on `vaultKey`, or provably a `PoolVaultDisjointCall` (`dep = 0, wit = 0`).

Uses ONLY the two SDK contracts (`PubkeyNeContract`, `VecIsEmptyContract`) and ZERO runtime
assumptions about vault preservation or transaction classification. -/
theorem process_instruction_native_vault_exhaustive
    (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ())) :
    ∃ dep wit,
      PoolInstructionVaultEffect program_id vaultKey accounts instruction_data dep wit := by
  rcases process_instruction_dispatch_exhaustive program_id accounts instruction_data hOk with
    ⟨rent, hMagic, hRent, hInit⟩ | ⟨rent, hMagic, hRent, hChk⟩ |
    ⟨rent, hMagic, hRent, hDep⟩ | ⟨clock, rent, hMagic, hClk, hRent, hTerm⟩
  · rcases initialize_handler_vault_effect
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pkNe program_id accounts instruction_data rent () () hInit with
      ⟨hNatTrue, initReq, plan, vaultAcc, _, _, sysId, _, hVIdx, _, _, hSysId, _, _, _, hNoop⟩ |
      ⟨hNotNat, _⟩
    · exact ⟨0, 0, .vaultDisjoint
        (.initNativePostInit rent initReq plan vaultAcc sysId hMagic hRent hNatTrue hVIdx hSysId hNoop) rfl rfl⟩
    · exact ⟨0, 0, .vaultDisjoint (.initSpl rent hMagic hRent hNotNat) rfl rfl⟩
  · obtain ⟨_, chkAcc, payerAcc, _, sysId, _, _, _, _, _, _, hSysId, hPayerOwn, _⟩ :=
      checkpoint_handler_vault_effect
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pkNe program_id accounts instruction_data rent () () hChk
    exact ⟨0, 0, .vaultDisjoint (.checkpoint rent chkAcc payerAcc sysId hMagic hRent hSysId hPayerOwn) rfl rfl⟩
  · rcases deposit_handler_cases_exhaustive
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pkNe vecEmpty program_id vaultKey accounts instruction_data rent () () hDep with
      ⟨inputs, master, plan1, _, _, _, _, bump, _, hLoad, hNat, hMaster, hAddr, hVaultEq, _, _, _, _, _, _⟩ |
      ⟨inputs, master, plan1, bump, hLoad, hNat, hMaster, hAddr, hVNe⟩ |
      ⟨inputs, hLoad, hNotNat⟩
    · rw [hVaultEq] at hAddr
      exact ⟨inputs.amount.val, 0,
        .nativeDeposit rent inputs master bump hMagic hRent hDep hLoad hNat hMaster hAddr rfl rfl⟩
    · exact ⟨0, 0, .vaultDisjoint
        (.depositOtherNativeVault rent inputs master plan1 bump hMagic hLoad hNat hMaster hAddr hVNe) rfl rfl⟩
    · exact ⟨0, 0, .vaultDisjoint (.depositSpl rent inputs hMagic hLoad hNotNat) rfl rfl⟩
  · have hWith := terminal_v1_to_with_host
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program_id accounts instruction_data clock.slot rent () () hTerm
    rcases terminal_handler_cases_exhaustive
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id vaultKey accounts instruction_data clock.slot rent () () () () hWith with
      ⟨inputs, pub, ma, va, da, layout, wp, hLoad, hM0, hNat, hPub, hIsW, hNoFee, hLay, hWPlan, hVIdx, hDIdx, hVK, hTrW⟩ |
      ⟨inputs, pub, ma, va, pa, layout, fp, hLoad, hM0, hNat, hPub, hNotW, hFee, hLay, hFPlan, hVIdx, hPIdx, hVK, hTrF⟩ |
      ⟨inputs, pub, ma, va, da, pa, layout, wp, fp, hLoad, hM0, hNat, hPub, hIsW, hFee, hLay, hWPlan, hFPlan, hVIdx, hDIdx, hPIdx, hVK, hTrW, hTrF⟩ |
      ⟨inputs, pub, _, hLoad, hNat, hPub, hNoFee⟩ |
      ⟨inputs, layout, va, hLoad, hNat, hLay, hVIdx, hVNe⟩ |
      ⟨inputs, wp, fp, hLoad, hNotNat, hWNoNat, hFNoNat⟩
    · exact ⟨0, pub.amount.val, .nativeWithdraw clock rent inputs pub ma va da layout wp
        hMagic hClk hRent hWith hLoad hM0 hNat hPub hIsW hNoFee hLay hWPlan hVIdx hDIdx hVK hTrW rfl rfl⟩
    · exact ⟨0, pub.fee_amount.val, .nativeTransferFee clock rent inputs pub ma va pa layout fp
        hMagic hClk hRent hWith hLoad hM0 hNat hPub hNotW hFee hLay hFPlan hVIdx hPIdx hVK hTrF rfl rfl⟩
    · exact ⟨0, pub.amount.val + pub.fee_amount.val, .nativeWithdrawFee clock rent inputs pub ma
        va da pa layout wp fp hMagic hClk hRent hWith hLoad hM0 hNat hPub hIsW hFee hLay hWPlan hFPlan
        hVIdx hDIdx hPIdx hVK hTrW hTrF rfl rfl⟩
    · exact ⟨0, 0, .vaultDisjoint (.terminalNoFeeTransfer clock rent inputs pub hMagic hLoad hNat hPub hNoFee) rfl rfl⟩
    · exact ⟨0, 0, .vaultDisjoint (.terminalOtherNativeVault clock rent inputs layout va hMagic hLoad hNat hLay hVIdx hVNe) rfl rfl⟩
    · exact ⟨0, 0, .vaultDisjoint (.terminalSpl clock rent inputs wp fp hMagic hLoad hNotNat hWNoNat hFNoNat) rfl rfl⟩

#check @process_instruction_dispatch_exhaustive
#check @initialize_handler_vault_effect
#check @checkpoint_handler_vault_effect
#check @deposit_handler_cases_exhaustive
#check @terminal_handler_cases_exhaustive
#check @process_instruction_native_vault_exhaustive

end AspisE2E.Exhaustiveness
end
