import E2ESplDispatchExhaustiveness
import AspisVaultConfiguration

/-!
# E2ESplGenesisBridge — Proving Real Aspis SPL Vault Shape & Authority Safety from Pinned `AS8I` Code

Closes **AUDIT-SPL-2 findings SPL2-F4 and SPL2-F2**:

Proves directly from the pinned Pool `AS8I` (`process_pair_forest_initialize_with_runtime_v1` /
`plan_initialize_accounts_v1` / `plan_vault_initialization` / `create_initialize_accounts_v1` /
`initialize_vault_account` / `require_initialized_empty_vault_copy_v1` /
`require_initialized_empty_vault`) code that ANY committed 14-account SPL `AS8I` root:

1. Derives the canonical vault token account PDA (`accounts[10]`) and canonical vault authority PDA
   `authority` from `(pool, masterAcc.key)` (`Canonical11 pool authority`).
2. Establishes a clean, empty 165-byte `Tokenkeg`-owned vault account at `e.post vaultAcc.key`
   (`Initial11 token mintAcc.key authority (e.post vaultAcc.key)` and
   `splVaultAmount (e.post vaultAcc.key) = 0`), covering BOTH branches of `VaultPreparationV1`:
   - `CreateAndInitialize`: via `initialize_vault_account`'s final `invoke_copy_v1` readback
     (**SPL-R1**) + `AspisRefine.Pool.VaultConfig.checked_copy` + `initializeWrites_excludes_index10`
     + `rows.writeFrame`;
   - `InitializedEmpty`: via `existing_plan_checked` + `checked_existing_carried` +
     `existing_initialization_no_calls` + `fold_slotCreationExcludesKey_untouched` +
     `initializeWrites_excludes_index10` + `rows.writeFrame`.
3. Proves that whenever `SafeAuthorityOwner pool token system (e.pre authority)` holds at genesis
   (in particular, whenever `(e.pre authority).copied_owner = system`, i.e., an uncreated PDA at
   Solana genesis), `AS8I` preserves `SafeAuthorityOwner pool token system (e.post authority)` — so
   `SplVaultShape pool token system sv e.post` holds at genesis WITHOUT assuming `Initial11`,
   `Canonical11`, or `SplVaultShape` as hypotheses, and NO third program `thirdProg ∉ {system, pool, token}`
   can own `sv.authority`!
4. Combined with `spl_sequence_preserves_shape` (`E2ESplVaultCustody`), this makes the third-program
   authority reassignment attack of `AUDIT-SPL-2` (`SPL2-F2`) **provably impossible** for every real
   Aspis SPL vault from `AS8I` genesis through every subsequent committed transaction.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
noncomputable section

namespace AspisE2E.Spl

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisX2.PortS
open AspisRefine AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.NativeSol AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.PoolDispatch32 AspisE2E.PoolDispatch32.PortS
open AspisE2E.Assembly.DS AspisE2E.Assembly.DS.PortS
open AspisE2E.PortH AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.RuntimeNP
open AspisE2E.Sat3.Writes

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. `.WRITE`-Only Helpers for `initializeWrites` -/

theorem fold_writesOnly_untouched {R : Type}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hWriteFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (ws : List (Entry R)) (hWO : WritesOnly ws)
    (k : solana_pubkey.Pubkey)
    (hExcl : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ ws → a.key ≠ k)
    (hOk : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ ws → ans = .Ok ())
    (st : PhysicalAccountState) :
    fold u s v w st ws k = st k := by
  induction ws generalizing st with
  | nil => rfl
  | cons e rest ih =>
    have heWO := hWO e List.mem_cons_self
    cases e with
    | pool _ => exact False.elim heWO
    | verifier _ => exact False.elim heWO
    | WRITE a lo hi bytes ans =>
      have hAns : ans = .Ok () := hOk a lo hi bytes ans List.mem_cons_self
      subst hAns
      have hNe : a.key ≠ k := hExcl a lo hi bytes (.Ok ()) List.mem_cons_self
      change fold u s v w (w a lo hi bytes st) rest k = st k
      rw [ih (fun x hx => hWO x (List.mem_cons_of_mem _ hx))
             (fun a' lo' hi' b' ans' hx => hExcl a' lo' hi' b' ans' (List.mem_cons_of_mem _ hx))
             (fun a' lo' hi' b' ans' hx => hOk a' lo' hi' b' ans' (List.mem_cons_of_mem _ hx))]
      exact hWriteFrame a lo hi bytes st k hNe

theorem fold_writesOnly_preserves_safeAuthority {R : Type}
    {pool token system : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    (hWriteBnd : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (ws : List (Entry R)) (hWO : WritesOnly ws)
    (hSrc : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ ws →
      lo.val ≤ hi.val ∧ hi.val - lo.val = bytes.val.length ∧
      ans = .Ok () ∧ account_write.write_account_data_v1 a lo hi bytes = .ok (.Ok ()))
    (st : PhysicalAccountState)
    (hInB : WriteLogInBounds32 u s v w lp st (ws.map liftEntry30))
    (k : solana_pubkey.Pubkey)
    (hAuth : SafeAuthorityOwner pool token system (st k)) :
    SafeAuthorityOwner pool token system (fold u s v w st ws k) := by
  induction ws generalizing st with
  | nil => exact hAuth
  | cons e rest ih =>
    have heWO := hWO e List.mem_cons_self
    cases e with
    | pool _ => exact False.elim heWO
    | verifier _ => exact False.elim heWO
    | WRITE a lo hi bytes ans =>
      simp only [List.map_cons, liftEntry30, WriteLogInBounds32, effect32] at hInB
      obtain ⟨hBoundStep, hBoundRest⟩ := hInB
      obtain ⟨hLoHi, hDiff, hAns, hOk⟩ := hSrc a lo hi bytes ans List.mem_cons_self
      subst hAns
      have hStep := writeData_preserves_safeAuthorityOwner (pool := pool) (token := token) (system := system)
        hWriteBnd a lo hi bytes st hLoHi hDiff hBoundStep hOk k hAuth
      exact ih (fun x hx => hWO x (List.mem_cons_of_mem _ hx))
        (fun a' lo' hi' b' ans' hx => hSrc a' lo' hi' b' ans' (List.mem_cons_of_mem _ hx))
        (effect (R := R) u s v w st (.WRITE a lo hi bytes (.Ok ()))) hBoundRest hStep

/-- Every `.WRITE` emitted by `initializeWrites` targets only indices `0..8` (`master` and
`lanes 0..7`); hence under `require_unique_accounts`, no `.WRITE` targets `accounts[10]` (vault). -/
theorem initializeWrites_excludes_key {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1)
    (master : Array U8 384#usize) (lanes : Slice (Array U8 768#usize))
    (l0 out : List (Entry R)) (k : solana_pubkey.Pubkey)
    (hNe : ∀ i a, Slice.index_usize accounts i = .ok a → i.val < 9 → a.key ≠ k)
    (h : initializeWrites accounts created master lanes l0 = .ok (.Ok (), out)) :
    ∃ ws, out = l0 ++ ws ∧ WritesOnly ws ∧
      (∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ ws → a.key ≠ k) := by
  have hStep : ∀ {s0 s1 : List (Entry R)} {a : solana_account_info.AccountInfo}
      {lo hi : Usize} {bs : Slice U8} {ans},
      (∃ ws, s1 = s0 ++ ws ∧ WritesOnly ws ∧
        ∀ a' lo' hi' b' ans', Entry.WRITE a' lo' hi' b' ans' ∈ ws → a'.key ≠ k) →
      a.key ≠ k →
      ∃ ws, s1 ++ [.WRITE a lo hi bs ans] = s0 ++ ws ∧ WritesOnly ws ∧
        ∀ a' lo' hi' b' ans', Entry.WRITE a' lo' hi' b' ans' ∈ ws → a'.key ≠ k := by
    intro s0 s1 a lo hi bs ans ⟨ws, hEq, hWO, hEx⟩ haNe
    refine ⟨ws ++ [.WRITE a lo hi bs ans], by rw [hEq, List.append_assoc], ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hWO e h1
      · simp only [List.mem_singleton] at h2; subst h2; trivial
    · intro a' lo' hi' b' ans' he
      rcases List.mem_append.mp he with h1 | h2
      · exact hEx a' lo' hi' b' ans' h1
      · simp only [List.mem_singleton, Entry.WRITE.injEq] at h2
        rcases h2 with ⟨rfl, _, _, _, _⟩; exact haNe
  have hBase : ∃ ws, l0 = l0 ++ ws ∧ WritesOnly ws ∧
      ∀ a' lo' hi' b' ans', Entry.WRITE a' lo' hi' b' ans' ∈ ws → a'.key ≠ k :=
    ⟨[], by simp, by simp [WritesOnly], by simp⟩
  have hWrap : ∀ n : Usize, n.val < 8 →
      (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX n).val < 9 := by
    intro n hn
    rw [Usize.wrapping_add_val_eq]
    have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
      simp only [UScalar.size_def, UScalarTy.numBits]
      rcases System.Platform.numBits_eq with hB | hB <;> simp [hB]
    have h1 : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX.val = 1 := by
      unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hLaneKey : ∀ (j idx : Usize) (acc : solana_account_info.AccountInfo),
      j.val < 8 →
      lift (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX j) = .ok idx →
      Slice.index_usize accounts idx = .ok acc → acc.key ≠ k := by
    intro j idx acc hlt hLift hIdx
    exact hNe idx acc hIdx ((Result.ok_injective hLift).symm ▸ hWrap j hlt)
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    subst_vars
    repeat'
      (apply hStep
       swap
       · first
         | exact hNe _ _ (by assumption) (by unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX; decide)
         | exact hLaneKey 0#usize _ _ (by decide) (by assumption) (by assumption)
         | exact hLaneKey 1#usize _ _ (by decide) (by assumption) (by assumption)
         | exact hLaneKey 2#usize _ _ (by decide) (by assumption) (by assumption)
         | exact hLaneKey 3#usize _ _ (by decide) (by assumption) (by assumption)
         | exact hLaneKey 4#usize _ _ (by decide) (by assumption) (by assumption)
         | exact hLaneKey 5#usize _ _ (by decide) (by assumption) (by assumption)
         | exact hLaneKey 6#usize _ _ (by decide) (by assumption) (by assumption)
         | exact hLaneKey 7#usize _ _ (by decide) (by assumption) (by assumption))
    exact hBase

/-! ## 2. Exact `AS8I` Vault Initialization Extraction (Both `CreateAndInitialize` and `InitializedEmpty`) -/

private theorem try_from_residual_ne_ok_gb {α β ε : Type}
    {r : core.result.Result β ε} {res} {x : α}
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Break res))
    (hf : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame ε) res = .ok (.Ok x)) : False := by
  cases r with
  | Ok _ =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hb
    cases Result.ok_injective hb
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hb
    have hEq := core.ops.control_flow.ControlFlow.Break.inj (Result.ok_injective hb)
    subst hEq
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hf
    simp only [core.convert.FromSame, core.convert.IntoFrom.into, bind_tc_eq, bind_ok] at hf
    cases Result.ok_injective hf

private theorem solana_invoke_copy_v1_raw {r0 r1 : processor.SolanaPoolCpiRuntimeV1}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {idx : Usize}
    {ans : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError}
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1
      r0 ix infos idx = .ok (ans, r1)) :
    account_write.invoke_copy_v1 ix infos idx = .ok ans := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_v1 at h
  obtain ⟨r, hr, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have h1 := (Prod.mk.inj (Result.ok_injective heq)).1
  rwa [h1] at hr

/-- On the `CreateAndInitialize` branch of `processor.initialize_vault_account`, the emitted call
log ends with a succeeding `.invoke_copy_v1` CPI returning a `copy` whose `infos[0] = vault_account`
AND which passes `processor.require_initialized_empty_vault_copy_v1`! -/
theorem initialize_vault_create_copy_and_check
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (r0 : processor.SolanaPoolCpiRuntimeV1) (l0 : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program poolKey : solana_pubkey.Pubkey)
    (mint vault_account token_program payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo)
    (rFin : processor.SolanaPoolCpiRuntimeV1) (lFin : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : processor.initialize_vault_account (logged solana) (r0, l0) program poolKey mint vault_account
      token_program payer payer_owner system_program_account .CreateAndInitialize = .ok (.Ok (), (rFin, lFin))) :
    ∃ preSeg rt1r ix infos copy,
      lFin = l0 ++ preSeg ++ [.invoke_copy_v1 rt1r rFin ix infos 0#usize (.Ok copy)] ∧
      account_write.invoke_copy_v1 ix infos 0#usize = .ok (.Ok copy) ∧
      Slice.index_usize infos 0#usize = .ok vault_account ∧
      processor.require_initialized_empty_vault_copy_v1 program poolKey mint.key vault_account copy =
        .ok (.Ok ()) := by
  unfold processor.initialize_vault_account at h
  have hNeInit :
      processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
        .CreateAndInitialize .InitializedEmpty = .ok false := by
    unfold processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      processor.VaultPreparationV1.read_discriminant
    exact congrArg Result.ok (decide_eq_false_iff_not.mpr (by scalar_tac))
  rw [hNeInit, bind_ok] at h
  simp only [Bool.false_eq_true, ite_false] at h
  accepted_steps h
  all_goals
    have hPair := Prod.mk.inj (Result.ok_injective h)
    first
    | (have hErr := hPair.1; cases hErr;
       exact False.elim (try_from_residual_ne_ok_gb (by assumption) (by assumption)))
    | (have hAll : ∃ (p : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
           (res0 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1)))
           (u0 : Unit)
           (cl0 : solana_account_info.AccountInfo × (solana_account_info.AccountInfo → Unit))
           (cl1 : solana_account_info.AccountInfo × (solana_account_info.AccountInfo → Unit))
           (cl2 : solana_account_info.AccountInfo × (solana_account_info.AccountInfo → Unit))
           (s3 : Slice solana_account_info.AccountInfo) (ix : solana_instruction.Instruction)
           (res1 : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1)))
           (copy : account_write.AccountCopyV1)
           (r2 : core.result.Result Unit solana_program_error.ProgramError),
           processor.create_or_allocate_pda_v1 (logged solana) (r0, l0) payer payer_owner vault_account
             system_program_account vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES p seeds = .ok res0 ∧
           core.result.Result.Insts.CoreOpsTry.branch res0.1 = .ok (.Continue u0) ∧
           solana_account_info.AccountInfo.Insts.CoreCloneClone.clone vault_account = .ok cl0 ∧
           lift (Array.to_slice (Array.make 3#usize [cl0.1, cl1.1, cl2.1])) = .ok s3 ∧
           (logged solana).invoke_copy_v1 res0.2 ix s3 0#usize = .ok res1 ∧
           core.result.Result.Insts.CoreOpsTry.branch res1.1 = .ok (.Continue copy) ∧
           processor.require_initialized_empty_vault_copy_v1 program poolKey mint.key vault_account copy = .ok r2 ∧
           r2 = .Ok () ∧ res1.2 = (rFin, lFin) :=
         ⟨_, _, _, _, _, _, _, _, _, _, _, _,
           by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, hPair.1, hPair.2⟩
       obtain ⟨p, seeds, ⟨rCr, rt1r, rt1l⟩, u0, ⟨ai, bAi⟩, ⟨ai1, _⟩, ⟨ai2, _⟩, s3, ix,
         ⟨r1, rt2r, rt2l⟩, copy, r2,
         hCr, hBr0, hCl0, hS3, hInv, hBr1, hChk, hr2, hEqFin⟩ := hAll
       cases u0
       have hCrOk : rCr = .Ok () := by
         cases rCr with
         | Ok u => cases u; rfl
         | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hBr0
       subst hCrOk
       obtain ⟨preSeg, hRt1l, _⟩ := splSafe_create_pda_token_ok (pool := program) (token := p) (system := program)
         r0 l0 payer payer_owner vault_account system_program_account
         vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES seeds rt1r rt1l
         (by unfold vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES; decide) hCr
       have hr1 : r1 = .Ok copy := by
         cases r1 with
         | Ok v =>
           unfold core.result.Result.Insts.CoreOpsTry.branch at hBr1
           cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hBr1); rfl
         | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hBr1
       subst hr1; subst hr2
       obtain ⟨hR, hL⟩ := Prod.mk.inj hEqFin
       rw [hR, hL] at hInv
       dsimp only [logged] at hInv
       obtain ⟨hRaw, hL2⟩ := appendCall_inv rt1r rFin rt1l lFin _ _ _ hInv
       have hS3Eq : s3 = Array.to_slice (Array.make 3#usize [ai, ai1, ai2]) := (Result.ok_injective hS3).symm
       have hAiEq : ai = vault_account := clone vault_account ai bAi hCl0
       refine ⟨preSeg, rt1r, ix, s3, copy, by rw [hL2, hRt1l], solana_invoke_copy_v1_raw hRaw, ?_, hChk⟩
       rw [hS3Eq, hAiEq]
       simp [Array.to_slice, Array.make_val, Slice.index_usize, Slice.from_val])

/-- On the `InitializedEmpty` branch of `processor.plan_vault_initialization`, tie
`require_initialized_empty_vault` to the physical pre-state via `hBorrowCarried`, `hEntryOwner`,
and `hEntryData`. -/
theorem checked_existing_carried
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {cells : PoolCellBytes}
    (hBorrow : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (program poolKey mintKey : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo) (st : PhysicalAccountState)
    (hOwnSync : (st account.key).copied_owner = account.owner)
    (hDataSync : (st account.key).copied_data.deref = cells account.data)
    (h : processor.require_initialized_empty_vault program poolKey mintKey account = .ok (.Ok ())) :
    ∃ tok canonical tokenProgram authority vaultBump authorityBump,
      vault.parse_legacy_token_account_v1 (st account.key).copied_data.deref = .ok (.Ok tok) ∧
      vault.pool_v1_vault_token_account_address program poolKey = .ok (canonical, vaultBump) ∧
      vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokenProgram ∧
      vault.pool_v1_vault_authority_address program poolKey = .ok (authority, authorityBump) ∧
      account.key = canonical ∧ (st account.key).copied_owner = tokenProgram ∧
      tok.mint = mintKey ∧ tok.authority = authority ∧ tok.amount = 0#u64 ∧ Clean tok := by
  have bool_false : ∀ b : Bool, ¬ b = true → b = false := fun b hb => by cases b <;> simp_all
  have u64_zero : ∀ x : U64, ¬ (x != 0#u64) = true → x = 0#u64 := fun x hx => by
    simpa only [bne_iff_ne, not_not] using hx
  have hNeEq : ∀ (x y : solana_pubkey.Pubkey) (b : Bool),
      core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x y = .ok b →
      ¬ b = true → x = y := fun x y b hb hnb =>
    key_eq_of_ne_false eqRow x y (by rwa [Bool.eq_false_iff.mpr hnb] at hb)
  have hBrOk : ∀ {α ε : Type} {r : core.result.Result α ε} {v : α},
      core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v) → r = .Ok v := by
    intro α ε r v hb
    cases r with
    | Ok a =>
      unfold core.result.Result.Insts.CoreOpsTry.branch at hb
      cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hb); rfl
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
  unfold processor.require_initialized_empty_vault at h
  accepted_steps h
  all_goals
    have hRes : ∃ bytes rP tok can tp auth vb ab,
        vault.parse_legacy_token_account_v1 bytes = .ok rP ∧
        core.result.Result.Insts.CoreOpsTry.branch rP = .ok (.Continue tok) ∧
        vault.pool_v1_vault_token_account_address program poolKey = .ok (can, vb) ∧
        vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tp ∧
        vault.pool_v1_vault_authority_address program poolKey = .ok (auth, ab) ∧
        account.key = can ∧ account.owner = tp ∧
        tok.mint = mintKey ∧ tok.authority = auth ∧ tok.amount = 0#u64 ∧ Clean tok ∧
        bytes = cells account.data := by
      refine ⟨_, _, _, _, _, _, _, _, by assumption, by assumption,
        by assumption, by assumption, by assumption,
        hNeEq _ _ _ (by assumption) (by assumption),
        hNeEq _ _ _ (by assumption) (by assumption),
        hNeEq _ _ _ (by assumption) (by assumption),
        hNeEq _ _ _ (by assumption) (by assumption),
        u64_zero _ (by assumption),
        ⟨bool_false _ (by assumption), u64_zero _ (by assumption),
         bool_false _ (by assumption), bool_false _ (by assumption)⟩,
        hBorrow account _ _ _ (by assumption) (by assumption)⟩
    obtain ⟨bytes, rP, tok, can, tp, auth, vb, ab, hP1, hP2, hV, hT, hA, hK, hO, hM, hAu, hAm, hCl, hB⟩ := hRes
    have hP : vault.parse_legacy_token_account_v1 bytes = .ok (.Ok tok) := by
      rwa [hBrOk hP2] at hP1
    exact ⟨tok, can, tp, auth, vb, ab, by rw [hDataSync, ← hB]; exact hP, hV, hT, hA,
      hK, hOwnSync.trans hO, hM, hAu, hAm, hCl⟩

private theorem require_exact_account_count_len
    (accounts : Slice solana_account_info.AccountInfo) (expected : Usize)
    (h : pair_forest.require_exact_account_count accounts expected = .ok (.Ok ())) :
    accounts.val.length = expected.val := by
  unfold pair_forest.require_exact_account_count at h
  dsimp only at h
  split_ifs at h with hNe hLt
  · cases Result.ok_injective h
  · cases Result.ok_injective h
  · have hEq : Slice.len accounts = expected := by
      simpa only [bne_iff_ne, not_not] using hNe
    have hV := congrArg UScalar.val hEq
    simpa [Slice.len] using hV

private theorem plan_fresh_program_pda_key
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo)
    (program_id expected_address : solana_pubkey.Pubkey)
    (exact_bytes : Usize) (prep : processor.FreshPdaPreparationV1)
    (h : processor.plan_fresh_program_pda account program_id expected_address exact_bytes = .ok (.Ok prep)) :
    account.key = expected_address := by
  unfold processor.plan_fresh_program_pda at h
  obtain ⟨b, hb, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨pe, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases Result.ok_injective h
  | false =>
    exact key_eq_of_ne_false eqRow account.key expected_address hb

/-- `plan_initialize_accounts_v1` checks `accounts[0].key = plan.expected_master`, and validates
`accounts[9]` (mint) and `accounts[10]` (vault) via `plan_vault_initialization`. -/
theorem plan_initialize_accounts_master_and_vault
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∃ masterAcc mintAcc vaultAcc,
      Slice.index_usize accounts 0#usize = .ok masterAcc ∧
      Slice.index_usize accounts 9#usize = .ok mintAcc ∧
      Slice.index_usize accounts 10#usize = .ok vaultAcc ∧
      masterAcc.key = plan.expected_master ∧
      processor.plan_vault_initialization program masterAcc.key mintAcc.key vaultAcc =
        .ok (.Ok plan.vault_preparation) := by
  obtain ⟨mintAcc, vaultAcc, hM9, hV10, hPV⟩ :=
    AspisRefine.State.Initialize11.initialize_plan_vault11 program accounts plan h
  unfold pair_forest.plan_initialize_accounts_v1 at h
  obtain ⟨masterAcc, hM0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨expM, mb⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨rFresh, hFresh, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨cf, hBr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases cf with
  | Break res =>
    exact False.elim (try_from_residual_ne_ok_gb hBr h)
  | Continue prep =>
    have hFreshOk : rFresh = .Ok prep := by
      cases rFresh with
      | Ok v =>
        unfold core.result.Result.Insts.CoreOpsTry.branch at hBr
        cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hBr); rfl
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hBr
    rw [hFreshOk] at hFresh
    have hMasterKey : masterAcc.key = expM := plan_fresh_program_pda_key eqRow masterAcc program expM _ prep hFresh
    have hExpEq : expM = plan.expected_master := by
      accepted_steps h
      all_goals
        have he := core.result.Result.Ok.inj (Result.ok_injective h)
        cases he; rfl
    rw [hExpEq] at hMasterKey
    exact ⟨masterAcc, mintAcc, vaultAcc,
      by simpa only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX] using hM0,
      hM9, hV10, hMasterKey, by rwa [hMasterKey]⟩

/-- Extract the exact `initialize_vault_account` step (at the end of `create_initialize_accounts_v1`)
together with the `preCalls` / `vcalls` split and slot-exclusion invariant. -/
theorem create_initialize_accounts_vault_step {pool token system : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1)
    (r0 : processor.SolanaPoolCpiRuntimeV1) (l0 : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (created : pair_forest.InitializeCreatedV1)
    (rFin : processor.SolanaPoolCpiRuntimeV1) (lFin : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (mintAcc vaultAcc tokAcc payerAcc sysAcc : solana_account_info.AccountInfo)
    (hMintIdx : Slice.index_usize accounts 9#usize = .ok mintAcc)
    (hVaultIdx : Slice.index_usize accounts 10#usize = .ok vaultAcc)
    (hTokIdx : Slice.index_usize accounts 11#usize = .ok tokAcc)
    (hPayerIdx : Slice.index_usize accounts 12#usize = .ok payerAcc)
    (hSysIdx : Slice.index_usize accounts 13#usize = .ok sysAcc)
    (hNeIdx : ∀ i a, Slice.index_usize accounts i = .ok a → i.val ≠ 10 → a.key ≠ vaultAcc.key)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : pair_forest.create_initialize_accounts_v1 (logged solana) pool accounts plan (r0, l0) =
      .ok (.Ok created, (rFin, lFin)))
    (hi : SplSafeCallLog pool token system l0 ∧ ∀ c ∈ l0, SlotCreationExcludesKey vaultAcc.key c) :
    ∃ pre vcalls rt8r poV,
      lFin = pre ++ vcalls ∧
      SplSafeCallLog pool token system pre ∧
      (∀ c ∈ pre, SlotCreationExcludesKey vaultAcc.key c) ∧
      SplInitVaultCallLog pool token system vaultAcc.key vcalls ∧
      processor.initialize_vault_account (logged solana) (rt8r, pre) pool plan.expected_master
        mintAcc vaultAcc tokAcc payerAcc poV sysAcc plan.vault_preparation = .ok (.Ok (), (rFin, lFin)) := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  obtain ⟨aMaster, hMaster, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨aMint, hM, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hMEq : aMint = mintAcc := Result.ok_injective (hM.symm.trans (by simpa only [pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX] using hMintIdx))
  subst aMint
  obtain ⟨aVault, hV, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hVEq : aVault = vaultAcc := Result.ok_injective (hV.symm.trans (by simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using hVaultIdx))
  subst aVault
  obtain ⟨aTok, hT, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hTEq : aTok = tokAcc := Result.ok_injective (hT.symm.trans (by simpa only [pair_forest.FOREST_INIT_TOKEN_PROGRAM_ACCOUNT_INDEX] using hTokIdx))
  subst aTok
  obtain ⟨aPayer, hP, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hPEq : aPayer = payerAcc := Result.ok_injective (hP.symm.trans (by simpa only [pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX] using hPayerIdx))
  subst aPayer
  obtain ⟨aSys, hS, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hSEq : aSys = sysAcc := Result.ok_injective (hS.symm.trans (by simpa only [pair_forest.FOREST_INIT_SYSTEM_ACCOUNT_INDEX] using hSysIdx))
  subst aSys
  obtain ⟨bM, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hStep0 : ∀ rt0 po0 (mc0 : Option account_write.AccountCopyV1),
      (SplSafeCallLog pool token system rt0.2 ∧ ∀ c ∈ rt0.2, SlotCreationExcludesKey vaultAcc.key c) →
      (do
        let (r1, rt1) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 0#usize po0 rt0
        match r1 with
        | core.result.Result.Ok c0 =>
          let (po1, lc0) := c0
          do
          let (r2, rt2) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 1#usize po1 rt1
          match r2 with
          | core.result.Result.Ok c1 =>
            let (po2, lc1) := c1
            do
            let (r3, rt3) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 2#usize po2 rt2
            match r3 with
            | core.result.Result.Ok c2 =>
              let (po3, lc2) := c2
              do
              let (r4, rt4) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 3#usize po3 rt3
              match r4 with
              | core.result.Result.Ok c3 =>
                let (po4, lc3) := c3
                do
                let (r5, rt5) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 4#usize po4 rt4
                match r5 with
                | core.result.Result.Ok c4 =>
                  let (po5, lc4) := c4
                  do
                  let (r6, rt6) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 5#usize po5 rt5
                  match r6 with
                  | core.result.Result.Ok c5 =>
                    let (po6, lc5) := c5
                    do
                    let (r7, rt7) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 6#usize po6 rt6
                    match r7 with
                    | core.result.Result.Ok c6 =>
                      let (po7, lc6) := c6
                      do
                      let (r8, rt8) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 7#usize po7 rt7
                      match r8 with
                      | core.result.Result.Ok c7 =>
                        let (po8, lc7) := c7
                        do
                        let poV ← pair_forest.initialize_payer_owner_v1 payerAcc po8
                        let (r9, rt9) ← processor.initialize_vault_account (logged solana) rt8 pool plan.expected_master
                          mintAcc vaultAcc tokAcc payerAcc poV sysAcc plan.vault_preparation
                        match r9 with
                        | core.result.Result.Ok _ =>
                          ok ((core.result.Result.Ok
                            ({ created := Array.make 9#usize [mc0, lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7] } :
                              pair_forest.InitializeCreatedV1) :
                              core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError), rt9)
                        | core.result.Result.Err err => ok (core.result.Result.Err err, rt9)
                      | core.result.Result.Err err => ok (core.result.Result.Err err, rt8)
                    | core.result.Result.Err err => ok (core.result.Result.Err err, rt7)
                  | core.result.Result.Err err => ok (core.result.Result.Err err, rt6)
                | core.result.Result.Err err => ok (core.result.Result.Err err, rt5)
              | core.result.Result.Err err => ok (core.result.Result.Err err, rt4)
            | core.result.Result.Err err => ok (core.result.Result.Err err, rt3)
          | core.result.Result.Err err => ok (core.result.Result.Err err, rt2)
        | core.result.Result.Err err => ok (core.result.Result.Err err, rt1)) = .ok (.Ok created, (rFin, lFin)) →
      ∃ pre vcalls rt8r poV,
        lFin = pre ++ vcalls ∧
        SplSafeCallLog pool token system pre ∧
        (∀ c ∈ pre, SlotCreationExcludesKey vaultAcc.key c) ∧
        SplInitVaultCallLog pool token system vaultAcc.key vcalls ∧
        processor.initialize_vault_account (logged solana) (rt8r, pre) pool plan.expected_master
          mintAcc vaultAcc tokAcc payerAcc poV sysAcc plan.vault_preparation = .ok (.Ok (), (rFin, lFin)) := by
    intro rt0 po0 mc0 hInv0 hLanes
    have hLane : ∀ (lane : Usize) (hl : lane.val < 8) po s0 s1 res,
        pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane po s0 = .ok (.Ok res, s1) →
        (SplSafeCallLog pool token system s0.2 ∧ ∀ c ∈ s0.2, SlotCreationExcludesKey vaultAcc.key c) →
        (SplSafeCallLog pool token system s1.2 ∧ ∀ c ∈ s1.2, SlotCreationExcludesKey vaultAcc.key c) := by
      intro lane hl po s0 s1 res hC hI
      refine ⟨splSafe_create_initialize_lane_if_needed solana accounts plan lane po s0 (.Ok res) s1 hC hI.1, ?_⟩
      -- Reuse `slotExcludes_create_pda_copy_oa_ok`:
      unfold pair_forest.create_initialize_lane_if_needed_v1 at hC
      obtain ⟨_, _, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
      obtain ⟨_, _, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
      split_ifs at hC with hb
      · simp only [Aeneas.Std.lift, bind_ok] at hC
        obtain ⟨_, _, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨_, _, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨aP, hAP, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨pO, _, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨aL, hAL, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨aS, _, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨lB, _, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨⟨rCr, rt1⟩, hCr, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        obtain ⟨cf, hBr, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
        cases cf with
        | Break res0 =>
          obtain ⟨rErr, hFr, hC⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hC
          have hOk : rErr = .Ok res := (Prod.mk.inj (Result.ok_injective hC)).1
          exact False.elim (try_from_residual_ne_ok_gb hBr (hOk ▸ hFr))
        | Continue pair =>
          have hFin : rt1 = s1 := (Prod.mk.inj (Result.ok_injective hC)).2
          subst hFin
          have hCrOk : rCr = .Ok pair := by
            cases rCr with
            | Ok v =>
              unfold core.result.Result.Insts.CoreOpsTry.branch at hBr
              cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hBr); rfl
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hBr
          rw [hCrOk] at hCr
          have hPNe : aP.key ≠ vaultAcc.key :=
            hNeIdx pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX aP hAP
              (by unfold pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX; decide)
          have hIdxNe10 : (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane).val ≠ 10 := by
            rw [Usize.wrapping_add_val_eq]
            have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
              simp only [UScalar.size_def, UScalarTy.numBits]
              rcases System.Platform.numBits_eq with hB | hB <;> simp [hB]
            have h1 : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX.val = 1 := by
              unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
            rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
          have hLNe : aL.key ≠ vaultAcc.key := hNeIdx _ aL hAL hIdxNe10
          exact slotExcludes_create_pda_copy_oa_ok s0 rt1 aP pO aL aS lB pool _ pair hPNe hLNe hCr hI.2
      · have hFin : s0 = s1 := (Prod.mk.inj (Result.ok_injective hC)).2
        subst hFin; exact hI.2
    obtain ⟨⟨r1, rt1⟩, hC1, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r1 with | Err _ => simp at hLanes | Ok p1 =>
    rcases p1 with ⟨po1, lc0⟩
    have hInv1 := hLane 0#usize (by decide) po0 rt0 rt1 (po1, lc0) hC1 hInv0
    obtain ⟨⟨r2, rt2⟩, hC2, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r2 with | Err _ => simp at hLanes | Ok p2 =>
    rcases p2 with ⟨po2, lc1⟩
    have hInv2 := hLane 1#usize (by decide) po1 rt1 rt2 (po2, lc1) hC2 hInv1
    obtain ⟨⟨r3, rt3⟩, hC3, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r3 with | Err _ => simp at hLanes | Ok p3 =>
    rcases p3 with ⟨po3, lc2⟩
    have hInv3 := hLane 2#usize (by decide) po2 rt2 rt3 (po3, lc2) hC3 hInv2
    obtain ⟨⟨r4, rt4⟩, hC4, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r4 with | Err _ => simp at hLanes | Ok p4 =>
    rcases p4 with ⟨po4, lc3⟩
    have hInv4 := hLane 3#usize (by decide) po3 rt3 rt4 (po4, lc3) hC4 hInv3
    obtain ⟨⟨r5, rt5⟩, hC5, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r5 with | Err _ => simp at hLanes | Ok p5 =>
    rcases p5 with ⟨po5, lc4⟩
    have hInv5 := hLane 4#usize (by decide) po4 rt4 rt5 (po5, lc4) hC5 hInv4
    obtain ⟨⟨r6, rt6⟩, hC6, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r6 with | Err _ => simp at hLanes | Ok p6 =>
    rcases p6 with ⟨po6, lc5⟩
    have hInv6 := hLane 5#usize (by decide) po5 rt5 rt6 (po6, lc5) hC6 hInv5
    obtain ⟨⟨r7, rt7⟩, hC7, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r7 with | Err _ => simp at hLanes | Ok p7 =>
    rcases p7 with ⟨po7, lc6⟩
    have hInv7 := hLane 6#usize (by decide) po6 rt6 rt7 (po7, lc6) hC7 hInv6
    obtain ⟨⟨r8, rt8⟩, hC8, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r8 with | Err _ => simp at hLanes | Ok p8 =>
    rcases p8 with ⟨po8, lc7⟩
    have hInv8 := hLane 7#usize (by decide) po7 rt7 rt8 (po8, lc7) hC8 hInv7
    obtain ⟨poV, _, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    obtain ⟨⟨r9, rt9⟩, hC9, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r9 with | Err _ => simp at hLanes | Ok u9 =>
    cases u9
    have hRt9 : rt9 = (rFin, lFin) := (Prod.mk.inj (Result.ok_injective hLanes)).2
    subst hRt9
    rcases rt8 with ⟨rt8r, rt8l⟩
    obtain ⟨vcalls, hSplit, hVLog, _⟩ :=
      splSafe_initialize_vault_account_ok (pool := pool) (token := token) (system := system)
        rt8r rt8l pool plan.expected_master mintAcc vaultAcc tokAcc payerAcc poV sysAcc
        plan.vault_preparation rFin lFin hTokId hC9
    exact ⟨rt8l, vcalls, rt8r, poV, hSplit, hInv8.1, hInv8.2, hVLog, hC9⟩
  split_ifs at h with hMasterCreate
  · simp only [Aeneas.Std.lift, bind_ok] at h
    obtain ⟨s, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨pOwn, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨⟨rM, rtM⟩, hCrM, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨cfM, hBrM, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases cfM with
    | Break res0 =>
      obtain ⟨rErr, hFr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      have hOk : rErr = .Ok created := (Prod.mk.inj (Result.ok_injective h)).1
      exact False.elim (try_from_residual_ne_ok_gb hBrM (hOk ▸ hFr))
    | Continue pairM =>
      have hCrMOk : rM = .Ok pairM := by
        cases rM with
        | Ok v =>
          unfold core.result.Result.Insts.CoreOpsTry.branch at hBrM
          cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hBrM); rfl
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hBrM
      rw [hCrMOk] at hCrM
      have hPNe : payerAcc.key ≠ vaultAcc.key :=
        hNeIdx pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX payerAcc hP
          (by unfold pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX; decide)
      have hMNe : aMaster.key ≠ vaultAcc.key :=
        hNeIdx pair_forest.FOREST_MASTER_ACCOUNT_INDEX aMaster hMaster
          (by unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX; decide)
      have hInvM : SplSafeCallLog pool token system rtM.2 ∧
          ∀ c ∈ rtM.2, SlotCreationExcludesKey vaultAcc.key c :=
        ⟨splSafe_create_pda_copy_owner_and_account solana (r0, l0) payerAcc pOwn aMaster sysAcc _ _
           (.Ok pairM) rtM hCrM hi.1,
         slotExcludes_create_pda_copy_oa_ok (r0, l0) rtM payerAcc pOwn aMaster sysAcc _ pool _ pairM
           hPNe hMNe hCrM hi.2⟩
      rcases pairM with ⟨poM, cpM⟩
      dsimp at h
      exact hStep0 rtM (some poM) (some cpM) hInvM h
  · exact hStep0 (r0, l0) none none hi h

/-! ## 3. Headline `AS8I` Genesis Bridge Theorem (SPL2-F4 & SPL2-F2) -/

private theorem as8i_spl_branch_extract {pool token system : solana_pubkey.Pubkey}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo) (hLen14 : accounts.val.length = 14)
    (data : Slice U8) (rent : solana_rent.Rent)
    (s : processor.SolanaPoolCpiRuntimeV1) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (hInit : initializeTrace solana pool accounts data rent () [] = .ok ((.Ok (), s), log30)) :
    ∃ (plan : pair_forest.InitializePlanV1)
      (masterAcc mintAcc vaultAcc tokAcc payerAcc sysAcc : solana_account_info.AccountInfo)
      (preCalls vcalls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
      (ws : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (rt8r : processor.SolanaPoolCpiRuntimeV1) (poV : solana_pubkey.Pubkey),
      Slice.index_usize accounts 0#usize = .ok masterAcc ∧
      Slice.index_usize accounts 9#usize = .ok mintAcc ∧
      Slice.index_usize accounts 10#usize = .ok vaultAcc ∧
      masterAcc.key = plan.expected_master ∧
      processor.plan_vault_initialization pool masterAcc.key mintAcc.key vaultAcc =
        .ok (.Ok plan.vault_preparation) ∧
      log30 = preCalls.map Entry.pool ++ vcalls.map Entry.pool ++ ws ∧
      SplSafeCallLog pool token system preCalls ∧
      (∀ c ∈ preCalls, SlotCreationExcludesKey vaultAcc.key c) ∧
      SplInitVaultCallLog pool token system vaultAcc.key vcalls ∧
      processor.initialize_vault_account (logged solana) (rt8r, preCalls) pool plan.expected_master
        mintAcc vaultAcc tokAcc payerAcc poV sysAcc plan.vault_preparation = .ok (.Ok (), (s, preCalls ++ vcalls)) ∧
      WritesOnly ws ∧
      (∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ ws → a.key ≠ vaultAcc.key) := by
  unfold initializeTrace nativeInitializeTrace at hInit
  trace_steps hInit
  all_goals
    try casesm* _ × _
    trace_steps hInit
    have he := Result.ok_injective hInit
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift, Result.ok.injEq]
    subst_vars
    first
    | (have h12 : pair_forest.require_exact_account_count accounts
          pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT = .ok (.Ok ()) := by
         assumption
       have hLen12 := require_exact_account_count_len accounts _ h12
       unfold pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT at hLen12
       change accounts.val.length = 12 at hLen12
       exact False.elim (by omega))
    | (have h12 : ∃ r u, pair_forest.require_exact_account_count accounts
          pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT = .ok r ∧
          core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue u) :=
         ⟨_, _, by assumption, by assumption⟩
       obtain ⟨r, u, hr, hbr⟩ := h12; cases u
       have hrOk : r = .Ok () := by
         cases r with
         | Ok v => cases v; rfl
         | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hbr
       have hLen12 := require_exact_account_count_len accounts _ (hrOk ▸ hr)
       unfold pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT at hLen12
       change accounts.val.length = 12 at hLen12
       exact False.elim (by omega))
    | (unfold create_initialize_accounts_v1Trace at *
       obtain ⟨calls, source, logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
       simp only [List.nil_append] at logEq
       have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by assumption
       have hPlan : ∃ plan, pair_forest.plan_initialize_accounts_v1 pool accounts = .ok (.Ok plan) ∧
           pair_forest.create_initialize_accounts_v1 (logged solana) pool accounts plan ((), []) =
             .ok (.Ok _, (_, calls)) :=
         ⟨_, by assumption, source⟩
       obtain ⟨plan, hPlanOk, hCreateOk⟩ := hPlan
       obtain ⟨masterAcc, mintAcc, vaultAcc, hM0, hM9, hV10, hMKey, hPV⟩ :=
         plan_initialize_accounts_master_and_vault eqRow pool accounts plan hPlanOk
       have hIdxOf : ∀ n : Usize, n.val < accounts.val.length → ∃ a, Slice.index_usize accounts n = .ok a :=
         fun n hn => ⟨accounts.val[n.val]'hn, by
           simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hn]⟩
       obtain ⟨tokAcc, hT11⟩ := hIdxOf 11#usize (by change 11 < _; omega)
       obtain ⟨payerAcc, hP12⟩ := hIdxOf 12#usize (by change 12 < _; omega)
       obtain ⟨sysAcc, hS13⟩ := hIdxOf 13#usize (by change 13 < _; omega)
       have hNeIdx : ∀ i a, Slice.index_usize accounts i = .ok a → i.val ≠ 10 → a.key ≠ vaultAcc.key := by
         intro i a hi hNe10
         exact unique_accounts_disjoint eqRow accounts hUniq i 10#usize a vaultAcc
           (fun hEq => hNe10 (by subst hEq; rfl)) hi hV10
       obtain ⟨preCalls, vcalls, rt8r, poV, hCallsEq, hPreSafe, hPreExcl, hVLog, hVCall⟩ :=
         create_initialize_accounts_vault_step (pool := pool) (token := token) (system := system)
           accounts plan () [] _ s calls mintAcc vaultAcc tokAcc payerAcc sysAcc
           hM9 hV10 hT11 hP12 hS13 hNeIdx hTokId hCreateOk ⟨.nil, fun _ hm => by cases hm⟩
       obtain ⟨ws, hWsEq, hWO, hWsExcl⟩ :=
         initializeWrites_excludes_key accounts _ _ _ _ _ vaultAcc.key
           (fun i a hi hLt => hNeIdx i a hi (by omega)) (by assumption)
       rw [hCallsEq] at hVCall
       exact ⟨plan, masterAcc, mintAcc, vaultAcc, tokAcc, payerAcc, sysAcc, preCalls, vcalls, ws, rt8r, poV,
         hM0, hM9, hV10, hMKey, hPV, by rw [hWsEq, logEq, hCallsEq, List.map_append],
         hPreSafe, hPreExcl, hVLog, hVCall, hWO, hWsExcl⟩)

private theorem processTraceAt7S_init_of_as8i {sp : TerminalSpec}
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (infos : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTr : processTraceAt7S (sp := sp) env pool infos data [] = .ok (.Ok (), log))
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]) :
    ∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      initializeTrace solana pool infos data rent () [] = .ok ((.Ok (), ()), log30) ∧
      log = log30.map liftEntry30 := by
  have hBindP : ∀ {α β : Type} (m : Result α) (f : α → Trace32 processor.SolanaPoolCpiRuntimeV1 β)
      (s : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (b : β) (sOut : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
      StateT.bind (plain32 m) f s = .ok (b, sOut) → ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
    intro α β m f s b sOut h
    unfold StateT.bind plain32 at h
    obtain ⟨⟨a, s1⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨a', ha', heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hm
    rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
    exact ⟨a', ha', hf⟩
  have hPlainOk : ∀ {α : Type} (m : Result α)
      (s : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (b : α) (sOut : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
      plain32 m s = .ok (b, sOut) → m = .ok b ∧ s = sOut := by
    intro α m s b sOut h
    unfold plain32 at h
    obtain ⟨a, ha, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hp := Prod.mk.inj (Result.ok_injective heq); cases hp.1; cases hp.2; exact ⟨ha, rfl⟩
  have hBindT : ∀ {α β : Type} (t : Trace32 processor.SolanaPoolCpiRuntimeV1 α)
      (f : α → Trace32 processor.SolanaPoolCpiRuntimeV1 β)
      (s : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) (b : β) (sOut : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
      StateT.bind t f s = .ok (b, sOut) → ∃ a s1, t s = .ok (a, s1) ∧ f a s1 = .ok (b, sOut) := by
    intro α β t f s b sOut h
    unfold StateT.bind at h
    obtain ⟨⟨a, s1⟩, ht, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    exact ⟨a, s1, ht, hf⟩
  have hDisp : dispatchTraceAt7S (sp := sp) env pool infos data [] = .ok (.Ok (.Ok ()), log) := by
    unfold processTraceAt7S at hTr
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
      SeqRight.seqRight] at hTr
    obtain ⟨_, _, hTr⟩ := hBindP _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := hBindP _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := hBindP _ _ _ _ _ hTr
    obtain ⟨r0, _, hTr⟩ := hBindP _ _ _ _ _ hTr
    obtain ⟨cf, hcf, hTr⟩ := hBindP _ _ _ _ _ hTr
    cases r0 with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm; subst cf
      obtain ⟨hBad, _⟩ := hPlainOk _ _ _ _ hTr
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
      obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
      cases Result.ok_injective hBad
    | Ok u0 =>
      have hcfEq : cf = .Continue u0 := Result.ok_injective hcf.symm; subst cf
      by_cases hLt : Slice.len data < 4#usize
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨hBad, _⟩ := hPlainOk _ _ _ _ hTr; cases Result.ok_injective hBad
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨r1, log1, hD, hTr⟩ := hBindT _ _ _ _ _ hTr
        cases r1 with
        | Err e => obtain ⟨hBad, _⟩ := hPlainOk _ _ _ _ hTr; cases Result.ok_injective hBad
        | Ok res =>
          cases res with
          | Ok u2 => cases u2; obtain ⟨_, hLogEq⟩ := hPlainOk _ _ _ _ hTr; subst hLogEq; exact hD
          | Err e =>
            obtain ⟨_, _, hTr⟩ := hBindP _ _ _ _ _ hTr
            obtain ⟨_, _, hTr⟩ := hBindP _ _ _ _ _ hTr
            obtain ⟨hBad, _⟩ := hPlainOk _ _ _ _ hTr; cases Result.ok_injective hBad
  unfold dispatchTraceAt7S at hDisp
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDisp
  obtain ⟨magic, hMagicSlice, hDisp⟩ := hBindP _ _ _ _ _ hDisp
  obtain ⟨s0, hs0Slice, hDisp⟩ := hBindP _ _ _ _ _ hDisp
  obtain ⟨b, hbEq, hDisp⟩ := hBindP _ _ _ _ _ hDisp
  have hMagVal : magic.val = data.val.take 4 := by
    simp only [core.slice.index.Slice.index] at hMagicSlice
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hMagicSlice
    dsimp only at hMagicSlice
    split at hMagicSlice
    · have he := Result.ok_injective hMagicSlice
      rw [← he]; simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
    · exact False.elim (by have := congrArg Result.match hMagicSlice; simp at this)
  have hs0Val : s0.val = [65#u8, 83#u8, 56#u8, 73#u8] := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice] at hs0Slice
    have he := Result.ok_injective hs0Slice
    rw [← he]; simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, Array.make_val]
  have hMagEqS0 : magic = s0 := by
    apply Slice.ext
    exact hMagVal.trans (hMagic.trans hs0Val.symm)
  have hbTrue : b = true := by
    rw [AspisRefine.PoolHash3.byte_slice_eq3, hMagEqS0] at hbEq
    simpa using (Result.ok_injective hbEq).symm
  subst hbTrue
  simp only [↓reduceIte] at hDisp
  obtain ⟨r, hr, hDisp⟩ := hBindP _ _ _ _ _ hDisp
  obtain ⟨cf, hcf, hDisp⟩ := hBindP _ _ _ _ _ hDisp
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm; subst cf
    obtain ⟨hBad, _⟩ := hPlainOk _ _ _ _ hDisp
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
    obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
    cases Result.ok_injective hBad
  | Ok rent =>
    have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm; subst cf
    obtain ⟨⟨r1, rtOut⟩, log1, hInit32, hDisp⟩ := hBindT _ _ _ _ _ hDisp
    obtain ⟨hOk, hLogEq⟩ := hPlainOk _ _ _ _ hDisp
    have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
    subst hr1; subst hLogEq; cases rtOut
    unfold initializeTrace32 liftTrace30 at hInit32
    obtain ⟨⟨a30, log30⟩, hInit30, hEq30⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInit32
    rcases Prod.mk.inj (Result.ok_injective hEq30) with ⟨rfl, rfl⟩
    exact ⟨rent, log30, hr, hInit30, by simp⟩

/-- **SPL2-F4 & SPL2-F2 Genesis Bridge (`as8i_spl_establishes_vault_spec_and_shape`)**:
For ANY committed 14-account SPL `AS8I` Pool root `e`:
- Proves from the pinned Pool `AS8I` code (`AspisX2`) that the initialized vault `vaultAcc = infos[10]`
  has canonical Pool vault PDA address, canonical Pool vault authority PDA `authority`
  (`Canonical11 pool authority`), clean empty 165-byte `Tokenkeg`-owned post-state
  (`Initial11 token mintAcc.key authority (e.post vaultAcc.key)` and
  `splVaultAmount (e.post vaultAcc.key) = 0`), covering BOTH `CreateAndInitialize` and
  `InitializedEmpty`.
- Proves that whenever `SafeAuthorityOwner pool token system (e.pre authority)` holds at genesis
  (in particular, whenever `(e.pre authority).copied_owner = system`, i.e., an uncreated PDA),
  `SplVaultShape pool token system sv e.post` holds at `e.post` — with ZERO assumed `Initial11`,
  ZERO assumed `Canonical11`, and ZERO assumed `SplVaultShape`, locking out every third program
  `thirdProg ∉ {system, pool, token}` from owning `sv.authority`! -/
theorem as8i_spl_establishes_vault_spec_and_shape
    {sp : TerminalSpec} {pool token system : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cells ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (env : InvocationSyscalls7) (e : Execution21)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hEq : e = .call ix infos sg b a ok body)
    (hSucc : e.RootSuccess)
    (hEp : PoolRootEntrypointNoG2 sp env pool cells lamports rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost e)
    (hReadback : ∀ log, processTraceAt7S (sp := sp) env pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost e.pre log)
    (hMagic : ix.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hLen14 : infos.val.length = 14) :
    ∃ (masterAcc mintAcc vaultAcc : solana_account_info.AccountInfo)
      (authority : solana_pubkey.Pubkey) (vaultBump authorityBump : U8),
      Slice.index_usize infos 0#usize = .ok masterAcc ∧
      Slice.index_usize infos 9#usize = .ok mintAcc ∧
      Slice.index_usize infos 10#usize = .ok vaultAcc ∧
      vault.pool_v1_vault_token_account_address pool masterAcc.key = .ok (vaultAcc.key, vaultBump) ∧
      vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (authority, authorityBump) ∧
      let sv : SplVaultSpec := ⟨vaultAcc.key, mintAcc.key, authority, e.post vaultAcc.key⟩
      Canonical11 pool sv.authority ∧
      Initial11 token sv.mint sv.authority sv.initial ∧
      splVaultAmount (e.post sv.vaultKey) = 0 ∧
      (SafeAuthorityOwner pool token system (e.pre authority) →
        SplVaultShape pool token system sv e.post) := by
  cases hEp with
  | mk ix' infos' sg' b' a' ok' body' hEq' hProg hProc hFaith hRow hOwner hEntryData _ =>
    have hSame := hEq.symm.trans hEq'
    cases hSame
    obtain ⟨log, hLog⟩ := processAt7_success_loggedS (sp := sp) env pool infos ix.data.slice hProc
    have hEnd : e.post = fold32 rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost e.pre log := hFaith hSucc log hLog
    have hInBAll : WriteLogInBounds32 rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost e.pre log :=
      writeLogInBounds32_of_own_rowS (sp := sp) env pool infos ix.data.slice
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e.pre log hLog
        (hRow log hLog)
    have hRBLog := hReadback log hLog
    obtain ⟨rent, log30, _, hInit, hMap⟩ :=
      processTraceAt7S_init_of_as8i env pool infos ix.data.slice log hLog hMagic
    obtain ⟨plan, masterAcc, mintAcc, vaultAcc, tokAcc, payerAcc, sysAcc, preCalls, vcalls, ws,
      rt8r, poV, hM0, hM9, hV10, hMKey, hPV, hSplit, hPreSafe, hPreExcl, hVLog, hVCall, hWO, hWsExcl⟩ :=
      as8i_spl_branch_extract (pool := pool) (token := token) (system := system)
        rows.eqRow rows.tokenId infos hLen14 ix.data.slice rent () log30 hInit
    rw [hMap, hSplit, List.map_append] at hInBAll
    have hInBWs := (writeLogInBounds32_append _ _ _ _ _ _ _ _).mp hInBAll |>.2
    rw [fold32_map_liftEntry30] at hInBWs
    have hWsSrc : ∀ acc lo hi bytes ans, Entry.WRITE acc lo hi bytes ans ∈ ws →
        lo.val ≤ hi.val ∧ hi.val - lo.val = bytes.val.length ∧
        ans = .Ok () ∧ account_write.write_account_data_v1 acc lo hi bytes = .ok (.Ok ()) := by
      intro acc lo hi bytes ans hM
      obtain ⟨_, _, _, _, _, _, hChk, hAns, hOk⟩ :=
        Write6.every_write_source rows.eqRow solana pool system infos .initialize log30
          rows.systemId (.initialize ix.data.slice rent () () log30 hInit)
          acc lo hi bytes ans (hSplit ▸ List.mem_append_right _ hM)
      exact ⟨hChk.1, hChk.2.1, hAns, hOk⟩
    have hPostEqCalls : e.post vaultAcc.key =
        fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre
          (preCalls.map Entry.pool ++ vcalls.map Entry.pool) vaultAcc.key := by
      rw [hEnd, hMap, fold32_map_liftEntry30, hSplit, fold_append]
      exact fold_writesOnly_untouched rows.writeFrame ws hWO vaultAcc.key hWsExcl
        (fun acc lo hi bs ans hM => (hWsSrc acc lo hi bs ans hM).2.2.1) _
    -- Analyze BOTH branches of `plan.vault_preparation`:
    cases hPrep : plan.vault_preparation with
    | CreateAndInitialize =>
      rw [hPrep] at hPV hVCall
      have hEmptyV := (plan_vault_initialization_create_empty rows.eqRow rows.systemId pool
        masterAcc.key mintAcc.key vaultAcc hPV).2
      obtain ⟨preSeg, rt1r, ix18, infos18, copy, hCallsSplit, hInvRaw18, hInfos18_0, hCopyChk⟩ :=
        initialize_vault_create_copy_and_check rows.clone rt8r preCalls pool plan.expected_master
          mintAcc vaultAcc tokAcc payerAcc poV sysAcc () (preCalls ++ vcalls) hVCall
      obtain ⟨tok, canonical, tokProg, authority, vBump, aBump,
        hParseCopy, hVAddr, hTokProg, hAuthAddr, hKeyCan, hCopyOwn, hMintEq, hAuthEq, hAmt0, hClean⟩ :=
        AspisRefine.Pool.VaultConfig.checked_copy rows.eqRow pool plan.expected_master mintAcc.key
          vaultAcc copy hCopyChk
      have hTokProgEq : tokProg = token := Result.ok_injective (hTokProg.symm.trans rows.tokenId)
      rw [hTokProgEq] at hCopyOwn
      -- Bridge `copy` to `e.post vaultAcc.key` via SPL-R1 (`.invoke_copy_v1` readback):
      have hPostIsCopy : e.post vaultAcc.key = copy := by
        rw [hPostEqCalls, ← List.map_append, hCallsSplit, List.map_append, fold_append]
        -- Extract SPL-R1 on the `.invoke_copy_v1` entry from `hRBLog`:
        have hLogEq : log =
            ((preCalls ++ preSeg).map Entry.pool).map liftEntry30 ++
            ([Entry.pool (.invoke_copy_v1 rt1r () ix18 infos18 0#usize (.Ok copy))].map liftEntry30 ++
             ws.map liftEntry30) := by
          rw [hMap, hSplit, ← List.map_append, hCallsSplit]
          simp [List.map_append, List.append_assoc]
        rw [hLogEq] at hRBLog
        have hRBMid := (signedCopyTwoCpiReadbackRow32_append _ _ _ _ _ _ _ _ _ hRBLog).2
        have hRBOne := (signedCopyTwoCpiReadbackRow32_append _ _ _ _ _ _ _ _ _ hRBMid).1
        have hAt := hRBOne.1 hInvRaw18 vaultAcc hInfos18_0
        simpa only [List.map_cons, List.map_nil, fold, List.foldl, effect, poolEffect,
          fold32_map_liftEntry30] using hAt
      have hPreLen0 : (e.pre vaultAcc.key).copied_data.deref.val.length = 0 := by
        have hEB : (cells vaultAcc.data).val = [] := hDataEmpty infos 10#usize vaultAcc hV10 hEmptyV
        rw [(hEntryData 10#usize vaultAcc hV10).symm, hEB]; rfl
      have hMidLen0 :
          ((fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre (preCalls.map Entry.pool)) vaultAcc.key).copied_data.deref.val.length = 0 := by
        rw [fold_slotCreationExcludesKey_untouched rows.unsignedFrame rows.signedFrame hCopyOA
          hUnseeded rows.transferMeta hPreExcl e.pre]
        exact hPreLen0
      refine ⟨masterAcc, mintAcc, vaultAcc, authority, vBump, aBump, hM0, hM9, hV10,
        by rw [hMKey, hKeyCan]; exact hVAddr, by rw [hMKey]; exact hAuthAddr,
        ⟨plan.expected_master, aBump, hAuthAddr⟩, ?_, ?_, ?_⟩
      · -- `Initial11 token mintAcc.key authority (e.post vaultAcc.key)`:
        rw [hPostIsCopy]
        exact ⟨hCopyOwn, rows.tokenId, tok, hParseCopy, hMintEq, hAuthEq, hClean⟩
      · -- `splVaultAmount (e.post vaultAcc.key) = 0`:
        rw [hPostIsCopy]
        have hF := parse_legacy_token_account_facts copy tok hParseCopy
        rw [hF.2.2.1, hAmt0]; rfl
      · -- `SafeAuthorityOwner pool token system (e.pre authority) → SplVaultShape`:
        intro hAuthPre
        have hAuthPreCalls := fold_splSafeCallLog_preserves_safeAuthority (v := rows.verifier) (w := rows.writePost)
          rows.systemId rows.tokenId rows.hPoolNeTok rows.builders hTokOwner hSplCpi
          preCalls hPreSafe e.pre authority hAuthPre
        have hAuthVCalls := fold_splInitVaultCallLog_preserves_safeAuthority (v := rows.verifier) (w := rows.writePost)
          rows.systemId rows.tokenId rows.hPoolNeTok rows.builders hTokOwner hSplCpi
          vcalls hVLog _ (fun _ => hMidLen0) (hTransferPres _ (vcalls.map Entry.pool)) authority hAuthPreCalls
        have hAuthPost : SafeAuthorityOwner pool token system (e.post authority) := by
          rw [hEnd, hMap, fold32_map_liftEntry30, hSplit, fold_append]
          refine fold_writesOnly_preserves_safeAuthority rows.writeBoundary ws hWO hWsSrc _ hInBWs authority ?_
          rw [fold_append]; exact hAuthVCalls
        have hInit11 : Initial11 token mintAcc.key authority (e.post vaultAcc.key) := by
          rw [hPostIsCopy]
          exact ⟨hCopyOwn, rows.tokenId, tok, hParseCopy, hMintEq, hAuthEq, hClean⟩
        exact ⟨by rw [hPostIsCopy]; exact hCopyOwn, rfl,
          initial_live13 token mintAcc.key authority (e.post vaultAcc.key) hInit11, hAuthPost⟩
    | InitializedEmpty =>
      rw [hPrep] at hPV hVCall
      have hReqEx := AspisRefine.Pool.VaultConfig.existing_plan_checked pool masterAcc.key mintAcc.key vaultAcc hPV
      have hOwnSync : (e.pre vaultAcc.key).copied_owner = vaultAcc.owner := (hOwner 10#usize vaultAcc hV10).symm
      have hDataSync : (e.pre vaultAcc.key).copied_data.deref = cells vaultAcc.data :=
        (hEntryData 10#usize vaultAcc hV10).symm
      obtain ⟨tok, canonical, tokProg, authority, vBump, aBump,
        hParsePre, hVAddr, hTokProg, hAuthAddr, hKeyCan, hPreOwn, hMintEq, hAuthEq, hAmt0, hClean⟩ :=
        checked_existing_carried rows.eqRow rows.hBorrowCarried pool masterAcc.key mintAcc.key vaultAcc
          e.pre hOwnSync hDataSync hReqEx
      have hTokProgEq : tokProg = token := Result.ok_injective (hTokProg.symm.trans rows.tokenId)
      rw [hTokProgEq] at hPreOwn
      have hNoVCalls : vcalls = [] := by
        have hNo := AspisRefine.Pool.VaultConfig.existing_initialization_no_calls (logged solana) (rt8r, preCalls)
          pool plan.expected_master mintAcc vaultAcc tokAcc payerAcc sysAcc poV
        have hPair := (Prod.mk.inj (Result.ok_injective (hNo.symm.trans hVCall))).2
        have hLEq : preCalls = preCalls ++ vcalls := (Prod.mk.inj hPair).2
        simpa using hLEq.symm
      subst hNoVCalls
      have hPostIsPre : e.post vaultAcc.key = e.pre vaultAcc.key := by
        rw [hPostEqCalls]
        simp only [List.map_nil, List.append_nil]
        exact fold_slotCreationExcludesKey_untouched rows.unsignedFrame rows.signedFrame hCopyOA
          hUnseeded rows.transferMeta hPreExcl e.pre
      refine ⟨masterAcc, mintAcc, vaultAcc, authority, vBump, aBump, hM0, hM9, hV10,
        by rw [hKeyCan]; exact hVAddr, hAuthAddr,
        ⟨masterAcc.key, aBump, hAuthAddr⟩, ?_, ?_, ?_⟩
      · rw [hPostIsPre]
        exact ⟨hPreOwn, rows.tokenId, tok, hParsePre, hMintEq, hAuthEq, hClean⟩
      · rw [hPostIsPre]
        have hF := parse_legacy_token_account_facts (e.pre vaultAcc.key) tok hParsePre
        rw [hF.2.2.1, hAmt0]; rfl
      · intro hAuthPre
        have hAuthPreCalls := fold_splSafeCallLog_preserves_safeAuthority (v := rows.verifier) (w := rows.writePost)
          rows.systemId rows.tokenId rows.hPoolNeTok rows.builders hTokOwner hSplCpi
          preCalls hPreSafe e.pre authority hAuthPre
        have hAuthPost : SafeAuthorityOwner pool token system (e.post authority) := by
          rw [hEnd, hMap, fold32_map_liftEntry30, hSplit, fold_append]
          refine fold_writesOnly_preserves_safeAuthority rows.writeBoundary ws hWO hWsSrc _ hInBWs authority ?_
          simpa only [List.map_nil, List.append_nil] using hAuthPreCalls
        have hInit11 : Initial11 token mintAcc.key authority (e.post vaultAcc.key) := by
          rw [hPostIsPre]
          exact ⟨hPreOwn, rows.tokenId, tok, hParsePre, hMintEq, hAuthEq, hClean⟩
        exact ⟨by rw [hPostIsPre]; exact hPreOwn, rfl,
          initial_live13 token mintAcc.key authority (e.post vaultAcc.key) hInit11, hAuthPost⟩

/-- Corollary: when the canonical vault authority PDA `authority` starts System-owned at Solana
genesis (`(e.pre authority).copied_owner = system`), `authority ≠ system`, and
`∀ inc, SOLANA_INCINERATOR_ID = .ok inc → authority ≠ inc` (explicit pre-genesis deployment checks;
the off-curve non-signer property is carried by `SPL-R4`/`SPL-R5` and Agave's off-curve PDA
derivation), a committed 14-account SPL `AS8I` establishes both `SplVaultSpecValid pool token system sv`
and `SplVaultShape pool token system sv e.post`. -/
theorem as8i_spl_establishes_full_valid_and_shape
    {sp : TerminalSpec} {pool token system : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cells ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    (env : InvocationSyscalls7) (e : Execution21)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (hEq : e = .call ix infos sg b a ok body)
    (hSucc : e.RootSuccess)
    (hEp : PoolRootEntrypointNoG2 sp env pool cells lamports rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost e)
    (hReadback : ∀ log, processTraceAt7S (sp := sp) env pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost e.pre log)
    (hMagic : ix.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hLen14 : infos.val.length = 14)
    (hGenesisSys : ∀ masterAcc authority bump,
      Slice.index_usize infos 0#usize = .ok masterAcc →
      vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (authority, bump) →
      (e.pre authority).copied_owner = system ∧
      authority ≠ system ∧
      (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → authority ≠ inc)) :
    ∃ (masterAcc mintAcc vaultAcc : solana_account_info.AccountInfo)
      (authority : solana_pubkey.Pubkey) (vaultBump authorityBump : U8),
      Slice.index_usize infos 0#usize = .ok masterAcc ∧
      Slice.index_usize infos 9#usize = .ok mintAcc ∧
      Slice.index_usize infos 10#usize = .ok vaultAcc ∧
      vault.pool_v1_vault_token_account_address pool masterAcc.key = .ok (vaultAcc.key, vaultBump) ∧
      vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (authority, authorityBump) ∧
      let sv : SplVaultSpec := ⟨vaultAcc.key, mintAcc.key, authority, e.post vaultAcc.key⟩
      SplVaultSpecValid pool token system sv ∧
      SplVaultShape pool token system sv e.post ∧
      splVaultAmount (e.post sv.vaultKey) = 0 := by
  have hSysNeTok : system ≠ token := rows.builders.2.2.2.2.2.2.2 system token rows.systemId rows.tokenId
  obtain ⟨masterAcc, mintAcc, vaultAcc, authority, vBump, aBump,
    hM0, hM9, hV10, hVAddr, hAuthAddr, hCan, hInit11, hAmt0, hShapeOf⟩ :=
    as8i_spl_establishes_vault_spec_and_shape rows hUnseeded hCopyOA hDataEmpty hTransferPres
      hTokOwner hSplCpi env e ix infos sg b a ok body hEq hSucc hEp hReadback hMagic hLen14
  obtain ⟨hPreSys, hNeSys, hNeInc⟩ := hGenesisSys masterAcc authority aBump hM0 hAuthAddr
  refine ⟨masterAcc, mintAcc, vaultAcc, authority, vBump, aBump,
    hM0, hM9, hV10, hVAddr, hAuthAddr,
    ⟨hInit11, hCan, hNeSys, hNeInc⟩,
    hShapeOf (safeAuthorityOwner_of_system hSysNeTok hPreSys),
    hAmt0⟩

#print axioms initialize_vault_create_copy_and_check
#print axioms checked_existing_carried
#print axioms as8i_spl_establishes_vault_spec_and_shape
#print axioms as8i_spl_establishes_full_valid_and_shape

end AspisE2E.Spl

