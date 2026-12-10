import AspisVaultPoolFold12
import AspisStateHandlerLogs5
import AspisVaultEveryWrite6

/-!
Foreign-CPI provenance for `initializeTrace`, `checkpointTrace`, and `depositTrace`,
extracted verbatim from `archive/codex/ds-inv-20261208:proofs/sequence-invariants/PoolDoubleSpendPreserve58.lean`
(lines 763-1744) without any `TxClassFee58` dependency.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.ForeignPoolCpis

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30 AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.State AspisRefine.State.Log5

attribute [local instance] Classical.propDecidable

theorem system_built_program_id (builders : SystemBuilders12)
    (ix : solana_instruction.Instruction) (h : SystemBuilt ix) :
    ∃ sys, solana_sdk_ids.system_program.id = .ok sys ∧ ix.program_id = sys := by
  obtain ⟨hCr, hTr, hAl, hAs, hCrS, hAlS, hAsS, _⟩ := builders
  cases h with
  | create _ _ _ _ _ h => exact hCr _ _ _ _ _ _ h
  | transfer _ _ _ h => exact hTr _ _ _ _ h
  | allocate _ _ h => exact hAl _ _ _ h
  | assign _ _ h => exact hAs _ _ _ h
  | createSeed _ _ _ _ _ _ _ h => exact hCrS _ _ _ _ _ _ _ _ h
  | allocateSeed _ _ _ _ _ h => exact hAlS _ _ _ _ _ _ h
  | assignSeed _ _ _ _ h => exact hAsS _ _ _ _ _ h

theorem system_built_ne_pool (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (ix : solana_instruction.Instruction) (h : SystemBuilt ix) :
    ix.program_id ≠ pool := by
  obtain ⟨sys, hSys, hId⟩ := system_built_program_id builders ix h
  rw [hId]
  exact Ne.symm (hPoolNeSys sys hSys)

/-- Every CPI in a call log whose instructions are foreign to `pool` (`program_id ≠ pool`). -/
def ForeignPoolLog {R : Type} (pool : solana_pubkey.Pubkey) (state : R × List (CallRecord R)) : Prop :=
  ∀ record ∈ state.2, (instruction record).program_id ≠ pool

private theorem append_foreign {R A : Type} (pool : solana_pubkey.Pubkey)
    (initial final : R × List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (answer : A)
    (hx : ∀ before after answer, (instruction (record before after answer)).program_id ≠ pool)
    (hi : ForeignPoolLog pool initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer, final)) :
    ForeignPoolLog pool final := by
  unfold appendCall at h
  obtain ⟨⟨a, s⟩, _, hEq⟩ := bind_ok_inv _ _ _ h
  have hPair := Result.ok_injective hEq
  cases hPair
  intro rec hrec
  rcases List.mem_append.mp hrec with h1 | h2
  · exact hi rec h1
  · obtain rfl := List.mem_singleton.mp h2
    exact hx initial.1 s answer

private theorem invoke_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

theorem invoke_signed_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_copy_two_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

theorem invoke_signed_copy_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_owner_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (ownerIndex accountIndex : Usize)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_two_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

theorem foreign_create_or_allocate_pda_copy_owner_and_account {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime
      payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_copy_owner_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_copy_owner_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_create_or_allocate_pda_copy {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime
      payer account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_copy_foreign pool inst _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_copy_foreign pool inst _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_create_or_allocate_pda_copy_two {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_two_v1 (logged inst) runtime
      payer account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_copy_two_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_copy_two_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_copy_two_foreign pool inst _ _ _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_prepare_fresh_deposit_page {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (payer page system_program : solana_account_info.AccountInfo)
    (lane_key : solana_pubkey.Pubkey) (page_number : U64) (bump : U8)
    (preparation : processor.FreshPdaPreparationV1) (is_native : Bool) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Option Usize × Option U64) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_fresh_deposit_page_v1 (logged inst) program_id payer page system_program
      lane_key page_number bump preparation is_native rent runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.prepare_fresh_deposit_page_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ (by assumption) hi
    | exact foreign_create_or_allocate_pda_copy_two builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem foreign_prepare_deposit_writable_page {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane_account current_page : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (is_native : Bool) (token_start : Usize)
    (rent : solana_rent.Rent) (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Usize × Option Usize × Option U64) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) program_id accounts lane_account
      current_page mode is_native token_start rent runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_prepare_fresh_deposit_page builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem deposit_identity_program_id (program pool token : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount =
      .ok (.Ok p)) : p.instruction.program_id = token := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact Result.ok_injective ((by assumption : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok _).symm.trans hTok)

theorem native_deposit_identity_system_built (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (rent : solana_rent.Rent) (p : vault.NativeDepositTransferPlanV1)
    (h : vault.plan_native_deposit_transfer_from_identity_v1 program pool identity accounts amount rent =
      .ok (.Ok p)) : SystemBuilt p.instruction := by
  unfold vault.plan_native_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact .transfer _ _ _ (by assumption)

def DepositPlanForeign (pool : solana_pubkey.Pubkey) : pair_forest.DepositTransferPlanV1 → Prop
  | .Spl sp => sp.instruction.program_id ≠ pool
  | .Native np => np.instruction.program_id ≠ pool

theorem deposit_plan_foreign (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (start count : Usize) (is_native : Bool) (rent : solana_rent.Rent)
    (p : pair_forest.DepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 pool accounts inputs start count is_native rent = .ok (.Ok p)) :
    DepositPlanForeign pool p := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  cases is_native
  · simp only [Bool.false_eq_true, ite_false] at h
    trace_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      dsimp only [DepositPlanForeign]
      have hId := deposit_identity_program_id pool _ token inputs.master.identity _ inputs.amount _ hTok (by assumption)
      rw [hId]
      exact Ne.symm hPoolNeTok
  · simp only [ite_true] at h
    trace_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      dsimp only [DepositPlanForeign]
      exact system_built_ne_pool builders pool hPoolNeSys _
        (native_deposit_identity_system_built pool _ inputs.master.identity _ inputs.amount rent _ (by assumption))

theorem adjust_deposit_plan_foreign (pool : solana_pubkey.Pubkey)
    (p p' : pair_forest.DepositTransferPlanV1) (extra : Option U64)
    (h : pair_forest.adjust_deposit_transfer_plan_v1 p extra = .ok (.Ok p'))
    (hp : DepositPlanForeign pool p) :
    DepositPlanForeign pool p' := by
  cases p <;> unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
  · have he := core.result.Result.Ok.inj (Result.ok_injective h)
    subst he
    exact hp
  · cases extra with
    | none =>
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      subst he
      exact hp
    | some e =>
      accepted_steps h
      all_goals
        have he := core.result.Result.Ok.inj (Result.ok_injective h)
        cases he
        exact hp

private theorem invoke_copy_foreign {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer, final))
    (hi : ForeignPoolLog pool initial) (hx : ix.program_id ≠ pool) : ForeignPoolLog pool final := by
  dsimp only [logged] at h
  refine append_foreign pool initial final _ _ answer ?_ hi h
  intros; exact hx

theorem foreign_settle_deposit_transfer {R : Type} (pool : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey) (runtime : R × List (CallRecord R))
    (accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
    (p : pair_forest.DepositTransferPlanV1)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.settle_deposit_transfer_v1 (logged inst) program_id runtime accounts token_start p = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime)
    (hp : DepositPlanForeign pool p) :
    ForeignPoolLog pool final := by
  cases p with
  | Spl sp =>
    unfold pair_forest.settle_deposit_transfer_v1 at h
    trace_steps h
    all_goals
      try (have he := congrArg Prod.snd (Result.ok_injective h); cases he)
      first
      | exact hi
      | exact invoke_copy_two_foreign pool inst _ _ _ _ _ _ _ (by assumption) hi hp
  | Native np =>
    unfold pair_forest.settle_deposit_transfer_v1 at h
    trace_steps h
    all_goals
      try (have he := congrArg Prod.snd (Result.ok_injective h); cases he)
      first
      | exact hi
      | exact invoke_foreign pool inst _ _ _ _ _ (by assumption) hi hp
      | exact invoke_copy_foreign pool inst _ _ _ _ _ _ (by assumption) hi hp
      | exact invoke_copy_two_foreign pool inst _ _ _ _ _ _ _ (by assumption) hi hp

private theorem rootWrites_only_writes {R : Type}
    (pa : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (initial out : List (Entry R))
    (h : rootWrites pa pw initial = .ok (.Ok (), out)) :
    ∀ e ∈ out, e ∈ initial ∨ ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals
    simp only [Aeneas.Std.lift, bind_ok] at h
    trace_steps h
    all_goals
      have he2 := Result.ok_injective h
      cases he2
      intro e heOut
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at heOut
      first
      | (rcases heOut with h1 | h2
         · exact Or.inl h1
         · exact Or.inr ⟨_, _, _, _, _, h2⟩)
      | (rcases heOut with h1 | h2 | h3
         · exact Or.inl h1
         · exact Or.inr ⟨_, _, _, _, _, h2⟩
         · exact Or.inr ⟨_, _, _, _, _, h3⟩)

private theorem depositWrites_only_writes {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (writable : Usize) (created : Option Usize)
    (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (), out)) :
    ∀ e ∈ out, e ∈ initial ∨ ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    try casesm* Unit
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    intro e heOut
    have hRW := rootWrites_only_writes (R := R) _ _ _ _ (by assumption) e heOut
    rcases hRW with hOld | hW
    · simp only [List.mem_append, List.mem_singleton] at hOld
      rcases hOld with hInit | hLane
      · exact Or.inl hInit
      · exact Or.inr ⟨_, _, _, _, _, hLane⟩
    · exact Or.inr hW

theorem deposit_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : depositTrace inst pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    (∀ c, .pool c ∈ out → (instruction c).program_id ≠ pool) ∧
    (∀ c, .verifier c ∉ out) := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Result.ok.injEq] at *
    subst_vars
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre, hPrep, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post, hSettle, hPostEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
    simp only [List.nil_append] at hPreEq
    have hPreF : ForeignPoolLog pool (_, pre) :=
      foreign_prepare_deposit_writable_page builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ _ hPrep
        (fun _ hm => nomatch hm)
    have hPlanF := deposit_plan_foreign builders pool token hPoolNeSys hPoolNeTok hTok _ _ _ _ _ _ _ (by assumption)
    have hAdjF := adjust_deposit_plan_foreign pool _ _ _ (by assumption) hPlanF
    have hPostF : ForeignPoolLog pool (_, post) :=
      foreign_settle_deposit_transfer pool inst _ _ _ _ _ _ _ hSettle (fun _ hm => nomatch hm) hAdjF
    have hOnly := depositWrites_only_writes accounts _ _ _ _ _ _ (by assumption)
    constructor
    · intro c hc
      rcases hOnly (.pool c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [hPostEq, hPreEq] at hOld
        rcases List.mem_append.mp hOld with h1 | h2
        · obtain ⟨call, hcm, heq⟩ := List.mem_map.mp h1
          injection heq with hEq; subst hEq; exact hPreF call hcm
        · obtain ⟨call, hcm, heq⟩ := List.mem_map.mp h2
          injection heq with hEq; subst hEq; exact hPostF call hcm
      · cases hbad
    · intro c hc
      rcases hOnly (.verifier c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [hPostEq, hPreEq] at hOld
        rcases List.mem_append.mp hOld with h1 | h2
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
      · cases hbad

theorem checkpoint_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    (∀ c, .pool c ∈ out → (instruction c).program_id ≠ pool) ∧
    (∀ c, .verifier c ∉ out) := by
  unfold checkpointTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    unfold create_checkpoint_account_if_needed_v1Trace at *
    obtain ⟨calls, hCreate, hLogEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at hLogEq
    have hCallsF : ForeignPoolLog pool (s, calls) := by
      unfold pair_forest.create_checkpoint_account_if_needed_v1 at hCreate
      accepted_steps hCreate
      all_goals
        try casesm* _ × _
        try (have he := Result.ok_injective hCreate; cases he)
        first
        | (intro _ hm; exact False.elim (List.not_mem_nil hm))
        | exact foreign_create_or_allocate_pda_copy builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ (by assumption)
            (fun _ hm => False.elim (List.not_mem_nil hm))
    obtain ⟨_, _, _, _, _, _, hOutEq⟩ := checkpoint_suffix (R := R) _ _ _ _ _ _ _ (by assumption)
    rw [hOutEq, hLogEq]
    constructor
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hOld | h1 | h2
      · rcases List.mem_map.mp hOld with ⟨call, hcm, heq⟩
        injection heq with hEq
        subst hEq
        exact hCallsF call hcm
      · exact nomatch h1
      · exact nomatch h2
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hOld | h1 | h2
      · rcases List.mem_map.mp hOld with ⟨_, _, heq⟩; exact nomatch heq
      · exact nomatch h1
      · exact nomatch h2

theorem foreign_create_or_allocate_pda {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {account system_program_account : solana_account_info.AccountInfo}
    {exact_bytes : Usize} {owner : solana_pubkey.Pubkey} {signer_seeds : Slice (Slice U8)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : processor.create_or_allocate_pda_v1 (logged inst) runtime
      payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' first
      | exact hi
      | (apply invoke_foreign pool inst _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.transfer _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.create _ _ _ _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.allocate _ _ (by assumption))))
      | (apply invoke_signed_foreign pool inst _ _ _ _ _ _ (by assumption) _
           (system_built_ne_pool builders pool hPoolNeSys _ (.assign _ _ (by assumption))))

theorem foreign_initialize_vault_account {R : Type}
    (builders : SystemBuilders12) (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {program_id poolKey : solana_pubkey.Pubkey}
    {mint vault_account token_program payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {system_program_account : solana_account_info.AccountInfo}
    {preparation : processor.VaultPreparationV1}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : processor.initialize_vault_account (logged inst) runtime program_id poolKey
      mint vault_account token_program payer payer_owner system_program_account preparation = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.initialize_vault_account at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda builders pool hPoolNeSys inst (by assumption) hi
    | (apply invoke_copy_foreign pool inst _ _ _ _ _ _ (by assumption)
         (foreign_create_or_allocate_pda builders pool hPoolNeSys inst (by assumption) hi)
       have hEq : _ = token := Result.ok_injective ((by assumption : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok _).symm.trans hTok)
       change _ ≠ pool
       rw [hEq]
       exact Ne.symm hPoolNeTok)

theorem foreign_initialize_native_vault_account {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {program_id poolKey : solana_pubkey.Pubkey}
    {vault_account payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {system_program_account : solana_account_info.AccountInfo}
    {preparation : processor.VaultPreparationV1} {rent : solana_rent.Rent}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : processor.initialize_native_vault_account (logged inst) runtime program_id poolKey
      vault_account payer payer_owner system_program_account preparation rent = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold processor.initialize_native_vault_account at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem foreign_create_initialize_lane_if_needed {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize}
    {payer_owner_after_creation : Option solana_pubkey.Pubkey}
    {runtime : R × List (CallRecord R)}
    {answer : core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane
      payer_owner_after_creation runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

theorem foreign_create_native_initialize_lane_if_needed {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {lane : Usize}
    {payer_owner_after_creation : Option solana_pubkey.Pubkey}
    {runtime : R × List (CallRecord R)}
    {answer : core.result.Result (Option solana_pubkey.Pubkey × Option account_write.AccountCopyV1)
      solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) program_id accounts plan lane
      payer_owner_after_creation runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    first
    | exact hi
    | exact foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi

private theorem foreign_pda_step {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {runtime : R × List (CallRecord R)} {payer : solana_account_info.AccountInfo}
    {payer_owner : solana_pubkey.Pubkey} {account system_program_account : solana_account_info.AccountInfo}
    {exact_bytes : Usize} {owner : solana_pubkey.Pubkey} {signer_seeds : Slice (Slice U8)}
    {ans : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
      solana_program_error.ProgramError}
    {fin : R × List (CallRecord R)}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime
      payer payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (ans, fin))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool fin :=
  foreign_create_or_allocate_pda_copy_owner_and_account builders pool hPoolNeSys inst
    runtime payer payer_owner account system_program_account exact_bytes owner signer_seeds ans fin h hi

theorem foreign_create_initialize_accounts {R : Type}
    (builders : SystemBuilders12) (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {runtime : R × List (CallRecord R)}
    {answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_initialize_accounts_v1 (logged inst) program_id accounts plan runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  obtain ⟨ai, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai4, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai5, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
    cases r0 with
    | Err _ => cases Result.ok_injective h; exact hi
    | Ok _ =>
      obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
        cases r2 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
          cases r3 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
            cases r4 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
              cases r5 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                cases r6 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                  cases r7 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                    obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_initialize_vault_account builders pool token hPoolNeSys hPoolNeTok hTok inst h8 hi
                    cases r8 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ => cases Result.ok_injective h; exact hi
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨r, rt0⟩, hPda, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_pda_step builders pool hPoolNeSys inst hPda hi
    obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
      exact hi
    | Continue _ =>
      obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
      cases r0 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
        cases r1 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
          cases r2 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
            cases r3 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
              cases r4 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
                cases r5 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                  cases r6 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_create_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                    cases r7 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ =>
                      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                      obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                      have hi := foreign_initialize_vault_account builders pool token hPoolNeSys hPoolNeTok hTok inst h8 hi
                      cases r8 with
                      | Err _ => cases Result.ok_injective h; exact hi
                      | Ok _ => cases Result.ok_injective h; exact hi

theorem foreign_create_native_initialize_accounts {R : Type}
    (builders : SystemBuilders12) (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    {program_id : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {plan : pair_forest.InitializePlanV1} {rent : solana_rent.Rent} {runtime : R × List (CallRecord R)}
    {answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError}
    {final : R × List (CallRecord R)}
    (h : pair_forest.create_native_initialize_accounts_v1 (logged inst) program_id accounts plan rent runtime = .ok (answer, final))
    (hi : ForeignPoolLog pool runtime) : ForeignPoolLog pool final := by
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  obtain ⟨ai, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai1, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai2, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ai3, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
    cases r0 with
    | Err _ => cases Result.ok_injective h; exact hi
    | Ok _ =>
      obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
        cases r2 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
          cases r3 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
            cases r4 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
              cases r5 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                cases r6 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                  cases r7 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                    obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_initialize_native_vault_account builders pool hPoolNeSys inst h8 hi
                    cases r8 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ => cases Result.ok_injective h; exact hi
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨r, rt0⟩, hPda, h⟩ := bind_ok_inv _ _ _ h
    have hi := foreign_pda_step builders pool hPoolNeSys inst hPda hi
    obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
      exact hi
    | Continue _ =>
      obtain ⟨⟨r0, rt1⟩, h0, h⟩ := bind_ok_inv _ _ _ h
      have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h0 hi
      cases r0 with
      | Err _ => cases Result.ok_injective h; exact hi
      | Ok _ =>
        obtain ⟨⟨r1, rt2⟩, h1, h⟩ := bind_ok_inv _ _ _ h
        have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h1 hi
        cases r1 with
        | Err _ => cases Result.ok_injective h; exact hi
        | Ok _ =>
          obtain ⟨⟨r2, rt3⟩, h2, h⟩ := bind_ok_inv _ _ _ h
          have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h2 hi
          cases r2 with
          | Err _ => cases Result.ok_injective h; exact hi
          | Ok _ =>
            obtain ⟨⟨r3, rt4⟩, h3, h⟩ := bind_ok_inv _ _ _ h
            have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h3 hi
            cases r3 with
            | Err _ => cases Result.ok_injective h; exact hi
            | Ok _ =>
              obtain ⟨⟨r4, rt5⟩, h4, h⟩ := bind_ok_inv _ _ _ h
              have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h4 hi
              cases r4 with
              | Err _ => cases Result.ok_injective h; exact hi
              | Ok _ =>
                obtain ⟨⟨r5, rt6⟩, h5, h⟩ := bind_ok_inv _ _ _ h
                have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h5 hi
                cases r5 with
                | Err _ => cases Result.ok_injective h; exact hi
                | Ok _ =>
                  obtain ⟨⟨r6, rt7⟩, h6, h⟩ := bind_ok_inv _ _ _ h
                  have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h6 hi
                  cases r6 with
                  | Err _ => cases Result.ok_injective h; exact hi
                  | Ok _ =>
                    obtain ⟨⟨r7, rt8⟩, h7, h⟩ := bind_ok_inv _ _ _ h
                    have hi := foreign_create_native_initialize_lane_if_needed builders pool hPoolNeSys inst h7 hi
                    cases r7 with
                    | Err _ => cases Result.ok_injective h; exact hi
                    | Ok _ =>
                      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                      obtain ⟨⟨r8, rt9⟩, h8, h⟩ := bind_ok_inv _ _ _ h
                      have hi := foreign_initialize_native_vault_account builders pool hPoolNeSys inst h8 hi
                      cases r8 with
                      | Err _ => cases Result.ok_injective h; exact hi
                      | Ok _ => cases Result.ok_injective h; exact hi

private theorem initializeWrites_only_writes {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (), out)) :
    ∀ e ∈ out, e ∈ initial ∨ ∃ a lo hi b ans, e = .WRITE a lo hi b ans := by
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    subst_vars
    intro e heOut
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at heOut
    rcases heOut with hInit | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · exact Or.inl hInit
    · exact Or.inr ⟨_, _, _, _, _, h1⟩
    · exact Or.inr ⟨_, _, _, _, _, h2⟩
    · exact Or.inr ⟨_, _, _, _, _, h3⟩
    · exact Or.inr ⟨_, _, _, _, _, h4⟩
    · exact Or.inr ⟨_, _, _, _, _, h5⟩
    · exact Or.inr ⟨_, _, _, _, _, h6⟩
    · exact Or.inr ⟨_, _, _, _, _, h7⟩
    · exact Or.inr ⟨_, _, _, _, _, h8⟩
    · exact Or.inr ⟨_, _, _, _, _, h9⟩

/-- Every CPI in a successful `initializeTrace` (`AS8I`, both SPL and Native) targets
either System or Legacy SPL Token (`≠ pool`), and there are zero verifier CPIs. -/
theorem initialize_cpis_foreign {R : Type} (builders : SystemBuilders12)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hTok : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : initializeTrace inst pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    (∀ c, .pool c ∈ out → (instruction c).program_id ≠ pool) ∧
    (∀ c, .verifier c ∉ out) := by
  unfold initializeTrace nativeInitializeTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift, Result.ok.injEq] at *
    subst_vars
    try unfold create_initialize_accounts_v1Trace at *
    try unfold create_native_initialize_accounts_v1Trace at *
    obtain ⟨calls, source, logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    have hCallsF : ForeignPoolLog pool (s, calls) := by
      first
      | exact foreign_create_initialize_accounts builders pool token hPoolNeSys hPoolNeTok hTok inst
          source (fun _ hm => nomatch hm)
      | exact foreign_create_native_initialize_accounts builders pool hPoolNeSys inst
          source (fun _ hm => nomatch hm)
    have hOnly := initializeWrites_only_writes accounts _ _ _ _ _ (by assumption)
    constructor
    · intro c hc
      rcases hOnly (.pool c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [logEq] at hOld
        obtain ⟨call, hcm, heq⟩ := List.mem_map.mp hOld
        injection heq with hEq; subst hEq; exact hCallsF call hcm
      · cases hbad
    · intro c hc
      rcases hOnly (.verifier c) hc with hOld | ⟨_, _, _, _, _, hbad⟩
      · rw [logEq] at hOld
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hOld; cases heq
      · cases hbad


end AspisE2E.ForeignPoolCpis
end
