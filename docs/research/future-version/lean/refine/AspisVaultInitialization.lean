import AspisVaultConfiguration
import AspisPoolHandlerExactCalls

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2

theorem plan_checks_vault (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∃ mint account,
      Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok mint ∧
      Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok account ∧
      processor.plan_vault_initialization program plan.expected_master mint.key account =
        .ok (.Ok plan.vault_preparation) := by
  unfold pair_forest.plan_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact ⟨_,_,by assumption,by assumption,by assumption⟩

theorem creation_initializes_vault {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (r out : R) (created : pair_forest.InitializeCreatedV1)
    (h : pair_forest.create_initialize_accounts_v1 inst program accounts plan r = .ok (.Ok created,out)) :
    ∃ mint account token payer system payerOwner before,
      Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok mint ∧
      Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok account ∧
      processor.initialize_vault_account inst before program plan.expected_master mint account token payer payerOwner
        system plan.vault_preparation = .ok (.Ok (),out) := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    first
    | exact ⟨_,_,_,_,_,_,_,by assumption,by assumption,by assumption⟩
    | (simp only [bind_tc_eq,bind_ok] at *
       have bad : ∃ e, (core.result.Result.Err e : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError) = .Ok created :=
         ⟨_,Result.ok_injective (by assumption)⟩
       obtain ⟨e,bad⟩ := bad
       cases bad)

theorem as8i_stages {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r out : R)
    (h : pair_forest.process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent r =
      .ok (.Ok (),out)) :
    ∃ plan created,
      pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan) ∧
      pair_forest.create_initialize_accounts_v1 inst program accounts plan r = .ok (.Ok created,out) := by
  unfold pair_forest.process_pair_forest_initialize_with_runtime_v1 at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    first
    | exact ⟨_,_,by assumption,by assumption⟩
    | (simp only [bind_tc_eq,bind_ok] at *
       have bad : ∃ e, (core.result.Result.Err e : core.result.Result Unit solana_program_error.ProgramError) = .Ok () :=
         ⟨_,Result.ok_injective (by assumption)⟩
       obtain ⟨e,bad⟩ := bad
       cases bad)

/-- Both AS8I routes reach the actual source configuration validator. This is
validation of an existing image OR validation of the InitializeAccount3 copy;
it does not assert that every successful AS8I creates a fresh vault. -/
theorem as8i_configuration_checked {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r out : R)
    (h : pair_forest.process_pair_forest_initialize_with_runtime_v1 inst program accounts data rent r =
      .ok (.Ok (),out)) :
    ∃ pool mint account,
      Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok mint ∧
      Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok account ∧
      (processor.require_initialized_empty_vault program pool mint.key account = .ok (.Ok ()) ∨
        ∃ copy, processor.require_initialized_empty_vault_copy_v1 program pool mint.key account copy = .ok (.Ok ())) := by
  obtain ⟨plan,created,hplan,hcreate⟩ := as8i_stages inst program accounts data rent r out h
  obtain ⟨mint,account,hm,ha,hprep⟩ := plan_checks_vault program accounts plan hplan
  obtain ⟨mint',account',token,payer,system,payerOwner,before,hm',ha',hi⟩ :=
    creation_initializes_vault inst program accounts plan r out created hcreate
  have em := Result.ok_injective (hm.symm.trans hm')
  have ea := Result.ok_injective (ha.symm.trans ha')
  subst mint'; subst account'
  refine ⟨plan.expected_master,mint,account,hm,ha,?_⟩
  cases hp : plan.vault_preparation with
  | InitializedEmpty =>
    rw [hp] at hprep
    exact .inl (existing_plan_checked _ _ _ _ hprep)
  | CreateAndInitialize =>
    rw [hp] at hi
    exact .inr (new_initialization_checked inst before out program plan.expected_master mint account token payer system payerOwner hi)

#check @plan_checks_vault
#print axioms plan_checks_vault
#check @creation_initializes_vault
#print axioms creation_initializes_vault
#check @as8i_stages
#print axioms as8i_stages
#check @as8i_configuration_checked
#print axioms as8i_configuration_checked
end AspisRefine.Pool.VaultConfig
