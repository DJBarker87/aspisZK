import AspisAdapterAuthenticationSource
import AspisAdapterDeploymentEntry

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.verifier_registry
open aspis_statement.pool_v1.pair_forest_terminal

theorem bool_call_true (p : Result Bool) (b : Bool)
    (hp : p = .ok b) (hb : b = true) : p = .ok true := hb ▸ hp

theorem bool_call_false (p : Result Bool) (b : Bool)
    (hp : p = .ok b) (hb : ¬ b = true) : p = .ok false := by
  have he : b = false := by cases b <;> simp_all
  exact he ▸ hp

theorem u8_eq_of_not_ne (a b : U8) (h : ¬ (a != b) = true) : a = b := by
  apply UScalar.val_eq_imp
  simpa using h

theorem key_bytes_checked (a : r1_pool_adapter.owned.OwnedAccount)
    (p : solana_pubkey.Pubkey) (bytes b : Array U8 32#usize) (x : Bool)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 b bytes = .ok x)
    (hx : ¬ x = true)
    (hk : r1_pool_adapter.owned.OwnedAccount.impl.key a = .ok p)
    (hb : solana_pubkey.Pubkey.to_bytes p = .ok bytes) : solana_pubkey.Pubkey.to_bytes a.key = .ok b := by
  rw [array_eq_of_ne_not_true b bytes x hne hx]
  exact key_bytes a p bytes hk hb

theorem pubkey_bytes_field_checked (program : solana_pubkey.Pubkey)
    (bytes field : Array U8 32#usize) (x : Bool)
    (hb : solana_pubkey.Pubkey.to_bytes program = .ok bytes)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 field bytes = .ok x)
    (hx : ¬ x = true) : solana_pubkey.Pubkey.to_bytes program = .ok field := by
  rw [array_eq_of_ne_not_true field bytes x hne hx]
  exact hb

/-- Successful registry-v1 authentication reads the exact registry and entry
and checks the registered pool, policy, verifier, profile, release and activity. -/
theorem registry_v1_success (program registryProgram : solana_pubkey.Pubkey)
    (ma ra ea : r1_pool_adapter.owned.OwnedAccount) (master : PoolV1PairForestMasterV1)
    (slot : U64)
    (h : r1_pool_adapter.owned.authenticate_release_registry_v1
      program ma master ra ea slot registryProgram = .ok (.Ok ())) :
    ∃ (rb eb : Slice U8) (registry : VerifierRegistryV1) (entry : VerifierRegistryEntryV1),
      r1_pool_adapter.owned.OwnedAccount.data ra = .ok (.Ok rb) ∧
      decode_verifier_registry_v1 rb = .ok (.Ok registry) ∧
      r1_pool_adapter.owned.OwnedAccount.data ea = .ok (.Ok eb) ∧
      decode_verifier_registry_entry_v1 eb = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok registry.pool ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok entry.pool ∧
      registry.authority = master.verifier_policy.registry_authority ∧
      registry.policy_binding = master.verifier_policy.policy_binding ∧
      VerifierRegistryV1.is_immutable registry = .ok true ∧
      VerifierRegistryV1.is_paused registry = .ok false ∧
      entry.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING ∧
      solana_pubkey.Pubkey.to_bytes program = .ok entry.verifier_program ∧
      entry.profile_binding = r1_pool_adapter.PROFILE_BINDING ∧
      entry.release_binding = r1_pool_adapter.RELEASE_BINDING ∧
      entry.statement_version = POOL_V1_PAIR_FOREST_TERMINAL_VERSION ∧
      VerifierRegistryEntryV1.is_active_at entry slot = .ok true := by
  unfold r1_pool_adapter.owned.authenticate_release_registry_v1 at h
  accepted_steps h
  all_goals
    exact ⟨_,_,_,_,
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_map_err_try_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_map_err_try_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption),
      key_bytes_checked _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption),
      key_bytes_checked _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      bool_call_true _ _ (by assumption) (by assumption),
      bool_call_false _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      pubkey_bytes_field_checked _ _ _ _ (by assumption) (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      u8_eq_of_not_ne _ _ (by assumption),
      bool_call_true _ _ (by assumption) (by assumption)⟩

#print axioms registry_v1_success

/-- Successful registry-v2 authentication reads the exact registry and entry
and checks the registered pool, policy, verifier, profile, release and activity. -/
theorem registry_v2_success (program registryProgram : solana_pubkey.Pubkey)
    (ma ra ea : r1_pool_adapter.owned.OwnedAccount) (master : PoolV1PairForestMasterV1)
    (slot : U64)
    (h : r1_pool_adapter.owned.authenticate_release_registry_v2
      program ma master ra ea slot registryProgram = .ok (.Ok ())) :
    ∃ (rb eb : Slice U8) (registry : VerifierRegistryV2) (entry : VerifierRegistryEntryV2),
      r1_pool_adapter.owned.OwnedAccount.data ra = .ok (.Ok rb) ∧
      decode_verifier_registry_v2 rb = .ok (.Ok registry) ∧
      r1_pool_adapter.owned.OwnedAccount.data ea = .ok (.Ok eb) ∧
      decode_verifier_registry_entry_v2 eb = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok registry.pool ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok entry.pool ∧
      registry.authority = master.verifier_policy.registry_authority ∧
      registry.policy_binding = master.verifier_policy.policy_binding ∧
      VerifierRegistryV2.is_immutable registry = .ok true ∧
      VerifierRegistryV2.is_paused registry = .ok false ∧
      entry.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING ∧
      solana_pubkey.Pubkey.to_bytes program = .ok entry.verifier_program ∧
      entry.profile_binding = r1_pool_adapter.PROFILE_BINDING ∧
      entry.release_binding = r1_pool_adapter.RELEASE_BINDING ∧
      entry.statement_version = POOL_V1_PAIR_FOREST_TERMINAL_VERSION ∧
      VerifierRegistryEntryV2.is_active_at entry slot = .ok true := by
  unfold r1_pool_adapter.owned.authenticate_release_registry_v2 at h
  accepted_steps h
  all_goals
    exact ⟨_,_,_,_,
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_map_err_try_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_map_err_try_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption),
      key_bytes_checked _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption),
      key_bytes_checked _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      bool_call_true _ _ (by assumption) (by assumption),
      bool_call_false _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      pubkey_bytes_field_checked _ _ _ _ (by assumption) (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      u8_eq_of_not_ne _ _ (by assumption),
      bool_call_true _ _ (by assumption) (by assumption)⟩

#print axioms registry_v2_success

theorem pubkey_bytes_checked (program : solana_pubkey.Pubkey)
    (bytes expected : Array U8 32#usize) (x : Bool)
    (hb : solana_pubkey.Pubkey.to_bytes program = .ok bytes)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 bytes expected = .ok x)
    (hx : ¬ x = true) : solana_pubkey.Pubkey.to_bytes program = .ok expected := by
  exact array_eq_of_ne_not_true bytes expected x hne hx ▸ hb

/-- The invariant registry gate chooses an actual successful v1/v2 branch,
with the pinned Pool id, configured registry id and checked master policy. -/
theorem invariant_registry_success (program pool : solana_pubkey.Pubkey)
    (ma ra ea : r1_pool_adapter.owned.OwnedAccount) (master : PoolV1PairForestMasterV1)
    (slot : U64)
    (h : r1_pool_adapter.owned.authenticate_invariant_release_registry
      program pool ma master ra ea slot = .ok (.Ok ())) :
    ∃ poolId registryId registryProgram,
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes pool = .ok poolId ∧
      r1_pool_adapter.registry_program_id = .ok registryId ∧
      solana_pubkey.Pubkey.new_from_array registryId = .ok registryProgram ∧
      master.verifier_policy.registry_program = registryId ∧
      master.verifier_policy.registry_authority = Array.repeat 32#usize 0#u8 ∧
      master.verifier_policy.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING ∧
      aspis_statement.pool_v1.format.validate_verifier_policy_v1 master.verifier_policy = .ok (.Ok ()) ∧
      r1_pool_adapter.owned.require_readonly_account ra registryProgram = .ok (.Ok ()) ∧
      (r1_pool_adapter.owned.authenticate_release_registry_v1 program ma master ra ea slot registryProgram = .ok (.Ok ()) ∨
       r1_pool_adapter.owned.authenticate_release_registry_v2 program ma master ra ea slot registryProgram = .ok (.Ok ())) := by
  unfold r1_pool_adapter.owned.authenticate_invariant_release_registry at h
  accepted_steps h
  all_goals
    exact ⟨_,_,_,(by assumption),
      pubkey_bytes_checked _ _ _ _ (by assumption) (by assumption) (by assumption),
      (by assumption),(by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      source_map_err_try_unit_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption),
      source_try_unit_ok _ _ _ (by assumption) (by assumption),
      (by first | exact Or.inl h | exact Or.inr h)⟩

#print axioms invariant_registry_success
end AspisRefine.Adapter
