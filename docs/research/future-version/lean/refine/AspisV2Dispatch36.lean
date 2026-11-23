import AspisV2Accounts36
import AspisV2Master36
import AspisWithdrawDispatch22

/-! Round 36, item 3. V2-typed images and observations, and the dispatch theorem for the V2 branch.

* `FullImagesV2_36`: the account images with the 256-byte registry image at account 7 and the 320-byte entry
  image at account 8.
* `ObsRegistryV2_36`: the observation-class premises of `registry_auth_v2_35` (loader id, the two borrows and
  derefs, `Option.as_ref` at the two decoded values, the four program-derived-address derivations), each at this
  tuple's own arguments. The constructor and `to_bytes` facts come from the adopted key-totality row, as in the V1
  chain.
* `matches_owner_v2_36`: the authenticated V2 selection accepts the verifier account's owner.
* `dispatch_v2_36`: the emitted terminal dispatch planning succeeds on the V2 policy. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix36
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix35
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def FullImagesV2_36 (ri : Array U8 256#usize) (ei : Array U8 320#usize)
    (images : Fin 17 → Slice U8) (i : Fin 17) : Slice U8 :=
  if i = 7 then Array.to_slice ri else if i = 8 then Array.to_slice ei else images i

def ObsRegistryV2_36 (a : Fin 17 → solana_account_info.AccountInfo) (registryKey loaderKey : solana_pubkey.Pubkey)
    (pool binding registryBytes verifier profile release loader pdR pdE hashR hashE : Array U8 32#usize)
    (rb rpb eb epb : U8) (generation delay : U64) (activation : U64)
    (ri : Array U8 256#usize) (ei : Array U8 320#usize) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  solana_sdk_ids.bpf_loader_upgradeable.id = .ok loaderKey ∧
  solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) = .ok (Array.to_slice ri) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice ei) ∧
  core.option.Option.as_ref (some (RegistryV2Value35 pool binding registryBytes loader pdR hashR rb rpb generation delay)) =
    .ok (some (RegistryV2Value35 pool binding registryBytes loader pdR hashR rb rpb generation delay)) ∧
  core.option.Option.as_ref (some (EntryV2Value35 pool verifier profile release loader pdE hashE binding eb epb activation)) =
    .ok (some (EntryV2Value35 pool verifier profile release loader pdE hashE binding eb epb activation)) ∧
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 3#usize [AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_V2_SEED,Array.to_slice pool,
      Array.to_slice (Array.make 1#usize [rb])])) registryKey = .ok (.Ok (a 7).key) ∧
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 5#usize [AspisX2.registry.POOL_V1_VERIFIER_ENTRY_V2_SEED,Array.to_slice pool,
      Array.to_slice profile,Array.to_slice release,Array.to_slice (Array.make 1#usize [eb])])) registryKey =
      .ok (.Ok (a 8).key) ∧
  (∃ k, solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 2#usize [Array.to_slice registryBytes,Array.to_slice (Array.make 1#usize [rpb])])) loaderKey =
      .ok (.Ok k) ∧ solana_pubkey.Pubkey.to_bytes k = .ok pdR) ∧
  (∃ k, solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 2#usize [Array.to_slice verifier,Array.to_slice (Array.make 1#usize [epb])])) loaderKey =
      .ok (.Ok k) ∧ solana_pubkey.Pubkey.to_bytes k = .ok pdE)

/-- The V2 registry observations feed the V2 authentication theorem unchanged. -/
theorem obs_registry_auth_v2_36 (fixed : Fixed10)
    (a : Fin 17 → solana_account_info.AccountInfo) (registryKey loaderKey verifierKey : solana_pubkey.Pubkey)
    (pool registryBytes binding verifier profile release loader pdR pdE hashR hashE : Array U8 32#usize)
    (rb rpb eb epb : U8) (generation delay : U64) (activation slot : U64)
    (hslot : activation ≤ slot) (positive : delay ≠ 0#u64)
    (nonzeroR : ∀ b ∈ [pool,binding,registryBytes,loader,pdR,hashR], NonzeroBytes18 b)
    (nonzeroE : ∀ b ∈ [pool,verifier,profile,release,loader,pdE,hashE,binding], NonzeroBytes18 b)
    (registryBack : solana_pubkey.Pubkey.to_bytes registryKey = .ok registryBytes)
    (verifierBack : solana_pubkey.Pubkey.to_bytes verifierKey = .ok verifier)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧
      (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false)
    (poolBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok pool)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registryBytes = .ok registryKey)
    (verifierCtor : solana_pubkey.Pubkey.new_from_array verifier = .ok verifierKey)
    (loaderBytes : solana_pubkey.Pubkey.to_bytes loaderKey = .ok loader)
    (obs : ObsRegistryV2_36 a registryKey loaderKey pool binding registryBytes verifier profile release loader pdR pdE
      hashR hashE rb rpb eb epb generation delay activation
      (registryV2Image35 pool binding registryBytes loader pdR hashR rb rpb generation delay)
      (entryV2Image35 pool verifier profile release loader pdE hashE binding eb epb activation) g r) :
    AspisX2.registry.authenticate_verifier_selection_v2 (a 0).key (PolicyV2_35 registryBytes binding)
      (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelectionV2_35 (PolicyV2_35 registryBytes binding) pool verifier profile release loader generation slot)) := by
  obtain ⟨loaderId,br,rr,be,re,asRefRegistry,asRefEntry,registryAddress,entryAddress,registryData,verifierData⟩ := obs
  exact registry_auth_v2_35 fixed a registryKey loaderKey verifierKey pool registryBytes binding verifier profile release loader
    pdR pdE hashR hashE rb rpb eb epb generation delay activation slot hslot positive nonzeroR nonzeroE registryBack verifierBack
    _ _ rfl rfl g r readonly poolBytes registryCtor verifierCtor loaderId loaderBytes br rr be re asRefRegistry asRefEntry
    registryAddress entryAddress registryData verifierData

/-- The entry point `authenticate_verifier_selection_v1` takes the deployment branch for the V2 policy. -/
theorem authenticate_v1_v2_36 (pool : solana_pubkey.Pubkey) (registryBytes binding : Array U8 32#usize)
    (hr : NonzeroBytes18 registryBytes) (hb : NonzeroBytes18 binding)
    (accounts : Slice solana_account_info.AccountInfo) (selection : AspisX2.registry.VerifierSelectionV1) (slot : U64) :
    AspisX2.registry.authenticate_verifier_selection_v1 pool (PolicyV2_35 registryBytes binding) accounts selection slot =
      AspisX2.registry.authenticate_verifier_selection_v2 pool (PolicyV2_35 registryBytes binding) accounts selection slot := by
  have valid := policy_v2_valid35 registryBytes binding hr hb
  have flag := policy_v2_flag35 registryBytes binding
  unfold AspisX2.registry.authenticate_verifier_selection_v1
  rw [valid]
  simp [policy_deployment_flag3,lift,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,flag,
    bind_tc_eq,PolicyV2_35]

/-- The authenticated V2 selection accepts an owner whose bytes are the selection's loader. -/
theorem matches_owner_v2_36 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (pool verifier profile release loader : Array U8 32#usize) (generation slot : U64)
    (owner : solana_pubkey.Pubkey) (ownerBytes : solana_pubkey.Pubkey.to_bytes owner = .ok loader) :
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner
      (AuthSelectionV2_35 policy pool verifier profile release loader generation slot) owner = .ok true := by
  unfold AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner AuthSelectionV2_35
  simp [core.option.Option.map,core.option.Option.unwrap_or,
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool,
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool.call_once,
    ownerBytes,core.array.equality.PartialEqArray.eq,byte_array_eq3,byte_zip_self12]

/-- The authenticated V2 selection matches the pool, verifier, profile, release and statement version it holds. -/
theorem matches_v2_36 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (pool verifier profile release loader : Array U8 32#usize) (generation slot : U64) :
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches
      (AuthSelectionV2_35 policy pool verifier profile release loader generation slot) pool verifier profile release 1#u8 =
      .ok true := by
  unfold AspisX2.registry.AuthenticatedVerifierSelectionV1.matches AuthSelectionV2_35
  simp [core.array.equality.PartialEqArray.eq,byte_array_eq3,byte_zip_self12]

/-- Support of the upgradeable loader for the selected verifier account: the emitted
`require_verifier_program` accepts account 9. -/
theorem verifier_program_v2_36 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (legacy upgradeable : solana_pubkey.Pubkey)
    (metadata : (a 9).owner = upgradeable ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (legacyId : solana_sdk_ids.bpf_loader.id = .ok legacy)
    (upgradeableId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok upgradeable) :
    pair_forest_dispatch.require_verifier_program (a 9) (a 9).key = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  obtain ⟨owner,signer,writable,executable⟩ := metadata
  simp [pair_forest_dispatch.require_verifier_program,pair_forest_dispatch.supported_loader,legacyId,upgradeableId,
    owner,signer,writable,executable,eqRow,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    lift,bind_tc_eq]

theorem dispatch_v2_36 (fixed : Fixed10) (pool legacy upgradeable : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (program master verifier registryBytes binding profile release loader : Array U8 32#usize)
    (generation : U64)
    (pub : WithdrawalPublic18) (slot : U64) (image : Array U8 320#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (hr : NonzeroBytes18 registryBytes) (hb : NonzeroBytes18 binding)
    (poolBytes : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (verifierBytes : solana_pubkey.Pubkey.to_bytes (a 9).key = .ok verifier)
    (metadata : (a 9).owner = upgradeable ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false)
    (entry : ∀ i ∈ ([0,1,2] : List (Fin 17)),
      (a i).owner = pool ∧ (a i).executable = false ∧ (a i).is_signer = false)
    (legacyId : solana_sdk_ids.bpf_loader.id = .ok legacy)
    (upgradeableId : solana_sdk_ids.bpf_loader_upgradeable.id = .ok upgradeable)
    (loaderBytes : solana_pubkey.Pubkey.to_bytes upgradeable = .ok loader)
    (encoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      ⟨profile,release,program,.Withdrawal pub⟩ = .ok (.Ok image))
    (authenticated : AspisX2.registry.authenticate_verifier_selection_v2 (a 0).key
      (PolicyV2_35 registryBytes binding) (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelectionV2_35 (PolicyV2_35 registryBytes binding) master verifier profile release loader generation slot))) :
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      (PolicyV2_35 registryBytes binding) (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
      ⟨profile,release,program,.Withdrawal pub⟩ slot = .ok (.Ok (Dispatch22 a image)) := by
  have programOk := verifier_program_v2_36 fixed a legacy upgradeable metadata legacyId upgradeableId
  have transportOk := verifier_transport21 fixed a unique transport
  have distinctOk := checkpoint_distinct21 fixed a unique
  have e0 := entry 0 (by simp)
  have e1 := entry 1 (by simp)
  have e2 := entry 2 (by simp)
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have bytesVec := clone_bytes14 (Array.to_slice image)
  have authenticatedV1 := (authenticate_v1_v2_36 (a 0).key registryBytes binding hr hb (Registry18 a)
    ⟨verifier,profile,release,1#u8⟩ slot).trans authenticated
  have owner := matches_owner_v2_36 (PolicyV2_35 registryBytes binding) master verifier profile release loader generation slot
    upgradeable loaderBytes
  have matched := matches_v2_36 (PolicyV2_35 registryBytes binding) master verifier profile release loader generation slot
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
  simp only [encoded,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok]
  simp only [alloc.slice.Slice.to_vec,Slice.clone,bytesVec,bind_ok]
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
  simp [poolBytes,transportOk,programOk,distinctOk,verifierBytes,authenticatedV1,masterBytes,owner,
    matched,metadata.1,
    core.option.Option.unwrap_or,core.array.equality.PartialEqArray.eq,core.array.equality.PartialEqArray.ne,
    byte_array_eq3,byte_zip_self12,eqRow,unique.eq_iff,e0.1,e0.2.1,e0.2.2,e1.1,e1.2.1,e1.2.2,e2.1,e2.2.1,e2.2.2,
    Dispatch22,Array.to_slice,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms obs_registry_auth_v2_36
#print axioms authenticate_v1_v2_36
#print axioms matches_owner_v2_36
#print axioms matches_v2_36
#print axioms verifier_program_v2_36
#print axioms dispatch_v2_36
end AspisRefine.BorrowFix36
end
