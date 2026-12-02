import AspisPoolWithdrawalAuthority
import AspisPoolWithdrawalIdentity
import AspisPayoutModel
import contracts.CoreOptionResultCombinators_poolIsOkAnd
import contracts.SdkAddressDerivation_poolFindCreate

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Stored-bump address derivation without a selected plan or account key. -/
noncomputable def storedAddress (program pool : solana_pubkey.Pubkey) (seed : Slice U8) (bump : U8) :
    Result (core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError) := do
  let poolBytes ← solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref pool
  solana_pubkey.Pubkey.create_program_address
    (Array.to_slice (Array.make 3#usize
      [seed,poolBytes,Array.to_slice (Array.make 1#usize [bump])])) program

/-- Total interpretation of a successful opaque computation; failed/nonreturning
computations use the supplied default. Successful planning will rule that branch
out at each address it uses. -/
noncomputable def resultKey (fallback : solana_pubkey.Pubkey)
    (r : Result solana_pubkey.Pubkey) : solana_pubkey.Pubkey := by
  classical
  exact if h : ∃ key, r = .ok key then h.choose else fallback

theorem resultKey_ok (fallback key : solana_pubkey.Pubkey) :
    resultKey fallback (.ok key) = key := by
  classical
  have h : ∃ k, Result.ok key = .ok k := ⟨key,rfl⟩
  have he : h.choose = key := (Result.ok_injective h.choose_spec).symm
  simp only [resultKey,dite_eq_left h,he]

/-- Independent fixed directory: the identity and stored bumps for each pool
are supplied before planning. No field is a selected plan or a proposition.
Authenticating the directory against loaded master data remains a caller task. -/
noncomputable def fixedPoolIds (program : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1) :
    AspisPayout.PoolIds solana_pubkey.Pubkey where
  vaultOf pool := resultKey pool (do
    let r ← storedAddress program pool vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED
      (hints pool).vault_token_account
    match r with
    | .Ok key => .ok key
    | .Err _ => Result.fail .panic)
  authorityOf pool := resultKey pool (do
    let r ← storedAddress program pool vault.POOL_V1_VAULT_AUTHORITY_SEED
      (hints pool).vault_authority
    match r with
    | .Ok key => .ok key
    | .Err _ => Result.fail .panic)
  mintOf pool := resultKey pool (solana_pubkey.Pubkey.new_from_array (identity pool).asset_mint)
  deploymentOf pool := resultKey pool
    (solana_pubkey.Pubkey.new_from_array (identity pool).deployment_domain)

/-- The stored-bump matcher really computed this address; no address equality
is smuggled into the fixed directory or assumed about a selected plan. -/
theorem stored_match_address
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (seeds : Slice (Slice U8)) (program key : solana_pubkey.Pubkey)
    (h : registry.stored_bump_address_matches seeds program key = .ok true) :
    solana_pubkey.Pubkey.create_program_address seeds program = .ok (.Ok key) := by
  unfold registry.stored_bump_address_matches at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  rw [okAnd] at h
  cases r with
  | Err e => simp at h
  | Ok actual =>
    change solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq actual key = .ok true at h
    rw [eqContract] at h
    have he : actual = key := by simpa using h
    simpa only [he] using hr

/-- The source's successful hinted vault check identifies the precomputed
stored-bump address. -/
theorem vault_check_stored_address
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (program pool key : solana_pubkey.Pubkey) (hints : vault.VaultBumpHintsV1)
    (h : vault.withdrawal_vault_address_ok_v1 program pool key (some hints) = .ok true) :
    storedAddress program pool vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED hints.vault_token_account =
      .ok (.Ok key) := by
  unfold vault.withdrawal_vault_address_ok_v1 at h
  obtain ⟨s,hs,h⟩ := bind_ok_inv _ _ _ h
  simp only [Aeneas.Std.lift,bind_ok] at h
  have hc := stored_match_address eqContract okAnd _ program key h
  simp only [storedAddress,hs,bind_ok]
  exact hc

/-- The hinted authority check computes the same stored-bump address as the
fixed directory; it does not merely accept an arbitrary authority key. -/
theorem authority_check_stored_address
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (program pool key owner authority : solana_pubkey.Pubkey)
    (executable signer writable empty : Bool) (hints : vault.VaultBumpHintsV1) (bump : U8)
    (h : vault.withdrawal_vault_authority_v1 program pool key owner executable signer writable empty
      (some hints) = .ok (.Ok (authority,bump))) :
    storedAddress program pool vault.POOL_V1_VAULT_AUTHORITY_SEED hints.vault_authority =
      .ok (.Ok key) := by
  unfold vault.withdrawal_vault_authority_v1 at h
  obtain ⟨pair,hfind,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨expected, canonicalBump⟩ := pair
  unfold vault.pool_v1_vault_authority_address at hfind
  obtain ⟨s,hs,hfind⟩ := bind_ok_inv _ _ _ hfind
  simp only [Aeneas.Std.lift,bind_ok] at hfind
  have hc := findCreate.1 ((vault.POOL_V1_VAULT_AUTHORITY_SEED,s),program)
    expected canonicalBump hfind
  accepted_steps h
  all_goals
    simp only [storedAddress,hs,bind_ok]
    have he : key = expected := key_eq_of_ne_false eqContract _ _ (by assumption)
    have hb : hints.vault_authority = canonicalBump := by
      apply UScalar.val_eq_imp
      simpa using (show ¬ (hints.vault_authority != canonicalBump) = true by assumption)
    simpa only [he,hb] using hc

/-- Source planning authenticates its keys against a directory fixed before
this call. The directory is explicit data, not a selected-plan-dependent map.
This theorem does not authenticate the directory against a loaded master. -/
theorem identity_plan_fixed_keys
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool (identity pool)
      accounts destination amount (some (hints pool)) = .ok (.Ok p)) :
    p.vault = (fixedPoolIds program identity hints).vaultOf pool ∧
    p.authority = (fixedPoolIds program identity hints).authorityOf pool ∧
    p.mint = (fixedPoolIds program identity hints).mintOf pool := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    name_checked_inputs h
    obtain ⟨unit,hunit,hpm,hpv,hpd,hpa,hpamt,_⟩ := checked_plan_values mintKey vaultKey destKey authKey amount
      vstate.amount dstate.amount decimals bump p h
    have hv : storedAddress program pool vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED
        (hints pool).vault_token_account = .ok (.Ok vaultKey) :=
      vault_check_stored_address eqContract okAnd _ _ _ _ (by assumption)
    have ha : storedAddress program pool vault.POOL_V1_VAULT_AUTHORITY_SEED
        (hints pool).vault_authority = .ok (.Ok authKey) := by
      apply_rules [authority_check_stored_address]
    have hm : solana_pubkey.Pubkey.new_from_array (identity pool).asset_mint = .ok expectedMint := by
      assumption
    have hmk : mintKey = expectedMint := key_eq_of_ne_false eqContract _ _ (by assumption)
    refine ⟨?_,?_,?_⟩
    · simpa only [fixedPoolIds,hv,bind_ok,resultKey_ok] using hpv
    · simpa only [fixedPoolIds,ha,bind_ok,resultKey_ok] using hpa
    · simpa only [fixedPoolIds,hm,resultKey_ok] using hpm.trans hmk

#print axioms resultKey_ok
#print axioms stored_match_address
#print axioms vault_check_stored_address
#print axioms authority_check_stored_address
#print axioms identity_plan_fixed_keys
end AspisRefine.Pool
