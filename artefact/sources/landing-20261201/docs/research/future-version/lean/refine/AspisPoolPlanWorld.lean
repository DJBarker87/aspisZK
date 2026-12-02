import AspisPoolFixedIds
import AspisPoolRuntimeWorld
import contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Pre-call source reads supply the parsed accounts and exact bounded balance
arithmetic in a World obtained from the entire pre-call data state. -/
theorem identity_plan_prestate
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrowBytes : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) :
    p.destination = destination ∧
    (∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
      p.amount.val = amount.val * unit.val) ∧ 0 < p.amount.val ∧
    ∃ v d,
      worldOfData preData p.vault = some (tokenView v) ∧
      worldOfData preData p.destination = some (tokenView d) ∧
      v.mint = p.mint ∧ d.mint = p.mint ∧ v.authority = p.authority ∧
      p.amount.val ≤ v.amount.val ∧
      p.vault_after.val = v.amount.val - p.amount.val ∧
      p.destination_after.val = d.amount.val + p.amount.val := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    name_checked_inputs h
    obtain ⟨unit,hunit,hpm,hpv,hpd,hpa,hpamt,hpvb,hpdb,hsub,hadd,hdec⟩ := checked_plan_values mintKey vaultKey destKey authKey amount
      vstate.amount dstate.amount decimals bump p h
    have hdk : destKey = destination := key_eq_of_ne_false eqContract _ _ (by assumption)
    have hvm : vstate.mint = mintKey :=
      (key_eq_of_ne_false eqContract _ _ (by assumption)).trans
        (key_eq_of_ne_false eqContract mintKey expectedMint (by assumption)).symm
    have hdm : dstate.mint = mintKey :=
      (key_eq_of_ne_false eqContract _ _ (by assumption)).trans
        (key_eq_of_ne_false eqContract mintKey expectedMint (by assumption)).symm
    have hAuth : expectedAuthority = authKey := by
      apply_rules [withdrawal_authority_key]
    have hva : vstate.authority = authKey :=
      (key_eq_of_ne_false eqContract _ _ (by assumption)).trans hAuth
    have hvworld : worldOfData preData vaultKey = some (tokenView vstate) := by
      apply worldOfData_parsed
      have hb : ∀ a guard release bytes,
          solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard,release) →
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes → bytes = preData a.key := borrowBytes
      have he : ∃ bytes, vault.parse_legacy_token_account_v1 bytes = .ok (.Ok vstate) ∧
          bytes = preData vaultKey := by
        refine ⟨_,by assumption,?_⟩
        apply_rules [hb]
      obtain ⟨bytes,hparse,hbytes⟩ := he
      exact hbytes ▸ hparse
    have hdworld : worldOfData preData destKey = some (tokenView dstate) := by
      apply worldOfData_parsed
      have hb : ∀ a guard release bytes,
          solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard,release) →
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes → bytes = preData a.key := borrowBytes
      have he : ∃ bytes, vault.parse_legacy_token_account_v1 bytes = .ok (.Ok dstate) ∧
          bytes = preData destKey := by
        refine ⟨_,by assumption,?_⟩
        apply_rules [hb]
      obtain ⟨bytes,hparse,hbytes⟩ := he
      exact hbytes ▸ hparse
    have hn : amount ≠ 0#u32 := by assumption
    have hpos : 0 < amount.val := by
      have hz : amount.val ≠ 0 := fun he => hn (by apply UScalar.val_eq_imp; exact he)
      omega
    have hunit' : vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) := by rw [hdec]; exact hunit
    have hupos := value_unit_pos _ _ hunit'
    refine ⟨hpd.trans hdk,⟨unit,hunit',hpamt⟩,by rw [hpamt]; exact Nat.mul_pos hpos hupos,vstate,dstate,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [hpv] using hvworld
    · simpa only [hpd] using hdworld
    · exact hvm.trans hpm.symm
    · exact hdm.trans hpm.symm
    · exact hva.trans hpa.symm
    · omega
    · omega
    · omega

/-- The model request at the source identity-planner boundary, independent of
the chosen plan. Transport from the terminal wire request is a caller join. -/
noncomputable def identityWithdrawalRequest (program pool destination : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1) (amount : U32) (unit : Nat) :
    AspisPayout.Request solana_pubkey.Pubkey :=
  ⟨pool,(fixedPoolIds program identity hints).deploymentOf pool,destination,amount.val * unit,true⟩

/-- The actual identity planner computes the unchanged model plan on the
parsed physical pre-data interpretation and a directory fixed in advance. -/
theorem identity_plan_model
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrowBytes : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool (identity pool)
      accounts destination amount (some (hints pool)) = .ok (.Ok p)) :
    ∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
    AspisPayout.plan (fixedPoolIds program identity hints)
      (identityWithdrawalRequest program pool destination identity hints amount unit.val)
      (payoutPlan p).keys (worldOfData preData) = some (payoutPlan p) := by
  classical
  obtain ⟨hdest,⟨unit,hunit,hamount⟩,hpos,v,d,hv,hd,hvm,hdm,hva,hbound,hvaft,hdaft⟩ :=
    identity_plan_prestate eqContract preData borrowBytes program pool destination (identity pool)
      accounts amount (some (hints pool)) p h
  obtain ⟨hvk,hak,hmk⟩ :=
    identity_plan_fixed_keys findCreate eqContract okAnd program pool destination identity hints accounts amount p h
  have hn : amount.val * unit.val ≠ 0 := by omega
  refine ⟨unit,hunit,?_⟩
  dsimp only [identityWithdrawalRequest,payoutPlan]
  unfold AspisPayout.plan
  rw [if_neg hn,if_pos ⟨hdest,hvk,hak,hmk⟩,hv,hd]
  dsimp only [tokenView]
  rw [if_pos ⟨hvm,hdm,hva,by omega⟩]
  simp only [← hamount,← hvaft,← hdaft]

#print axioms identity_plan_prestate
#print axioms identity_plan_model
end AspisRefine.Pool
