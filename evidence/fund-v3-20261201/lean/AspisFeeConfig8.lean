import AspisVariant8
import AspisFeeFold33

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Prefix8.FeeV3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 Primitive3
open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
open AspisRefine.Pool.VaultConfig.Prefix8
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The withdrawal settlement keeps every Token-owned key in its Variant8 class. -/
theorem settlement_variant8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (plannerMaster settlementMaster : solana_account_info.AccountInfo)
    (start : Usize) (is_native : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (planned : pair_forest.plan_terminal_withdrawal_v1 program accounts plannerMaster inputs.master inputs.request start inputs.hints is_native rent = .ok (.Ok plan))
    (r after : processor.SolanaPoolCpiRuntimeV1) (initial out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : settleTrace solana r accounts settlementMaster start plan initial = .ok ((.Ok (),after),out))
    (key token : solana_pubkey.Pubkey) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (owner : (entry key).copied_owner = token)
    (hv : Variant8 (entry key) (fold u s v w entry initial key)) :
    Variant8 (entry key) (fold u s v w entry out key) := by
  cases plan with
  | none =>
    unfold settleTrace at h
    obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
    rw [settlement_none] at hc
    have he := Result.ok_injective hc
    cases he
    rw [hl]
    simpa only [List.map_nil,List.append_nil] using hv
  | some tp =>
    cases tp with
    | Native np =>
      unfold settleTrace at h
      obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
      have he := settlement_native_log solana r after [] calls accounts settlementMaster start np hc
      have hcalls : calls = [] := congrArg Prod.snd he
      rw [hl, hcalls]
      simpa only [List.map_nil, List.append_nil] using hv
    | Spl p =>
      have hnf := terminal_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ planned
      subst hnf
      obtain ⟨source,dest,rs,rd,ne,built,writable⟩ := terminal_domain8 eqRow metas program accounts plannerMaster
        inputs.master inputs.request start inputs.hints rent p planned
      unfold settleTrace at h
      obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.pool initial out _ after h
      rw [hl]
      exact variant_stage8 u s v w tokenRow copySuccess execute boundary frame entry borrow accounts settlementMaster
        start p source dest rs rd ne built writable r after initial calls hc key token tokenId owner hv

/-- The optional fee settlement likewise: one TransferChecked from the vault to the payout, on the
cloned accounts. -/
theorem fee_settlement_variant8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (plannerMaster settlementMaster : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool) (rent : solana_rent.Rent)
    (p raw : vault.LegacyWithdrawalTransferPlanV1)
    (planned : pair_forest.plan_terminal_fee_v1 program accounts plannerMaster inputs.master inputs.request
      start inputs.hints withdrawal false rent = .ok (.Ok (.Spl raw)))
    (hins : p.instruction = raw.instruction)
    (r after : processor.SolanaPoolCpiRuntimeV1) (initial out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : feeTrace solana r accounts settlementMaster start withdrawal (.Spl p) initial = .ok ((.Ok (),after),out))
    (key token : solana_pubkey.Pubkey) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (owner : (entry key).copied_owner = token)
    (hv : Variant8 (entry key) (fold u s v w entry initial key)) :
    Variant8 (entry key) (fold u s v w entry out key) := by
  obtain ⟨s',a1,a2,payout,fee,vh,hi1,hi2,hs1,hs2,hid⟩ :=
    AspisRefine.State.MarkerFold33.FeeV3.fee_plan_shape clone program accounts
    plannerMaster inputs.master inputs.request start inputs.hints withdrawal rent raw planned
  obtain ⟨v1,d1,hv1,hd1,ne,rv,rd,built0⟩ := identity_domain8 eqRow metas _ _ _ _ _ _ _ _ hid
  obtain ⟨v2,d2,hv2,hd2,_,_,writable0⟩ := withdrawal_plan_tokens9 eqRow metas _ _ _ _ _ _ _ _ hid
  have sv := Result.ok_injective (hv1.symm.trans hv2)
  have sd := Result.ok_injective (hd1.symm.trans hd2)
  subst v2 d2
  have built : transferChecked4 p.instruction v1.key d1.key := by rw [hins]; exact built0
  have writable : ∀ key, instructionWritable p.instruction key ↔ key = v1.key ∨ key = d1.key := by
    rw [hins]; exact writable0
  unfold feeTrace at h
  obtain ⟨calls,hc0,hl⟩ := collect_inv _ Entry.pool initial out _ after h
  obtain ⟨tk,b1,b2,hb1,hb2,ht1,ht2,hc⟩ := AspisRefine.State.MarkerFold33.FeeV3.fee_helper_shape clone _ _ _
    accounts settlementMaster start withdrawal p hc0
  rw [hl]
  exact variant_stage8 u s v w tokenRow copySuccess execute boundary frame entry borrow tk settlementMaster
    0#usize p v1 d1 rv rd ne built writable r after initial calls hc key token tokenId owner hv

#print axioms settlement_variant8
#print axioms fee_settlement_variant8
end AspisRefine.Pool.VaultConfig.Prefix8.FeeV3
end
