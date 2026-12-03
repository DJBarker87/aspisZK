import AspisFeeL1Values30
import AspisWithdrawAddresses24
import AspisWithdrawValues24


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def FeeInj19 : Function.Injective (fun i : Fin 18 => i) := fun _ _ h => h

theorem v19_inj (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) :
    Function.Injective (fun i : Fin 18 => (V19 a i).key) := by
  intro i j h
  have h' : (if i.val < 16 then i.castSucc else i.succ) = (if j.val < 16 then j.castSucc else j.succ) := unique h
  apply Fin.ext
  by_cases hi : i.val < 16 <;> by_cases hj : j.val < 16 <;> simp [hi,hj,Fin.ext_iff] at h' <;> omega

theorem hints_vault19 (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) :
    pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault hints =
      .ok ⟨hints.vault_authority,hints.vault_token_account⟩ := by
  simp [pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault]

/-- The fee plan's values on the 19 accounts: transfer fields, positive amount, authority and
vault addresses re-derived from the master key bytes. -/
theorem fee_values19 (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (raw : vault.LegacyWithdrawalTransferPlanV1)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (masterBytes : Array U8 32#usize) (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize
      inputs.hints true false rent = .ok (.Ok (.Spl raw))) :
    ∃ (fee : U32) (payoutBytes : Array U8 32#usize),
      pair_forest.terminal_fee_v1 inputs.request = .ok (fee,payoutBytes) ∧ 0 < fee.val ∧
      raw.instruction.program_id = token ∧ raw.vault = (a 12).key ∧ raw.mint = (a 11).key ∧
      raw.destination = (a 16).key ∧ raw.authority = (a 14).key ∧
      (∃ unit : U64, vault.value_unit_from_decimals raw.decimals = .ok (.Ok unit) ∧
        raw.amount.val = fee.val * unit.val) ∧ 0 < raw.amount.val ∧
      TransferChecked10 token (a 12).key (a 11).key (a 16).key (a 14).key raw.amount raw.decimals =
        .ok raw.instruction ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes raw.authority_bump) pool =
        .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address
        (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  obtain ⟨fee,payoutBytes,payout,vh,hfee,_,hvh,planned⟩ := fee_plan27 clone pool a inputs.master inputs.request
    inputs.hints rent raw h
  rw [hints_vault19] at hvh
  have vhEq := Result.ok_injective hvh
  subst vhEq
  obtain ⟨va,pa,dec,bump,checked,positive,empty,expected,authOk,vaultOk⟩ :=
    identity_checked_fee27 pool a inputs.master.identity payout fee _ raw fixed unique planned
  obtain ⟨program,vaultEq,mint,dest,auth,amount,bumpEq,built⟩ :=
    checked_fields24 token _ _ _ _ fee va pa dec bump raw fixed tokenId checked
  have authorityCreate := authority_source24 pool (V19 a) _ empty expected bump fixed masterBytes keyBytes authOk
  rw [←bumpEq] at authorityCreate
  have vaultCreate := vault_source24 pool (V19 a) _ fixed masterBytes keyBytes vaultOk
  refine ⟨fee,payoutBytes,hfee,positive,program,vaultEq,mint,dest,auth,amount,?_,built,authorityCreate,vaultCreate⟩
  obtain ⟨unit,hunit,hval⟩ := amount
  rw [hval]; exact Nat.mul_pos positive (value_unit_pos _ _ hunit)


def FeeValues19 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (fee : U32) (plan : vault.LegacyWithdrawalTransferPlanV1) : Prop :=
  0 < fee.val ∧ plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
  plan.destination = (a 16).key ∧ plan.authority = (a 14).key ∧
  (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = fee.val * unit.val) ∧
  0 < plan.amount.val ∧
  TransferChecked10 token (a 12).key (a 11).key (a 16).key (a 14).key plan.amount plan.decimals = .ok plan.instruction ∧
  instructionOp3 (plan.instruction,[]) = some (.transfer (a 12).key (a 16).key plan.amount.val)

variable {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem source_values19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan fplan verified dispatch append pub masterBytes raw,
    ∃ (fee : U32) (payoutBytes : Array U8 32#usize),
      SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧ TokenValues24 token (V19 a) pub plan ∧
      pair_forest.terminal_fee_v1 inputs.request = .ok (fee,payoutBytes) ∧ FeeValues19 token a fee fplan ∧
      pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize
        inputs.hints true false rent = .ok (.Ok (.Spl raw)) ∧ FeeAdjusted27 (some plan) raw (some fplan) ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes fplan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,destination,raw,
    source,publicEq,keyBytes,identityPlan,plannedF,adj,_,_⟩ := source19 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨vaultAmount,destinationAmount,decimals,bump,checked,positive,empty,expected,authOk,vaultOk⟩ :=
    identity_checked24 pool (V19 a) inputs.master.identity destination pub.amount
      ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩ plan fixed (v19_inj a unique) identityPlan
  obtain ⟨program,vaultEq,mint,dest,auth,amount,bumpEq,built⟩ :=
    checked_fields24 token _ _ _ _ pub.amount vaultAmount destinationAmount decimals bump plan fixed tokenId checked
  have authorityCreate := authority_source24 pool (V19 a) _ empty expected bump fixed masterBytes keyBytes authOk
  rw [←bumpEq] at authorityCreate
  have vaultCreate := vault_source24 pool (V19 a) _ fixed masterBytes keyBytes vaultOk
  obtain ⟨fee,payoutBytes,hfee,feePositive,fprogram,fvault,fmint,fdest,fauth,famount,fpositive,fbuilt,fauthCreate,_⟩ :=
    fee_values19 clones pool token a inputs raw fixed unique tokenId masterBytes keyBytes rent plannedF
  obtain ⟨v,v1,hv,hv1,hf⟩ := adj
  have hfp := Option.some.inj hf
  subst hfp
  refine ⟨inputs,header,marker,plan,_,verified,dispatch,append,pub,masterBytes,raw,fee,payoutBytes,source,publicEq,
    ⟨program,vaultEq,mint,dest,auth,amount,?_,built,transfer_operation24 _ _ _ _ _ _ _ _ [] built⟩,hfee,
    ⟨feePositive,fprogram,fvault,fmint,fdest,fauth,famount,fpositive,fbuilt,
      transfer_operation24 _ _ _ _ _ _ _ _ [] fbuilt⟩,plannedF,⟨v,v1,hv,hv1,rfl⟩,keyBytes,authorityCreate,fauthCreate,vaultCreate⟩
  obtain ⟨unit,hunit,hval⟩ := amount
  rw [hval]; exact Nat.mul_pos positive (value_unit_pos _ _ hunit)

#print axioms source_values19

#print axioms v19_inj
#print axioms fee_values19

end AspisRefine.FeeL1
end
