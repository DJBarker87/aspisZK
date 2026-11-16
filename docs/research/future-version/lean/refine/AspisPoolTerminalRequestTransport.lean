import AspisPoolLoadedDirectory
import AspisPoolTerminalPlan
import contracts.SdkTypeModels_poolPubkeyBytes

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- This comparison is implemented in the Aeneas library, not a new row. -/
theorem pool_byte_array_eq_of_ne_false {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) : a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq,he,h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
      (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    (Array.to_slice a) (Array.to_slice b) (by intro x y; simp)
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice] using congrArg Slice.val hab

/-- Successful Pool validation binds withdrawal pool and deployment to the
loaded master. No downstream lane/root arithmetic is unfolded here. -/
theorem withdrawal_request_master
    (program : solana_pubkey.Pubkey) (ma ca la : solana_account_info.AccountInfo)
    (master : PoolV1PairForestMasterV1) (checkpoint : PoolV1PairForestCheckpointV1)
    (lane : PoolV1PairForestLaneStateV1) (request : PoolV1PairForestTerminalRequestV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (ht : request.public = .Withdrawal pub)
    (h : pair_forest.validate_pair_forest_request_accounts_v1 program ma ca la master checkpoint
      lane request = .ok (.Ok ())) :
    solana_pubkey.Pubkey.to_bytes ma.key = .ok pub.pool ∧
    master.identity.pool = pub.pool ∧ pub.deployment_domain = master.identity.deployment_domain := by
  unfold pair_forest.validate_pair_forest_request_accounts_v1 at h
  pool_take
  pool_reject_true
  simp only [ht] at h
  pool_take
  pool_take
  obtain ⟨res,hres,h⟩ := bind_ok_inv _ _ _ h
  cases res
  case Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_ok] at h
    pool_take
    simp at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
  pool_take
  pool_reject_true
  pool_reject_true
  pool_reject_true
  have hp : ∃ bytes, solana_pubkey.Pubkey.to_bytes ma.key = .ok bytes ∧
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 pub.pool bytes = .ok false :=
    ⟨_,by assumption,by assumption⟩
  obtain ⟨bytes,hbytes,hpool⟩ := hp
  have he := pool_byte_array_eq_of_ne_false _ _ hpool
  exact ⟨he ▸ hbytes,pool_byte_array_eq_of_ne_false _ _ (by assumption),
    pool_byte_array_eq_of_ne_false _ _ (by assumption)⟩

/-- Address interpretation of the actual terminal request, independent of a
selected plan. The fallback is used only by opaque conversions without an Ok. -/
noncomputable def terminalWithdrawalRequest (fallback : solana_pubkey.Pubkey)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) :
    AspisPayout.Request solana_pubkey.Pubkey :=
  ⟨resultKey fallback (solana_pubkey.Pubkey.new_from_array pub.pool),
   resultKey fallback (solana_pubkey.Pubkey.new_from_array pub.deployment_domain),
   resultKey fallback (solana_pubkey.Pubkey.new_from_array pub.destination_token_account),
   pub.amount.val,true⟩

/-- Interpret the same wire request over SDK Pubkeys, using the master parsed
from entry data. Both sides' directory is fixed before token planning. -/
theorem loaded_request_transport
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (fallback : PoolV1PairForestMasterV1)
    (program destination : solana_pubkey.Pubkey) (ma ca la : solana_account_info.AccountInfo)
    (master : PoolV1PairForestMasterV1) (checkpoint : PoolV1PairForestCheckpointV1)
    (lane : PoolV1PairForestLaneStateV1) (request : PoolV1PairForestTerminalRequestV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (ht : request.public = .Withdrawal pub)
    (hm : pair_forest.decode_terminal_master_box_v1 program ma = .ok (.Ok master))
    (hv : pair_forest.validate_pair_forest_request_accounts_v1 program ma ca la master checkpoint
      lane request = .ok (.Ok ()))
    (hd : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination) :
    terminalWithdrawalRequest ma.key pub = identityWithdrawalRequest program ma.key destination
      (fun key => (masterDirectory preData fallback key).identity) hints pub.amount := by
  obtain ⟨hp,_,hdep⟩ := withdrawal_request_master program ma ca la master checkpoint lane request pub ht hv
  obtain ⟨hparse,_,_⟩ := terminal_master_data eqContract preData borrow program ma master hm
  have hdir := masterDirectory_parsed preData fallback master ma.key hparse
  have hpool := keyBytes.1 _ _ hp
  obtain ⟨deployment,hdp,_⟩ := keyBytes.2 pub.deployment_domain
  simp only [terminalWithdrawalRequest,identityWithdrawalRequest,fixedPoolIds,
    hdir,← hdep,hpool,hd,hdp,resultKey_ok]

#print axioms loaded_request_transport

#print axioms pool_byte_array_eq_of_ne_false
#print axioms withdrawal_request_master
end AspisRefine.Pool
