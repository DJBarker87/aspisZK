import AspisDeliveryCarrierImage31
import AspisWithdrawCarrierObs26

/-! `require_carrier31` and `ObsCarrier31` for the 19-meta v2 fee withdrawal (344-byte carrier,
136-byte change ciphertext), with `stage2_withdrawal37_accepts31` on the real exported
`relayer_stage2` `withdrawal-37` transaction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace AspisRefine.Carrier31
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest AspisRefine.Carrier26
open AspisRefine.Pool AspisRefine.BorrowFix14

theorem carrier_accepts31 (row : OptionTry26) (s : Slice U8)
    (authority pool proof requestHash change program : Array U8 32#usize) (f0 : U8) (cipher metas wire : List U8)
    (hc : cipher.length = 136) (hm : metas.length = 627) (hw : wire.length = 392)
    (hs : s.val = image31 authority f0 pool proof requestHash change program cipher metas wire)
    (H : solana_hash.Hash) (digest : Array U8 32#usize)
    (hh : solana_sha256_hasher.hashv (hashInput26 cipher (by rw [hc]; scalar_tac)) = .ok H)
    (ht : solana_hash.Hash.to_bytes H = .ok digest) :
    pair_forest.check_delivery_carrier_bytes_v1 s program true digest = .ok (.Ok ()) := by
  rw [check_model26 row, hs, image_model31 authority f0 pool proof requestHash change program cipher metas wire hc hm hw]
  have hl : cipher.length ≤ Usize.max := by rw [hc]; scalar_tac
  simp only [outcomeR26, hl, _root_.dite_true, digestR26, lift, bind_ok]
  unfold hashInput26 at hh
  simp only [hh, bind_ok, ht, arr_ne_self26, Bool.false_eq_true, ite_false]

theorem require_carrier31 (row : OptionTry26) (keyRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (w : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hreq : request.public = .Withdrawal w)
    (hid : solana_sdk_ids.sysvar.instructions.ID = .ok sysvar.key)
    (nw : sysvar.is_writable = false) (ns : sysvar.is_signer = false)
    (g : core.cell.Ref (Slice U8)) (r : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (s : Slice U8)
    (borrow : solana_account_info.AccountInfo.try_borrow_data sysvar = .ok (.Ok g, r))
    (deref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok s)
    (authority carrierPool proof requestHash change program : Array U8 32#usize) (f0 : U8) (cipher metas wire : List U8)
    (hc : cipher.length = 136) (hm : metas.length = 627) (hw : wire.length = 392)
    (programOk : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (hs : s.val = image31 authority f0 carrierPool proof requestHash change program cipher metas wire)
    (H : solana_hash.Hash)
    (hh : solana_sha256_hasher.hashv (hashInput26 cipher (by rw [hc]; scalar_tac)) = .ok H)
    (ht : solana_hash.Hash.to_bytes H = .ok w.delivery_digest) :
    pair_forest.require_delivery_carrier_v1 pool sysvar request = .ok (.Ok ()) := by
  have keyNe : core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
      sysvar.key sysvar.key = .ok false := by
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    rw [keyRow sysvar.key sysvar.key]
    simp
  unfold pair_forest.require_delivery_carrier_v1
  simp only [hid, bind_ok, keyNe, Bool.false_eq_true, ite_false, nw, ns, hreq, borrow, Aeneas.Std.uncurry]
  simp only [deref, programOk, bind_ok]
  exact carrier_accepts31 row s authority carrierPool proof requestHash change program f0 cipher metas wire
    hc hm hw hs H w.delivery_digest hh ht

/-- Observations at the carrier check on the instructions-sysvar account of the fee withdrawal (v2 136-byte ciphertext). -/
def ObsCarrier31 (pool : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (g : Guard14) (r : Release14) (s : Slice U8) (program : Array U8 32#usize) (wire : List U8)
    (H : solana_hash.Hash) (delivery : Array U8 32#usize)
    (a : Fin 19 → solana_account_info.AccountInfo) (kb : Fin 19 → Array U8 32#usize)
    (ser : Bool → Bool → Array U8 32#usize → List U8) (msgSigner msgWritable : Fin 19 → Bool) : Prop :=
  AspisContracts.SOLANA_INSTRUCTIONS_SYSVAR31.metaSerialisation31 ser a msgSigner msgWritable ∧
  (∀ i, solana_pubkey.Pubkey.to_bytes (a i).key = .ok (kb i)) ∧
  solana_sdk_ids.sysvar.instructions.ID = .ok sysvar.key ∧
  solana_account_info.AccountInfo.try_borrow_data sysvar = .ok (.Ok g, r) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok s ∧
  solana_pubkey.Pubkey.to_bytes pool = .ok program ∧
  ∃ (authority carrierPool proof requestHash change : Array U8 32#usize) (f0 : U8) (cipher : List U8)
    (hc : cipher.length = 136),
    wire.length = 392 ∧
    s.val = image31 authority f0 carrierPool proof requestHash change program cipher (metasOf31 ser a kb) wire ∧
    solana_sha256_hasher.hashv (hashInput26 cipher (by rw [hc]; scalar_tac)) = .ok H ∧
    solana_hash.Hash.to_bytes H = .ok delivery

theorem carrier_of_obs31 (row : OptionTry26) (keyRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (w : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hreq : request.public = .Withdrawal w)
    (nw : sysvar.is_writable = false) (ns : sysvar.is_signer = false)
    (g : Guard14) (r : Release14) (s : Slice U8) (program : Array U8 32#usize) (wire : List U8)
    (H : solana_hash.Hash)
    (a : Fin 19 → solana_account_info.AccountInfo) (kb : Fin 19 → Array U8 32#usize)
    (ser : Bool → Bool → Array U8 32#usize → List U8) (msgSigner msgWritable : Fin 19 → Bool)
    (obs : ObsCarrier31 pool sysvar g r s program wire H w.delivery_digest a kb ser msgSigner msgWritable) :
    pair_forest.require_delivery_carrier_v1 pool sysvar request = .ok (.Ok ()) := by
  obtain ⟨mrow,-,hid,borrow,deref,programOk,authority,carrierPool,proof,requestHash,change,f0,cipher,hc,
    hw,hs,hh,ht⟩ := obs
  exact require_carrier31 row keyRow pool sysvar request w hreq hid nw ns g r s borrow deref
    authority carrierPool proof requestHash change program f0 cipher (metasOf31 ser a kb) wire hc
    (metas_len31 ser a kb msgSigner msgWritable mrow) hw programOk hs H hh ht

open AspisRefine.Carrier26.Fixtures in
theorem stage2_withdrawal37_accepts31 (row : OptionTry26) (s : Slice U8) (f0 : U8) (metas wire : List U8)
    (hm : metas.length = 627) (hw : wire.length = 392)
    (hs : s.val = image31 stage2Authority f0 w37Pool stage2ProofAccount w37RequestHash w37ChangeCommitment
      stage2PoolProgram stage2ChangeCipherV2 metas wire)
    (H : solana_hash.Hash)
    (hh : solana_sha256_hasher.hashv (hashInput26 stage2ChangeCipherV2 (by rw [stage2ChangeCipherV2_len]; scalar_tac)) = .ok H)
    (ht : solana_hash.Hash.to_bytes H = .ok w37DeliveryDigest) :
    pair_forest.check_delivery_carrier_bytes_v1 s stage2PoolProgram true w37DeliveryDigest = .ok (.Ok ()) :=
  carrier_accepts31 row s stage2Authority w37Pool stage2ProofAccount w37RequestHash w37ChangeCommitment
    stage2PoolProgram f0 stage2ChangeCipherV2 metas wire stage2ChangeCipherV2_len hm hw hs H w37DeliveryDigest hh ht

#print axioms carrier_accepts31
#print axioms require_carrier31
#print axioms carrier_of_obs31
#print axioms stage2_withdrawal37_accepts31
end AspisRefine.Carrier31
end
