import AspisDeliveryCarrierImage26

/-! The v2 carrier check succeeds on the v2 relayer transaction and refuses the legacy v1 carrier.

`carrier_accepts26`: the emitted `check_delivery_carrier_bytes_v1` returns Ok on a sysvar slice whose
bytes are `image26` (344-byte v2 withdrawal carrier, 136-byte change ciphertext), when the emitted
hash of (domain, change ciphertext) is observed as H and the expected digest is the bytes of H.
`require_carrier26`: the full `require_delivery_carrier_v1` returns Ok for a withdrawal request.
`carrier_accepts_transfer26`: the emitted `check_delivery_carrier_bytes_v1` returns Ok on `imageT26`
(1,576-byte v2 private-transfer carrier, 1,368-byte ciphertexts).
`stage2_withdrawal0_accepts26`, `stage2_transfer0_accepts26`, and
`stage2_legacy_v1_withdrawal0_refused_check26` instantiate these on the real exported settlement
test-suite transactions (`AspisV2CarrierFixtures`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace AspisRefine.Carrier26
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest

/-- The argument the Pool passes to the emitted hash: [domain, ciphertext]. -/
def hashInput26 (cipher : List U8) (h : cipher.length ≤ Usize.max) : Slice (Slice U8) :=
  Array.to_slice (Array.make 2#usize [POOL_V1_DELIVERY_DIGEST_DOMAIN, Slice.from cipher h])

theorem arr_ne_self26 (a : Array U8 32#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    a.to_slice a.to_slice (by intro x y; simp)
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice a.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice, Slice.length]
  rw [← heq] at hs
  obtain ⟨b, hb, hv⟩ := spec_result hs
  have : b = true := by simpa using hv
  simp [core.array.equality.PartialEqArray.ne, hb, this]

theorem carrier_accepts26 (row : OptionTry26) (s : Slice U8)
    (authority pool proof requestHash change program : Array U8 32#usize) (cipher metas wire : List U8)
    (hc : cipher.length = 136) (hm : metas.length = 594) (hw : wire.length = 392)
    (hs : s.val = image26 authority pool proof requestHash change program cipher metas wire)
    (H : solana_hash.Hash) (digest : Array U8 32#usize)
    (hh : solana_sha256_hasher.hashv (hashInput26 cipher (by rw [hc]; scalar_tac)) = .ok H)
    (ht : solana_hash.Hash.to_bytes H = .ok digest) :
    pair_forest.check_delivery_carrier_bytes_v1 s program true digest = .ok (.Ok ()) := by
  rw [check_model26 row, hs, image_model26 authority pool proof requestHash change program cipher metas wire hc hm hw]
  have hl : cipher.length ≤ Usize.max := by rw [hc]; scalar_tac
  simp only [outcomeR26, hl, _root_.dite_true, digestR26, lift, bind_ok]
  unfold hashInput26 at hh
  simp only [hh, bind_ok, ht, arr_ne_self26, Bool.false_eq_true, ite_false]

theorem carrier_accepts_transfer26 (row : OptionTry26) (s : Slice U8)
    (authority pool proof requestHash recipient change program : Array U8 32#usize) (cipher metas wire : List U8)
    (hc : cipher.length = 1368) (hm : metas.length = 594) (hw : wire.length = 392)
    (hs : s.val = imageT26 authority pool proof requestHash recipient change program cipher metas wire)
    (H : solana_hash.Hash) (digest : Array U8 32#usize)
    (hh : solana_sha256_hasher.hashv (hashInput26 cipher (by rw [hc]; scalar_tac)) = .ok H)
    (ht : solana_hash.Hash.to_bytes H = .ok digest) :
    pair_forest.check_delivery_carrier_bytes_v1 s program false digest = .ok (.Ok ()) := by
  rw [check_model26 row, hs, image_model_transfer26 authority pool proof requestHash recipient change program cipher metas wire hc hm hw]
  have hl : cipher.length ≤ Usize.max := by rw [hc]; scalar_tac
  simp only [outcomeR26, hl, _root_.dite_true, digestR26, lift, bind_ok]
  unfold hashInput26 at hh
  simp only [hh, bind_ok, ht, arr_ne_self26, Bool.false_eq_true, ite_false]

theorem require_carrier26 (row : OptionTry26) (keyRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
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
    (authority carrierPool proof requestHash change program : Array U8 32#usize) (cipher metas wire : List U8)
    (hc : cipher.length = 136) (hm : metas.length = 594) (hw : wire.length = 392)
    (programOk : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (hs : s.val = image26 authority carrierPool proof requestHash change program cipher metas wire)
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
  exact carrier_accepts26 row s authority carrierPool proof requestHash change program cipher metas wire
    hc hm hw hs H w.delivery_digest hh ht

/-! Concrete emitted-check theorems on the exported `relayer_stage2` transactions. -/
open Fixtures in
theorem stage2_withdrawal0_accepts26 (row : OptionTry26) (s : Slice U8) (metas wire : List U8)
    (hm : metas.length = 594) (hw : wire.length = 392)
    (hs : s.val = image26 stage2Authority w0Pool stage2ProofAccount w0RequestHash w0ChangeCommitment
      stage2PoolProgram stage2ChangeCipherV2 metas wire)
    (H : solana_hash.Hash)
    (hh : solana_sha256_hasher.hashv (hashInput26 stage2ChangeCipherV2 (by rw [stage2ChangeCipherV2_len]; scalar_tac)) = .ok H)
    (ht : solana_hash.Hash.to_bytes H = .ok w0DeliveryDigest) :
    pair_forest.check_delivery_carrier_bytes_v1 s stage2PoolProgram true w0DeliveryDigest = .ok (.Ok ()) :=
  carrier_accepts26 row s stage2Authority w0Pool stage2ProofAccount w0RequestHash w0ChangeCommitment
    stage2PoolProgram stage2ChangeCipherV2 metas wire stage2ChangeCipherV2_len hm hw hs H w0DeliveryDigest hh ht

open Fixtures in
theorem stage2_transfer0_accepts26 (row : OptionTry26) (s : Slice U8) (metas wire : List U8)
    (hm : metas.length = 594) (hw : wire.length = 392)
    (hs : s.val = imageT26 stage2Authority t0Pool stage2ProofAccount t0RequestHash t0RecipientCommitment
      t0ChangeCommitment stage2PoolProgram stage2TransferCipherV2 metas wire)
    (H : solana_hash.Hash)
    (hh : solana_sha256_hasher.hashv (hashInput26 stage2TransferCipherV2 (by rw [stage2TransferCipherV2_len]; scalar_tac)) = .ok H)
    (ht : solana_hash.Hash.to_bytes H = .ok t0DeliveryDigest) :
    pair_forest.check_delivery_carrier_bytes_v1 s stage2PoolProgram false t0DeliveryDigest = .ok (.Ok ()) :=
  carrier_accepts_transfer26 row s stage2Authority t0Pool stage2ProofAccount t0RequestHash t0RecipientCommitment
    t0ChangeCommitment stage2PoolProgram stage2TransferCipherV2 metas wire stage2TransferCipherV2_len hm hw hs H t0DeliveryDigest hh ht

open Fixtures in
theorem stage2_legacy_v1_withdrawal0_refused_check26 (row : OptionTry26) (s : Slice U8)
    (w : Bool) (exp : Array U8 32#usize) (metas wire : List U8)
    (hm : metas.length = 594) (hw : wire.length = 392)
    (hs : s.val = imageV1_26 stage2Authority w0Pool stage2ProofAccount w0RequestHash w0ChangeCommitment
      stage2PoolProgram stage2LegacyV1Cipher metas wire) :
    pair_forest.check_delivery_carrier_bytes_v1 s stage2PoolProgram w exp = rejectR26 .InvalidDeliveryCarrier := by
  rw [check_model26 row, hs, stage2_legacy_v1_withdrawal0_refused26 w metas wire hm hw]
  rfl

#print axioms carrier_accepts26
#print axioms carrier_accepts_transfer26
#print axioms require_carrier26
#print axioms stage2_withdrawal0_accepts26
#print axioms stage2_transfer0_accepts26
#print axioms stage2_legacy_v1_withdrawal0_refused_check26
end AspisRefine.Carrier26
end
