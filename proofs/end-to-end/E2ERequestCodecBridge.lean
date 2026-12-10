import AspisPaymentCodecDomain
import AspisPoolRequestRoundtrip

/-!
# E2ERequestCodecBridge — Cross-Program Pool-Encoder to Verifier-Decoder Request Agreement

Discharges the exact cross-program request codec agreement needed for joining the translated Pool
(`AspisX2`) with the translated Rust Verifier (`AspisX1`) on the Pool encoder's entire image,
with ZERO contract hypotheses (ZERO `AspisRefine.Payment.Codecs.RequestCodecAgreement`, ZERO
`sliceArrayNe`, ZERO `poolSliceArrayNe`; 3 standard axioms only).

Main theorem:
- `request_pool_encode_verifier_decode`: whenever `AspisX2`'s
  `encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)`, `AspisX1`'s
  `decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice b)` returns
  `.ok (.Ok (verPoolV1PairForestTerminalRequestV1 r))` whose `Codecs.poolPoolV1PairForestTerminalRequestV1`
  image equals `r`.
- `pool_encode_verifier_decode_eq`: if the verifier's `decode_pool_v1_pair_forest_terminal_request_v1 s`
  returns `.ok (.Ok rv)` on a slice `s` with `s.val = b.val`, then
  `Codecs.poolPoolV1PairForestTerminalRequestV1 rv = r`.

Note: `AspisRefine.Payment.Codecs.RequestCodecAgreement` (`AspisPaymentCodecTypes.lean:174`) is stated
over ALL `b : Slice U8` (including malformed byte slices returning identical error variants); that
stronger all-bytes equality remains open on `main`, while the call-path encoder-image agreement
proved here is all that the Pool-to-Verifier join needs.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.CodecBridge

open Aeneas Aeneas.Std
open AspisRefine.Payment.Codecs
open AspisRefine.Pool

/-! ## 1. Field-for-Field Pool → Verifier Request Mapping (Inverse of `Codecs.poolPoolV1*`) -/

def verCommonPublicV1
    (x : AspisX2.aspis_statement.pool_v1.payment_relation.CommonPublicV1) :
    AspisX1.aspis_statement.pool_v1.payment_relation.CommonPublicV1 :=
  { pool := x.pool
    deployment_domain := x.deployment_domain
    anchor_sequence := x.anchor_sequence
    anchor_root := x.anchor_root
    nullifier := x.nullifier
    asset_id := x.asset_id }

def verPoolV1PrivateTransferPublicV1
    (x : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) :
    AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1 :=
  { fee_amount := x.fee_amount
    fee_payout_token_account := x.fee_payout_token_account
    delivery_digest := x.delivery_digest
    pool := x.pool
    deployment_domain := x.deployment_domain
    anchor_sequence := x.anchor_sequence
    anchor_root := x.anchor_root
    nullifier := x.nullifier
    asset_id := x.asset_id
    recipient_commitment := x.recipient_commitment
    change_commitment := x.change_commitment }

def verPoolV1WithdrawalPublicV1
    (x : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) :
    AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1 :=
  { fee_amount := x.fee_amount
    fee_payout_token_account := x.fee_payout_token_account
    delivery_digest := x.delivery_digest
    pool := x.pool
    deployment_domain := x.deployment_domain
    anchor_sequence := x.anchor_sequence
    anchor_root := x.anchor_root
    nullifier := x.nullifier
    asset_id := x.asset_id
    amount := x.amount
    destination_token_account := x.destination_token_account
    change_commitment := x.change_commitment }

def verPoolV1PairForestTerminalPaymentV1
    (x : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1 :=
  match x with
  | .PrivateTransfer p => .PrivateTransfer (verPoolV1PrivateTransferPublicV1 p)
  | .Withdrawal p => .Withdrawal (verPoolV1WithdrawalPublicV1 p)

def verPoolV1PairForestTerminalRequestV1
    (x : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1 :=
  { verifier_profile := x.verifier_profile
    verifier_release := x.verifier_release
    pool_program := x.pool_program
    «public» := verPoolV1PairForestTerminalPaymentV1 x.«public» }

theorem pool_ver_transfer
    (x : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) :
    poolPoolV1PrivateTransferPublicV1 (verPoolV1PrivateTransferPublicV1 x) = x := by
  cases x; rfl

theorem pool_ver_withdrawal
    (x : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) :
    poolPoolV1WithdrawalPublicV1 (verPoolV1WithdrawalPublicV1 x) = x := by
  cases x; rfl

theorem pool_ver_payment
    (x : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) :
    poolPoolV1PairForestTerminalPaymentV1 (verPoolV1PairForestTerminalPaymentV1 x) = x := by
  cases x <;> simp [poolPoolV1PairForestTerminalPaymentV1, verPoolV1PairForestTerminalPaymentV1,
    pool_ver_transfer, pool_ver_withdrawal]

theorem pool_ver_request
    (x : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    poolPoolV1PairForestTerminalRequestV1 (verPoolV1PairForestTerminalRequestV1 x) = x := by
  cases x
  simp [poolPoolV1PairForestTerminalRequestV1, verPoolV1PairForestTerminalRequestV1, pool_ver_payment]

/-! ## 2. Validation Correspondence (`AspisX2` → `AspisX1`) -/

private theorem digest_is_canonical_x1_eq_x2 (a : Array U32 8#usize) :
    AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical a =
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a := by
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical
    AspisX1.aspis_core.field.P AspisX2.aspis_core.field.P
  rfl

private theorem validate_common_x1_of_x2
    (c : AspisX2.aspis_statement.pool_v1.payment_relation.CommonPublicV1)
    (h : AspisX2.aspis_statement.pool_v1.payment_relation.validate_common c = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_common (verCommonPublicV1 c) = .ok (.Ok ()) := by
  unfold AspisX2.aspis_statement.pool_v1.payment_relation.validate_common at h
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_common verCommonPublicV1
  unfold AspisX2.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    AspisX2.aspis_core.field.P at h
  unfold AspisX1.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    AspisX1.aspis_core.field.P
  rw [digest_is_canonical_x1_eq_x2, digest_is_canonical_x1_eq_x2]
  obtain ⟨b1, h1, h⟩ := bind_ok_inv _ _ _ h
  cases b1 <;> simp at h
  obtain ⟨b2, h2, h⟩ := bind_ok_inv _ _ _ h
  cases b2 <;> simp at h
  obtain ⟨cap, hcap, h⟩ := bind_ok_inv _ _ _ h
  split at h
  · simp at h
  · rename_i hgt
    obtain ⟨b4, h4, h⟩ := bind_ok_inv _ _ _ h
    cases b4 <;> simp at h
    obtain ⟨b5, h5, h⟩ := bind_ok_inv _ _ _ h
    cases b5 <;> simp at h
    have hnotge : ¬ c.asset_id ≥ 2147483647#u32 := by
      simp only [ge_iff_le, UScalar.le_equiv]
      have hP : (2147483647#u32).val = 2147483647 := by decide
      omega
    simp [h1, h2, hcap, hgt, h4, h5, hnotge, bind_ok]

private theorem validate_fee_x1_of_x2
    (amount : U32) (payout : Array U8 32#usize)
    (h : AspisX2.aspis_statement.pool_v1.payment_relation.validate_fee amount payout = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee amount payout = .ok (.Ok ()) := by
  unfold AspisX2.aspis_statement.pool_v1.payment_relation.validate_fee
    AspisX2.aspis_statement.spend.VALUE_LIMIT at h
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee
    AspisX1.aspis_statement.spend.VALUE_LIMIT
  obtain ⟨lim, hlim, h⟩ := bind_ok_inv _ _ _ h
  split_ifs at h with hge
  · simp at h
  · obtain ⟨b2, h2, h⟩ := bind_ok_inv _ _ _ h
    simp only [hlim, hge, h2, bind_ok, ite_false]
    split_ifs at h ⊢ <;> simp_all

private theorem validate_transfer_x1_of_x2
    (p : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (h : AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1
      (verPoolV1PrivateTransferPublicV1 p) = .ok (.Ok ()) := by
  unfold AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1
    AspisX2.aspis_statement.pool_v1.payment_relation.transfer_common at h
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1
    AspisX1.aspis_statement.pool_v1.payment_relation.transfer_common
  simp only [bind_ok, verPoolV1PrivateTransferPublicV1] at h ⊢
  obtain ⟨r, hc, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok] at h
  | Ok u =>
    cases u
    have hc1 := validate_common_x1_of_x2 _ hc
    simp only [verCommonPublicV1] at hc1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hf, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok] at h
    | Ok u1 =>
      cases u1
      have hf1 := validate_fee_x1_of_x2 _ _ hf
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨b1, hd1, h⟩ := bind_ok_inv _ _ _ h
      cases b1 <;> simp at h
      obtain ⟨b2, hd2, h⟩ := bind_ok_inv _ _ _ h
      cases b2 <;> simp at h
      rw [digest_is_canonical_x1_eq_x2, digest_is_canonical_x1_eq_x2]
      simp [hc1, hf1, hd1, hd2, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

private theorem validate_withdrawal_x1_of_x2
    (p : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (h : AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1
      (verPoolV1WithdrawalPublicV1 p) = .ok (.Ok ()) := by
  unfold AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1
    AspisX2.aspis_statement.pool_v1.payment_relation.withdrawal_common at h
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1
    AspisX1.aspis_statement.pool_v1.payment_relation.withdrawal_common
  simp only [bind_ok, verPoolV1WithdrawalPublicV1] at h ⊢
  obtain ⟨r, hc, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok] at h
  | Ok u =>
    cases u
    have hc1 := validate_common_x1_of_x2 _ hc
    simp only [verCommonPublicV1] at hc1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hf, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok] at h
    | Ok u1 =>
      cases u1
      have hf1 := validate_fee_x1_of_x2 _ _ hf
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      unfold AspisX2.aspis_statement.spend.VALUE_LIMIT at h
      unfold AspisX1.aspis_statement.spend.VALUE_LIMIT
      split at h
      · simp at h
      · rename_i hz
        obtain ⟨lim, hlim, h⟩ := bind_ok_inv _ _ _ h
        split at h
        · simp at h
        · rename_i hge
          obtain ⟨bd, hdest, h⟩ := bind_ok_inv _ _ _ h
          cases bd <;> simp at h
          obtain ⟨bc, hd, h⟩ := bind_ok_inv _ _ _ h
          cases bc <;> simp at h
          rw [digest_is_canonical_x1_eq_x2]
          simp [hc1, hf1, hz, hlim, hge, hdest, hd, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          simp only [ge_iff_le, UScalar.le_equiv] at hge
          omega

/-! ## 3. Digest & Payment Wire Decoding in `AspisX1` -/

private theorem m31_bytes_canonical_x1 (x : U32) (hx : x < AspisX2.aspis_core.field.P) :
    AspisX1.aspis_core.field.M31.from_le_bytes (core.num.U32.to_le_bytes x) = .ok (some x) := by
  simp [AspisX1.aspis_core.field.M31.from_le_bytes, Aeneas.Std.lift, u32_bytes_roundtrip]
  simpa only [UScalar.lt_equiv, AspisX1.aspis_core.field.P, AspisX2.aspis_core.field.P] using hx

private theorem digest_decode_eight_x1 (a0 a1 a2 a3 a4 a5 a6 a7 : U32)
    (h0 : a0 < AspisX2.aspis_core.field.P)
    (h1 : a1 < AspisX2.aspis_core.field.P)
    (h2 : a2 < AspisX2.aspis_core.field.P)
    (h3 : a3 < AspisX2.aspis_core.field.P)
    (h4 : a4 < AspisX2.aspis_core.field.P)
    (h5 : a5 < AspisX2.aspis_core.field.P)
    (h6 : a6 < AspisX2.aspis_core.field.P)
    (h7 : a7 < AspisX2.aspis_core.field.P) :
    AspisX1.aspis_statement.atomic_statement.decode_digest_canonical
      (digestBytes8 a0 a1 a2 a3 a4 a5 a6 a7) =
      .ok (.Ok (Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7])) := by
  obtain ⟨b0, b1, b2, b3, hs0⟩ := List.length_eq_four.mp (word_bytes_length a0)
  have hw0 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = .ok (some a0) := by
    have he : Array.make 4#usize [b0, b1, b2, b3] = core.num.U32.to_le_bytes a0 := by
      apply Aeneas.Std.Array.ext; simpa using hs0.symm
    rw [he]; exact m31_bytes_canonical_x1 a0 h0
  obtain ⟨b4, b5, b6, b7, hs1⟩ := List.length_eq_four.mp (word_bytes_length a1)
  have hw1 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7]) = .ok (some a1) := by
    have he : Array.make 4#usize [b4, b5, b6, b7] = core.num.U32.to_le_bytes a1 := by
      apply Aeneas.Std.Array.ext; simpa using hs1.symm
    rw [he]; exact m31_bytes_canonical_x1 a1 h1
  obtain ⟨b8, b9, b10, b11, hs2⟩ := List.length_eq_four.mp (word_bytes_length a2)
  have hw2 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b8, b9, b10, b11]) = .ok (some a2) := by
    have he : Array.make 4#usize [b8, b9, b10, b11] = core.num.U32.to_le_bytes a2 := by
      apply Aeneas.Std.Array.ext; simpa using hs2.symm
    rw [he]; exact m31_bytes_canonical_x1 a2 h2
  obtain ⟨b12, b13, b14, b15, hs3⟩ := List.length_eq_four.mp (word_bytes_length a3)
  have hw3 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b12, b13, b14, b15]) = .ok (some a3) := by
    have he : Array.make 4#usize [b12, b13, b14, b15] = core.num.U32.to_le_bytes a3 := by
      apply Aeneas.Std.Array.ext; simpa using hs3.symm
    rw [he]; exact m31_bytes_canonical_x1 a3 h3
  obtain ⟨b16, b17, b18, b19, hs4⟩ := List.length_eq_four.mp (word_bytes_length a4)
  have hw4 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b16, b17, b18, b19]) = .ok (some a4) := by
    have he : Array.make 4#usize [b16, b17, b18, b19] = core.num.U32.to_le_bytes a4 := by
      apply Aeneas.Std.Array.ext; simpa using hs4.symm
    rw [he]; exact m31_bytes_canonical_x1 a4 h4
  obtain ⟨b20, b21, b22, b23, hs5⟩ := List.length_eq_four.mp (word_bytes_length a5)
  have hw5 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b20, b21, b22, b23]) = .ok (some a5) := by
    have he : Array.make 4#usize [b20, b21, b22, b23] = core.num.U32.to_le_bytes a5 := by
      apply Aeneas.Std.Array.ext; simpa using hs5.symm
    rw [he]; exact m31_bytes_canonical_x1 a5 h5
  obtain ⟨b24, b25, b26, b27, hs6⟩ := List.length_eq_four.mp (word_bytes_length a6)
  have hw6 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b24, b25, b26, b27]) = .ok (some a6) := by
    have he : Array.make 4#usize [b24, b25, b26, b27] = core.num.U32.to_le_bytes a6 := by
      apply Aeneas.Std.Array.ext; simpa using hs6.symm
    rw [he]; exact m31_bytes_canonical_x1 a6 h6
  obtain ⟨b28, b29, b30, b31, hs7⟩ := List.length_eq_four.mp (word_bytes_length a7)
  have hw7 : AspisX1.aspis_core.field.M31.from_le_bytes (Array.make 4#usize [b28, b29, b30, b31]) = .ok (some a7) := by
    have he : Array.make 4#usize [b28, b29, b30, b31] = core.num.U32.to_le_bytes a7 := by
      apply Aeneas.Std.Array.ext; simpa using hs7.symm
    rw [he]; exact m31_bytes_canonical_x1 a7 h7
  simp [AspisX1.aspis_statement.atomic_statement.decode_digest_canonical, digestBytes8,
    Array.index_usize, bind_ok,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]

theorem digest_codec_roundtrip_x1 (a : Array U32 8#usize)
    (hc : AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true) :
    AspisX1.aspis_statement.atomic_statement.decode_digest_canonical (digestEncoderBytes a) = .ok (.Ok a) := by
  rw [digest_encoder_bytes]
  have he := digest_eight a
  rw [he] at hc
  have hs := (digest_check_eight _ _ _ _ _ _ _ _).mp hc
  rw [digest_decode_eight_x1 _ _ _ _ _ _ _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2]
  rw [← he]

-- Aeneas 284-byte slice simp chain mirrors `AspisPoolPaymentInverse.transfer_decode_wire`.
set_option maxRecDepth 4096 in
theorem transfer_decode_wire_x1
    (p : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (hv : AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1
      (Array.to_slice (transferWire p)) = .ok (.Ok (verPoolV1PrivateTransferPublicV1 p)) := by
  obtain ⟨hcommon, hrecipient, hchange⟩ := transfer_validation_digests p hv
  obtain ⟨hroot, hnull, hasset⟩ := common_validation_digests _ hcommon
  have hcommon1 := validate_common_x1_of_x2 _ hcommon
  simp only [verCommonPublicV1] at hcommon1
  have hv1 := validate_transfer_x1_of_x2 p hv
  simp only [verPoolV1PrivateTransferPublicV1] at hv1
  have hdroot := digest_codec_roundtrip_x1 p.anchor_root hroot
  have hdnull := digest_codec_roundtrip_x1 p.nullifier hnull
  have hdrecipient := digest_codec_roundtrip_x1 p.recipient_commitment hrecipient
  have hdchange := digest_codec_roundtrip_x1 p.change_commitment hchange
  have hfee : p.fee_payout_token_account.val.length = 32 := by have := p.fee_payout_token_account.property; scalar_tac
  have hdig : p.delivery_digest.val.length = 32 := by have := p.delivery_digest.property; scalar_tac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hr : (digestEncoderBytes p.anchor_root).val.length = 32 := by have := (digestEncoderBytes p.anchor_root).property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by have := (digestEncoderBytes p.nullifier).property; scalar_tac
  have ho : (digestEncoderBytes p.recipient_commitment).val.length = 32 := by have := (digestEncoderBytes p.recipient_commitment).property; scalar_tac
  have hc : (digestEncoderBytes p.change_commitment).val.length = 32 := by have := (digestEncoderBytes p.change_commitment).property; scalar_tac
  have hs : (core.num.U64.to_le_bytes p.anchor_sequence).val.length = 8 := by have := (core.num.U64.to_le_bytes p.anchor_sequence).property; scalar_tac
  have hasset' : ¬ p.asset_id ≥ AspisX1.aspis_core.field.P := by
    simpa only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, Nat.not_le,
      AspisX1.aspis_core.field.P, AspisX2.aspis_core.field.P] using hasset
  simp only [ge_iff_le, UScalar.le_equiv] at hasset'
  have h216 (h : 284 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 284 h = 284#usize := by
    apply UScalar.val_eq_imp; rfl
  have h32 (h : 32 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 32 h = 32#usize := by
    apply UScalar.val_eq_imp; rfl
  have htag : (UScalar.mk (read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer).bv : U8).val = 1 := by rfl
  have hzero : (core.num.U32.to_le_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    simp [core.num.U32.to_le_bytes, BitVec.toLEBytes] <;> decide
  simp [verPoolV1PrivateTransferPublicV1, htag, hzero, h216, h32, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1,
    AspisX1.aspis_statement.pool_v1.payment_relation.require_header,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_common,
    transferWire, commonBytes, hdroot, hdnull, hdrecipient, hdchange,
    hcommon1, hv1, hasset', u32_bytes_roundtrip, u64_bytes_roundtrip,
    core.array.TryFromSharedArraySlice.try_from, core.array.TryFromArrayCopySlice.try_from,
    AspisX1.aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.slice.cmp.PartialEqSlice.eq,
    List.allM, core.cmp.PartialEqU8,
    core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize,
    List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc,
    hpool, hdep, hr, hn, ho, hc, hs, hfee, hdig, word_bytes_length,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_CANONICAL_FEE,
    AspisX1.aspis_statement.pool_v1.payment_relation.FEE_AMOUNT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.FEE_PAYOUT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.DELIVERY_DIGEST_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.DEPLOYMENT_DOMAIN_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_SEQUENCE_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_ROOT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.NULLIFIER_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ASSET_ID_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
    AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    bind_ok, Aeneas.Std.lift, UScalar.cast]

-- Aeneas 284-byte slice simp chain mirrors `AspisPoolPaymentInverse.withdrawal_decode_wire`.
set_option maxRecDepth 4096 in
theorem withdrawal_decode_wire_x1
    (p : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hv : AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1
      (Array.to_slice (withdrawalWire p)) = .ok (.Ok (verPoolV1WithdrawalPublicV1 p)) := by
  obtain ⟨hcommon, hchange⟩ := withdrawal_validation_digests p hv
  obtain ⟨hroot, hnull, hasset⟩ := common_validation_digests _ hcommon
  have hcommon1 := validate_common_x1_of_x2 _ hcommon
  simp only [verCommonPublicV1] at hcommon1
  have hv1 := validate_withdrawal_x1_of_x2 p hv
  simp only [verPoolV1WithdrawalPublicV1] at hv1
  have hdroot := digest_codec_roundtrip_x1 p.anchor_root hroot
  have hdnull := digest_codec_roundtrip_x1 p.nullifier hnull
  have hdchange := digest_codec_roundtrip_x1 p.change_commitment hchange
  have hfee : p.fee_payout_token_account.val.length = 32 := by have := p.fee_payout_token_account.property; scalar_tac
  have hdig : p.delivery_digest.val.length = 32 := by have := p.delivery_digest.property; scalar_tac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hr : (digestEncoderBytes p.anchor_root).val.length = 32 := by have := (digestEncoderBytes p.anchor_root).property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by have := (digestEncoderBytes p.nullifier).property; scalar_tac
  have ho : p.destination_token_account.val.length = 32 := by have := p.destination_token_account.property; scalar_tac
  have hc : (digestEncoderBytes p.change_commitment).val.length = 32 := by have := (digestEncoderBytes p.change_commitment).property; scalar_tac
  have hs : (core.num.U64.to_le_bytes p.anchor_sequence).val.length = 8 := by have := (core.num.U64.to_le_bytes p.anchor_sequence).property; scalar_tac
  have hasset' : ¬ p.asset_id ≥ AspisX1.aspis_core.field.P := by
    simpa only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, Nat.not_le,
      AspisX1.aspis_core.field.P, AspisX2.aspis_core.field.P] using hasset
  simp only [ge_iff_le, UScalar.le_equiv] at hasset'
  have h216 (h : 284 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 284 h = 284#usize := by
    apply UScalar.val_eq_imp; rfl
  have h32 (h : 32 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 32 h = 32#usize := by
    apply UScalar.val_eq_imp; rfl
  have htag : (UScalar.mk (read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal).bv : U8).val = 2 := by rfl
  simp [verPoolV1WithdrawalPublicV1, htag, h216, h32, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1,
    AspisX1.aspis_statement.pool_v1.payment_relation.require_header,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_common,
    withdrawalWire, commonBytes, hdroot, hdnull, hdchange,
    hcommon1, hv1, hasset', u32_bytes_roundtrip, u64_bytes_roundtrip,
    core.array.TryFromSharedArraySlice.try_from, core.array.TryFromArrayCopySlice.try_from,
    AspisX1.aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.slice.cmp.PartialEqSlice.eq,
    List.allM, core.cmp.PartialEqU8,
    core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize,
    List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc,
    hpool, hdep, hr, hn, ho, hc, hs, hfee, hdig, word_bytes_length,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_WITHDRAWAL_STATEMENT_MAGIC,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_WITHDRAWAL_STATEMENT_MAGIC,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_CANONICAL_FEE,
    AspisX1.aspis_statement.pool_v1.payment_relation.FEE_AMOUNT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.FEE_PAYOUT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.DELIVERY_DIGEST_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.DEPLOYMENT_DOMAIN_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_SEQUENCE_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_ROOT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.NULLIFIER_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ASSET_ID_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
    AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    bind_ok, Aeneas.Std.lift, UScalar.cast]

/-! ## 4. Full 388-Byte Request Pool-Encoder → Verifier-Decoder Theorem -/

private theorem transition_transfer_x1 :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind 1#u8 =
      .ok (.Ok AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer) := by
  have h1 : UScalar.cast .U8 (U8.wrapping_add 1#u8 0#u8) = 1#u8 := by
    unfold UScalar.cast U8.wrapping_add; decide
  have h2 : UScalar.cast .U8 (U8.wrapping_add 2#u8 0#u8) = 2#u8 := by
    unfold UScalar.cast U8.wrapping_add; decide
  simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind,
    Aeneas.Std.lift, bind_ok, h1, h2]
  simp

private theorem transition_withdrawal_x1 :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind 2#u8 =
      .ok (.Ok AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal) := by
  have h1 : UScalar.cast .U8 (U8.wrapping_add 1#u8 0#u8) = 1#u8 := by
    unfold UScalar.cast U8.wrapping_add; decide
  have h2 : UScalar.cast .U8 (U8.wrapping_add 2#u8 0#u8) = 2#u8 := by
    unfold UScalar.cast U8.wrapping_add; decide
  simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind,
    Aeneas.Std.lift, bind_ok, h1, h2]
  simp

-- Aeneas 388-byte slice simp chain mirrors `AspisPoolRequestDecode.request_decode_wire_of_calls`.
set_option maxRecDepth 4096 in
theorem request_pool_encode_verifier_decode
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize)
    (h : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b)) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice b) = .ok (.Ok (verPoolV1PairForestTerminalRequestV1 r)) := by
  obtain ⟨h0, h1, h2, _, _⟩ := request_encode_calls r b h
  obtain ⟨payment, hp, hwire⟩ := request_encode_layout r b h
  rw [hwire]
  have hl0 : r.verifier_profile.val.length = 32 := by have := r.verifier_profile.property; scalar_tac
  have hl1 : r.verifier_release.val.length = 32 := by have := r.verifier_release.property; scalar_tac
  have hl2 : r.pool_program.val.length = 32 := by have := r.pool_program.property; scalar_tac
  have hlp : payment.val.length = 284 := by have := payment.property; scalar_tac
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
  rw [verifier_request_size]
  cases r with
  | mk vp vr pp pub =>
    cases pub with
    | PrivateTransfer p =>
      have hv := transfer_encode_validated p payment hp
      have he := transfer_encode_wire p hv
      have hpb : payment = transferWire p :=
        core.result.Result.Ok.inj (Result.ok_injective (hp.symm.trans he))
      have hd := transfer_decode_wire_x1 p hv
      rw [← hpb] at hd
      simp only [Array.to_slice] at hd
      simp [requestWire, paymentTag, verPoolV1PairForestTerminalRequestV1,
        verPoolV1PairForestTerminalPaymentV1, bind_ok, Aeneas.Std.lift, hd, h0, h1, h2,
        core.array.TryFromArrayCopySlice.try_from, Array.from_slice,
        core.array.Array.index, core.ops.index.IndexSlice,
        core.slice.index.SliceIndexRangeFullSlice.index,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        AspisX1.Slice.Insts.CoreCmpPartialEqSlice, core.slice.cmp.PartialEqSlice.eq, core.cmp.PartialEqU8,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        UScalar.cast, Slice.drop, Slice.from_val,
        core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeToUsizeSlice.index,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        core.slice.index.SliceIndexRangeUsizeSlice.index,
        Array.to_slice, Slice.len, Slice.length, Slice.index_usize, List.slice,
        List.take_append, List.drop_append, List.take_take, List.append_assoc,
        hl0, hl1, hl2, hlp,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC,
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
        AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
        transition_transfer_x1,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PROFILE_OFFSET,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_RELEASE_OFFSET,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_POOL_PROGRAM_OFFSET,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PAYMENT_OFFSET]
    | Withdrawal p =>
      have hv := withdrawal_encode_validated p payment hp
      have he := withdrawal_encode_wire p hv
      have hpb : payment = withdrawalWire p :=
        core.result.Result.Ok.inj (Result.ok_injective (hp.symm.trans he))
      have hd := withdrawal_decode_wire_x1 p hv
      rw [← hpb] at hd
      simp only [Array.to_slice] at hd
      simp [requestWire, paymentTag, verPoolV1PairForestTerminalRequestV1,
        verPoolV1PairForestTerminalPaymentV1, bind_ok, Aeneas.Std.lift, hd, h0, h1, h2,
        core.array.TryFromArrayCopySlice.try_from, Array.from_slice,
        core.array.Array.index, core.ops.index.IndexSlice,
        core.slice.index.SliceIndexRangeFullSlice.index,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        AspisX1.Slice.Insts.CoreCmpPartialEqSlice, core.slice.cmp.PartialEqSlice.eq, core.cmp.PartialEqU8,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        UScalar.cast, Slice.drop, Slice.from_val,
        core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeToUsizeSlice.index,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        core.slice.index.SliceIndexRangeUsizeSlice.index,
        Array.to_slice, Slice.len, Slice.length, Slice.index_usize, List.slice,
        List.take_append, List.drop_append, List.take_take, List.append_assoc,
        hl0, hl1, hl2, hlp,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC,
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
        AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
        transition_withdrawal_x1,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PROFILE_OFFSET,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_RELEASE_OFFSET,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_POOL_PROGRAM_OFFSET,
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PAYMENT_OFFSET]

/-- Call-path cross-program request identity: whenever `AspisX2` encodes `r` to `b`, and `AspisX1`
decodes a slice `s` with the same byte list `s.val = b.val` to `rv`, the `Codecs` translation of
`rv` equals `r`. ZERO contract hypotheses (ZERO `RequestCodecAgreement`, ZERO `sliceArrayNe`,
ZERO `poolSliceArrayNe`; 3 standard axioms only). -/
theorem pool_encode_verifier_decode_eq
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize) (s : Slice U8)
    (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hEnc : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b))
    (hs : s.val = b.val)
    (hDec : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 s =
      .ok (.Ok rv)) :
    poolPoolV1PairForestTerminalRequestV1 rv = r := by
  have hsEq : s = Array.to_slice b := by
    apply Aeneas.Std.Slice.ext
    simpa [Array.to_slice] using hs
  rw [hsEq] at hDec
  have hV := request_pool_encode_verifier_decode r b hEnc
  have hrv : rv = verPoolV1PairForestTerminalRequestV1 r :=
    core.result.Result.Ok.inj (Result.ok_injective (hDec.symm.trans hV))
  rw [hrv]
  exact pool_ver_request r

#check @request_pool_encode_verifier_decode
#check @pool_encode_verifier_decode_eq
#print axioms request_pool_encode_verifier_decode
#print axioms pool_encode_verifier_decode_eq

end AspisE2E.CodecBridge
end
