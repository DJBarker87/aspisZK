import AspisPoolPaymentInverse

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_forest_terminal

theorem transfer_codec_roundtrip (p : PoolV1PrivateTransferPublicV1) (b : Array U8 284#usize)
    (h : encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok b)) :
    decode_pool_v1_private_transfer_public_v1 (Array.to_slice b) = .ok (.Ok p) := by
  have hv := transfer_encode_validated p b h
  have he := transfer_encode_wire p hv
  have hb := core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans he))
  rw [hb]
  exact transfer_decode_wire p hv

theorem withdrawal_codec_roundtrip (p : PoolV1WithdrawalPublicV1) (b : Array U8 284#usize)
    (h : encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok b)) :
    decode_pool_v1_withdrawal_public_v1 (Array.to_slice b) = .ok (.Ok p) := by
  have hv := withdrawal_encode_validated p b h
  have he := withdrawal_encode_wire p hv
  have hb := core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans he))
  rw [hb]
  exact withdrawal_decode_wire p hv

theorem payment_codec_roundtrip (p : PoolV1PairForestTerminalPaymentV1) (b : Array U8 284#usize)
    (h : encodePayment p = .ok (.Ok b)) :
    decodePayment p (Array.to_slice b) = .ok (.Ok p) := by
  cases p with
  | PrivateTransfer p =>
    have hd := transfer_codec_roundtrip p b h
    simp only [decodePayment, hd, bind_ok]
  | Withdrawal p =>
    have hd := withdrawal_codec_roundtrip p b h
    simp only [decodePayment, hd, bind_ok]

/-- Actual pinned Pool request codec identity on its encoder's entire image. -/
theorem request_codec_roundtrip
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : PoolV1PairForestTerminalRequestV1) (b : Array U8 388#usize)
    (h : encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)) :
    decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice b) = .ok (.Ok r) := by
  obtain ⟨h0,h1,h2,_,_⟩ := request_encode_calls r b h
  obtain ⟨payment,hp,hwire⟩ := request_encode_layout r b h
  rw [hwire]
  exact request_decode_wire_of_calls hne r payment h0 h1 h2 (payment_codec_roundtrip _ _ hp)

#print axioms transfer_codec_roundtrip
#print axioms withdrawal_codec_roundtrip
#print axioms payment_codec_roundtrip
#print axioms request_codec_roundtrip
end AspisRefine.Pool
