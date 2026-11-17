import AspisPaymentCodecTypes
import AspisPoolRequestDomain
import AspisAdapterScan

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

/-- Width-generic evaluation of the verifier request size, shared with Pool. -/
theorem verifier_request_size :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok 320#usize := by
  rw [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES]
  have hm : (3#usize * 32#usize : Result Usize) = .ok 96#usize := by
    change UScalar.mul _ _ = _
    unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
    have hb := UScalar.hBounds (96#usize)
    simp only [UScalar.ofNat_val] at hb ⊢
    simp [Result.ofOption, hb]
  rw [hm]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide)]
  simp only [bind_ok, AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES]
  exact AspisRefine.Parser.usize_add_result _ _ _ (by decide)

/-- Entire off-length request domain agrees: neither decoder reads a prefix. -/
theorem request_off_length (b : Slice U8) (h : Slice.len b ≠ 320#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
    mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b) := by
  rw [AspisRefine.Pool.request_wrong_length b h]
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
  rw [verifier_request_size]
  simp only [bind_ok]
  rw [ite_eq_left (by simpa using h)]
  rfl

#print axioms verifier_request_size
#print axioms request_off_length
end AspisRefine.Payment.Codecs
