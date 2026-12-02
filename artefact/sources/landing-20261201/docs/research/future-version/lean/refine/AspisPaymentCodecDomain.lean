import AspisPaymentCodecTypes
import AspisPoolRequestDomain
import AspisAdapterScan

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

private theorem mul_result (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

/-- Width-generic evaluation of the verifier request size, shared with Pool. -/
theorem verifier_request_size :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok 388#usize := by
  rw [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES]
  rw [mul_result 3#usize 32#usize 96#usize (by decide)]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide)]
  simp only [bind_ok, AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES]
  exact AspisRefine.Parser.usize_add_result _ _ _ (by decide)

/-- Entire off-length request domain agrees: neither decoder reads a prefix. -/
theorem request_off_length (b : Slice U8) (h : Slice.len b ≠ 388#usize) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
    mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b) := by
  rw [AspisRefine.Pool.request_wrong_length b h]
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
  rw [verifier_request_size]
  simp only [bind_ok]
  rw [ite_eq_left (by simpa using h)]
  simp [mapDecoded,poolPoolV1PairForestTerminalFormatErrorV1]

#print axioms verifier_request_size
#print axioms request_off_length
end AspisRefine.Payment.Codecs
