import AspisPoolSourceSteps
import AspisRefineEnvPool

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

private theorem usize_add_result (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = .ok z := by
  change UScalar.add x y = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

private theorem usize_mul_result (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

/-- Exact fixed wire size, without a PlatformWord64 premise. -/
theorem request_bytes : POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES = .ok 320#usize := by
  rw [POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES]
  rw [usize_mul_result 3#usize 32#usize 96#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 8#usize 96#usize 104#usize (by decide)]
  simp only [bind_ok, aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES]
  exact usize_add_result 104#usize 216#usize 320#usize (by decide)

/-- Entire off-length slice domain: clean format rejection, no prefix read. -/
theorem request_wrong_length (bytes : Slice U8)
    (hlen : Slice.len bytes ≠ 320#usize) :
    decode_pool_v1_pair_forest_terminal_request_v1 bytes =
      .ok (.Err PoolV1PairForestTerminalFormatErrorV1.WrongLength) := by
  unfold decode_pool_v1_pair_forest_terminal_request_v1
  rw [request_bytes]
  simp only [bind_ok]
  rw [ite_eq_left (by simpa using hlen)]

/-- Payout observation of the full emitted request. Transfer has canonical
zero public amount and no payout destination in the public statement. -/
def requestPayout (r : PoolV1PairForestTerminalRequestV1) :
    AspisPayout.Request (Array U8 32#usize) :=
  match r.public with
  | .PrivateTransfer p => ⟨p.pool, p.deployment_domain, Array.repeat 32#usize 0#u8, 0, false⟩
  | .Withdrawal p => ⟨p.pool, p.deployment_domain, p.destination_token_account, p.amount.val, true⟩

#print axioms request_bytes
#print axioms request_wrong_length
end AspisRefine.Pool
