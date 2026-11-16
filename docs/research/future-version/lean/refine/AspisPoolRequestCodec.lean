import AspisPoolRequestDomain
import contracts.CoreArraySliceOps_poolSliceArrayNe

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.payment_relation

/-- The actual inner encoder called by the request encoder. -/
def encodePayment : PoolV1PairForestTerminalPaymentV1 →
    Result (core.result.Result (Array U8 216#usize) PoolV1PaymentStatementFormatError)
  | .PrivateTransfer p => encode_pool_v1_private_transfer_public_v1 p
  | .Withdrawal p => encode_pool_v1_withdrawal_public_v1 p

private theorem false_result (f : Result Bool) (x : Bool)
    (hf : f = .ok x) (hx : ¬ x = true) : f = .ok false := by
  cases x <;> simp_all

/-- Successful encoding has passed all three binding comparisons and called
its own payment encoder successfully. These are conclusions of the source,
not separate canonicality or codec-correctness assumptions. -/
theorem request_encode_calls (r : PoolV1PairForestTerminalRequestV1)
    (b : Array U8 320#usize)
    (h : encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_profile
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_release
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.pool_program
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    ∃ payment, encodePayment r.public = .ok (.Ok payment) := by
  unfold encode_pool_v1_pair_forest_terminal_request_v1 at h
  obtain ⟨b0, h0, h⟩ := bind_ok_inv _ _ _ h
  cases b0 with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨b1, h1, h⟩ := bind_ok_inv _ _ _ h
    cases b1 with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨b2, h2, h⟩ := bind_ok_inv _ _ _ h
      cases b2 with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        refine ⟨h0,h1,h2,?_⟩
        cases hr : r.public with
        | PrivateTransfer pub =>
          rw [hr] at h
          dsimp only at h
          rw [Aeneas.Std.bind_assoc] at h
          obtain ⟨paymentResult, hp, h⟩ := bind_ok_inv (encode_pool_v1_private_transfer_public_v1 pub) _ _ h
          cases paymentResult with
          | Ok payment => exact ⟨payment, by simpa only [hr,encodePayment] using hp⟩
          | Err error =>
            simp [bind_ok, core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
              PoolV1PairForestTerminalFormatErrorV1.Payment.constructor] at h
        | Withdrawal pub =>
          rw [hr] at h
          dsimp only at h
          rw [Aeneas.Std.bind_assoc] at h
          obtain ⟨paymentResult, hp, h⟩ := bind_ok_inv (encode_pool_v1_withdrawal_public_v1 pub) _ _ h
          cases paymentResult with
          | Ok payment => exact ⟨payment, by simpa only [hr,encodePayment] using hp⟩
          | Err error =>
            simp [bind_ok, core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
              PoolV1PairForestTerminalFormatErrorV1.Payment.constructor] at h

def paymentTag : PoolV1PairForestTerminalPaymentV1 → U8
  | .PrivateTransfer _ => 1#u8
  | .Withdrawal _ => 2#u8

/-- Literal envelope layout; the payment is left symbolic. -/
def requestWire (r : PoolV1PairForestTerminalRequestV1) (payment : Array U8 216#usize) :
    Array U8 320#usize :=
  Array.from ([65#u8, 83#u8, 81#u8, 56#u8, 1#u8, paymentTag r.public, 1#u8, 0#u8] ++
    r.verifier_profile.val ++ r.verifier_release.val ++ r.pool_program.val ++ payment.val)
    (by have := r.verifier_profile.property
        have := r.verifier_release.property
        have := r.pool_program.property
        have := payment.property
        simp_all)

#print axioms request_encode_calls
end AspisRefine.Pool
