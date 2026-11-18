import AspisStateRawSpendCommitted13
import AspisStateRawReturnJoin12

noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open aspis_statement.pool_v1.pair_forest_terminal
open RawDesign1 RawNullifier12
theorem result_transfer13 (common : PoolV1PairForestTerminalCommonV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (result : PoolV1PairForestTerminalResultV1)
    (h : validate_pool_v1_pair_forest_terminal_result_against_statement_v1 (.PrivateTransfer common pub) result = .ok (.Ok ())) :
    result.nullifier = pub.nullifier := by
  unfold validate_pool_v1_pair_forest_terminal_result_against_statement_v1 at h
  pool_try
  pool_try
  simp only [PoolV1PairForestTerminalStatementV1.common,
    PoolV1PairForestTerminalStatementV1.transition_kind,
    PoolV1PairForestTerminalStatementV1.nullifier,bind_ok] at h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true,ite_false] at h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true,ite_false] at h
        split at h
        · simp at h
        · obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
          cases b with
          | true => simp at h
          | false => exact digest_eq12 _ _ hb

/-- Actual result validation selects the request nullifier in either variant. -/
theorem checked_spend_nullifier13 (common : PoolV1PairForestTerminalCommonV1)
    (payment : PoolV1PairForestTerminalPaymentV1) (statement : PoolV1PairForestTerminalStatementV1)
    (result : PoolV1PairForestTerminalResultV1) (nf : Nullifier1)
    (hs : terminalStatement common payment = .ok statement)
    (hn : payment.nullifier = .ok nf)
    (checked : validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement result = .ok (.Ok ())) :
    result.nullifier = nf := by
  cases payment with
  | PrivateTransfer pub =>
    have st : statement = .PrivateTransfer common pub := by
      exact (Result.ok_injective hs).symm
    rw [st] at checked
    exact (result_transfer13 common pub result checked).trans (Result.ok_injective hn)
  | Withdrawal pub =>
    have st : statement = .Withdrawal common pub := by
      exact (Result.ok_injective hs).symm
    rw [st] at checked
    exact (result_request12 common pub result checked).trans (Result.ok_injective hn)

#check @result_transfer13
#check @checked_spend_nullifier13
#print axioms result_transfer13
#print axioms checked_spend_nullifier13
end AspisRefine.State.RawSpend13
end
