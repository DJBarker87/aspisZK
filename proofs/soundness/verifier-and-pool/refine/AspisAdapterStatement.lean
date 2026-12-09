import AspisAdapterEmit
import AspisPayoutModel

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_terminal
open aspis_statement.pool_v1.pair_forest_semantic_terminal

abbrev Address := Array U8 32#usize

/-- Existing payout-model carrier; transfer has no public amount or destination. -/
def paymentPayout : PoolV1PairForestTerminalPaymentV1 → AspisPayout.Statement Address
  | .PrivateTransfer p => ⟨p.pool,p.deployment_domain,none,0⟩
  | .Withdrawal p => ⟨p.pool,p.deployment_domain,some p.destination_token_account,p.amount.val⟩

def statementPayout : PoolV1PairForestTerminalStatementV1 → AspisPayout.Statement Address
  | .PrivateTransfer _ p => paymentPayout (.PrivateTransfer p)
  | .Withdrawal _ p => paymentPayout (.Withdrawal p)

/-- The actual semantic_public argument, independently of the R-BIND model. -/
def semanticPayout : r0.Public → AspisPayout.Statement Address
  | .Transfer p _ => paymentPayout (.PrivateTransfer p)
  | .Withdrawal p _ => paymentPayout (.Withdrawal p)

/-- Concrete stmtOf for the decoded emitted request. -/
def requestStatement (request : PoolV1PairForestTerminalRequestV1) : AspisPayout.Statement Address :=
  paymentPayout request.public

def authenticatedCommon (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (c : PoolV1PairVerifiedAfterstateV1) : PoolV1PairForestTerminalCommonV1 := {
  master_account := a.master_account, checkpoint_account := a.checkpoint_account,
  selected_lane_account := a.selected_lane_account, output_lane := a.selected_lane.lane_id,
  checkpoint_sequence := a.checkpoint.checkpoint_sequence,
  historical_global_anchor := a.checkpoint.global_root,
  lane_transition := ⟨a.live_snapshot,c⟩ }

def reconstructedStatement (request : PoolV1PairForestTerminalRequestV1)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts) (c : PoolV1PairVerifiedAfterstateV1) :
    PoolV1PairForestTerminalStatementV1 :=
  match request.public with
  | .PrivateTransfer p => .PrivateTransfer (authenticatedCommon a c) p
  | .Withdrawal p => .Withdrawal (authenticatedCommon a c) p

theorem asq8_common_refines (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (c : PoolV1PairVerifiedAfterstateV1) :
    r1_pool_adapter.asq8_common a c = .ok (authenticatedCommon a c) := rfl

theorem transfer_statement_box_success (common : PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.transfer_statement_box common p = .ok (.Ok s)) :
    s = .PrivateTransfer common p := by
  unfold r1_pool_adapter.transfer_statement_box at h
  obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      r1_pool_adapter.transfer_statement_box.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once] at h
  | Ok u =>
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    exact (core.result.Result.Ok.inj (Result.ok_injective h)).symm

theorem withdrawal_statement_box_success (common : PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.withdrawal_statement_box common p = .ok (.Ok s)) :
    s = .Withdrawal common p := by
  unfold r1_pool_adapter.withdrawal_statement_box at h
  obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      r1_pool_adapter.withdrawal_statement_box.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once] at h
  | Ok u =>
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    exact (core.result.Result.Ok.inj (Result.ok_injective h)).symm

theorem reconstruct_asq8_statement_success (request : PoolV1PairForestTerminalRequestV1)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts) (c : PoolV1PairVerifiedAfterstateV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.reconstruct_asq8_statement request a c = .ok (.Ok s)) :
    s = reconstructedStatement request a c := by
  unfold r1_pool_adapter.reconstruct_asq8_statement at h
  simp only [lift,bind_ok] at h
  cases hopt : U64.checked_add a.live_snapshot.next_pair_index 1#u64 with
  | none =>
    simp only [hopt,bind_ok] at h
    have he := Result.ok_injective h; cases he
  | some next =>
    simp only [hopt,bind_ok] at h
    cases hne : (next != c.next_pair_index) with
    | true =>
      simp [hne] at h
    | false =>
      simp only [hne,Bool.false_eq_true,ite_false] at h
      cases hp : request.public with
      | PrivateTransfer p =>
        simp only [hp,bind_ok] at h
        obtain ⟨ne,_,h⟩ := bind_ok_inv _ _ _ h
        split at h
        · have he := Result.ok_injective h; cases he
        · rw [asq8_common_refines] at h
          simp only [bind_ok] at h
          simpa only [reconstructedStatement,hp] using transfer_statement_box_success _ p s h
      | Withdrawal p =>
        simp only [hp,bind_ok] at h
        obtain ⟨ne,_,h⟩ := bind_ok_inv _ _ _ h
        split at h
        · have he := Result.ok_injective h; cases he
        · rw [asq8_common_refines] at h
          simp only [bind_ok] at h
          simpa only [reconstructedStatement,hp] using withdrawal_statement_box_success _ p s h

theorem reconstructed_payout (request : PoolV1PairForestTerminalRequestV1)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts) (c : PoolV1PairVerifiedAfterstateV1) :
    statementPayout (reconstructedStatement request a c) = requestStatement request := by
  cases hp : request.public <;> simp [reconstructedStatement,hp,statementPayout,requestStatement]

theorem semantic_public_payout (s : PoolV1PairForestTerminalStatementV1) :
    (do let p ← PoolV1PairForestTerminalStatementV1.semantic_public s
        Result.ok (semanticPayout p)) = .ok (statementPayout s) := by
  cases s <;> simp [PoolV1PairForestTerminalStatementV1.semantic_public,semanticPayout,statementPayout]

#print axioms asq8_common_refines
#print axioms transfer_statement_box_success
#print axioms withdrawal_statement_box_success
#print axioms reconstruct_asq8_statement_success
#print axioms reconstructed_payout
#print axioms semantic_public_payout
end AspisRefine.Adapter
