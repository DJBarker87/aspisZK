import CompilerRowValueForest22
import ValueEntries
import CheckedFeeSumS7Core
noncomputable section
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem transfer_value_conservation22 (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    w ctx s c
    (h : pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    CanonM w.input.pair.value ∧ CanonM w.recipient.value ∧ CanonM w.change.value ∧
    w.recipient.value.val+w.change.value.val+p.fee_amount.val=w.input.pair.value.val ∧
    ∃ pub anchor, pair_forest_trace.compile_forest_from_copies w.input w.recipient.value (some w.recipient)
      w.change pub anchor s=ok (.Ok c) := by
  unfold pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨r0, hr0, h⟩ := bind_returns _ _ _ h
  cases r0 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r1, hr1, h⟩ := bind_returns _ _ _ h
  cases r1 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r2, hr2, h⟩ := bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_returns _ _ _ h
  cases r3 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨temp, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r4, hr4, h⟩ := bind_returns _ _ _ h
  cases r4 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  have hi := common_input_value_return _ _ _ _ _ _ _ _ hr4
  obtain ⟨b0, _, h⟩ := bind_returns _ _ _ h
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b1, _, h⟩ := bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨fee_sum, hfee, h⟩ := bind_returns _ _ _ h
  simp only [value_limit_eq, bind_tc_eq, lift, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hrec
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hchg
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · simp only [Result.ok.injEq, reduceCtorEq] at h
    · rename_i hne
      have htot : total = w.input.pair.value := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
      subst htot
      have heq : (U32.checked_add w.recipient.value w.change.value).bind
          (fun ab => U32.checked_add ab p.fee_amount) = some w.input.pair.value := by
        cases ho : U32.checked_add w.recipient.value w.change.value with
        | none => rw [ho] at hfee; cases Result.ok_injective hfee
        | some s => rw [ho] at hfee; simpa [Option.bind] using Result.ok_injective hfee
      have hs := CheckedFeeSumS7Core.checked_sum3 w.recipient.value w.change.value p.fee_amount w.input.pair.value heq
      exact ⟨hi,value_below_limit _ hrec,value_below_limit _ hchg,hs,_,_,h⟩

private theorem withdrawal_amount_return22 (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (h : payment_relation.validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ())) :
    CanonM p.amount := by
  unfold payment_relation.validate_pool_v1_withdrawal_public_v1 at h
  obtain ⟨cp, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := bind_returns _ _ _ h
  cases r <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨rf, hrf, h⟩ := bind_returns _ _ _ h
  cases rf <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  simp only [value_limit_eq, bind_tc_eq, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  apply value_below_limit
  assumption

theorem withdrawal_value_conservation22 (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    w ctx s c
    (h : pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    CanonM w.input.pair.value ∧ CanonM p.amount ∧ CanonM w.change.value ∧
    p.amount.val+w.change.value.val+p.fee_amount.val=w.input.pair.value.val ∧
    ∃ pub anchor, pair_forest_trace.compile_forest_from_copies w.input p.amount none
      w.change pub anchor s=ok (.Ok c) := by
  unfold pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r0, hr0, h⟩ := bind_returns _ _ _ h
  cases r0 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r1, hr1, h⟩ := bind_returns _ _ _ h
  cases r1 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r2, hr2, h⟩ := bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_returns _ _ _ h
  cases r3 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨temp, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r4, hr4, h⟩ := bind_returns _ _ _ h
  cases r4 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  have hi := common_input_value_return _ _ _ _ _ _ _ _ hr4
  obtain ⟨b0, _, h⟩ := bind_returns _ _ _ h
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b1, _, h⟩ := bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨fee_sum, hfee, h⟩ := bind_returns _ _ _ h
  simp only [value_limit_eq, bind_tc_eq, lift, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hchg
  have hp : CanonM p.amount := by
    cases r2 with
    | Ok u =>
      cases u
      have hv := withdrawal_amount_return22 _ hr2
      exact hv
    | Err e =>
      simp only [core.result.Result.map_err] at hr3
      obtain ⟨mapped, _, he⟩ := bind_returns _ _ _ hr3
      simp only [Result.ok.injEq, reduceCtorEq] at he
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · simp only [Result.ok.injEq, reduceCtorEq] at h
    · rename_i hne
      have htot : total = w.input.pair.value := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
      subst htot
      have heq : (U32.checked_add p.amount w.change.value).bind
          (fun ab => U32.checked_add ab p.fee_amount) = some w.input.pair.value := by
        cases ho : U32.checked_add p.amount w.change.value with
        | none => rw [ho] at hfee; cases Result.ok_injective hfee
        | some s => rw [ho] at hfee; simpa [Option.bind] using Result.ok_injective hfee
      have hs := CheckedFeeSumS7Core.checked_sum3 p.amount w.change.value p.fee_amount w.input.pair.value heq
      exact ⟨hi,hp,value_below_limit _ hchg,hs,_,_,h⟩

#print axioms transfer_value_conservation22
#print axioms withdrawal_value_conservation22
end I1
