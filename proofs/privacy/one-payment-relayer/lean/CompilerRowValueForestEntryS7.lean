import ValueEntries

/-! Actual successful compiler tails, without an Option.and_then law.
These lemmas extract the forest invocation only; no fee arithmetic is inferred. -/
noncomputable section
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem transfer_forest_returnS7 (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    w ctx s c
    (h : pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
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
  obtain ⟨fee_sum, _, h⟩ := bind_returns _ _ _ h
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
    · exact ⟨_,_,h⟩

#print axioms transfer_forest_returnS7

theorem withdrawal_forest_returnS7 (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    w ctx s c
    (h : pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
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
  obtain ⟨fee_sum, _, h⟩ := bind_returns _ _ _ h
  simp only [value_limit_eq, bind_tc_eq, lift, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hchg
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · simp only [Result.ok.injEq, reduceCtorEq] at h
    · exact ⟨_,_,h⟩

#print axioms withdrawal_forest_returnS7

end I1
