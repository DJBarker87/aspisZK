import ValueGuards
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private theorem withdrawal_amount_return p
    (h : payment_relation.validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ())) :
    CanonM p.amount := by
  unfold payment_relation.validate_pool_v1_withdrawal_public_v1 at h
  obtain ⟨cp, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := bind_returns _ _ _ h
  cases r <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨fee, _, h⟩ := bind_returns _ _ _ h
  cases fee <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  simp only [value_limit_eq, bind_tc_eq, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  apply value_below_limit
  assumption

theorem transfer_value_bounds : TransferValueBounds := by
  intro platform p w ctx s c h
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
  exact ⟨hi, value_below_limit _ hrec, value_below_limit _ hchg⟩

theorem withdrawal_value_bounds : WithdrawalValueBounds := by
  intro platform p w ctx s c h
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
  have hp : CanonM p.amount := by
    cases r2 with
    | Ok u =>
      cases u
      have hv := withdrawal_amount_return _ hr2
      exact hv
    | Err e =>
      simp only [core.result.Result.map_err] at hr3
      obtain ⟨mapped, _, he⟩ := bind_returns _ _ _ hr3
      simp only [Result.ok.injEq, reduceCtorEq] at he
  exact ⟨hi, hp, value_below_limit _ hchg⟩

#print axioms transfer_value_bounds
#print axioms withdrawal_value_bounds
end I1
