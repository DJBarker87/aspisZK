import CompilerRowValueLanes22
noncomputable section
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem value_lt30_of_not_ge (x : U32) (h : ¬ x ≥ 1073741824#u32) : x.val<1073741824 := by
  have hx : ¬ 1073741824 ≤ x.val := by simpa [UScalar.le_equiv] using h
  omega

theorem common_input_value_lt30 pool domain seq anchor nf asset input ctx
    (h : pair_trace.validate_common pool domain seq anchor nf asset input ctx = ok (.Ok ())) :
    input.value.val<1073741824 := by
  unfold pair_trace.validate_common at h
  simp only [bind_tc_eq, lift, bind_ok, value_limit_eq] at h
  obtain ⟨b0, _, h⟩ := bind_returns _ _ _ h
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b1, _, h⟩ := bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b2, _, h⟩ := bind_returns _ _ _ h
  cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b3, _, h⟩ := bind_returns _ _ _ h
  cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b4, _, h⟩ := bind_returns _ _ _ h
  cases b4 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b5, _, h⟩ := bind_returns _ _ _ h
  cases b5 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b6, _, h⟩ := bind_returns _ _ _ h
  cases b6 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨it, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨⟨b7, unit⟩, _, h⟩ := bind_returns _ _ _ h
  change (if b7 then _ else _) =
    (ok (core.result.Result.Ok ()) : Result (core.result.Result Unit pair_trace.PoolV1PairTraceErrorV1)) at h
  cases b7 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  apply value_lt30_of_not_ge
  assumption

theorem transfer_value_lt30_22 (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    w ctx s c
    (h : pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    w.input.pair.value.val<1073741824 ∧ w.recipient.value.val<1073741824 ∧ w.change.value.val<1073741824 := by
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
  have hi := common_input_value_lt30 _ _ _ _ _ _ _ _ hr4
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
  exact ⟨hi,value_lt30_of_not_ge _ hrec,value_lt30_of_not_ge _ hchg⟩

private theorem withdrawal_amount_lt30_22 (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (h : payment_relation.validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ())) :
    p.amount.val<1073741824 := by
  unfold payment_relation.validate_pool_v1_withdrawal_public_v1 at h
  obtain ⟨cp, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := bind_returns _ _ _ h
  cases r <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  -- The relayer pin inserts `validate_fee` between the common check and the amount check.
  obtain ⟨r1, _, h⟩ := bind_returns _ _ _ h
  cases r1 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  simp only [value_limit_eq, bind_tc_eq, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  apply value_lt30_of_not_ge
  assumption

theorem withdrawal_value_lt30_22 (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    w ctx s c
    (h : pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    w.input.pair.value.val<1073741824 ∧ p.amount.val<1073741824 ∧ w.change.value.val<1073741824 := by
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
  have hi := common_input_value_lt30 _ _ _ _ _ _ _ _ hr4
  obtain ⟨b0, _, h⟩ := bind_returns _ _ _ h
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b1, _, h⟩ := bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨fee_sum, _, h⟩ := bind_returns _ _ _ h
  simp only [value_limit_eq, bind_tc_eq, lift, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hchg
  have hp : p.amount.val<1073741824 := by
    cases r2 with
    | Ok u =>
      cases u
      have hv := withdrawal_amount_lt30_22 _ hr2
      exact hv
    | Err e =>
      simp only [core.result.Result.map_err] at hr3
      obtain ⟨mapped, _, he⟩ := bind_returns _ _ _ hr3
      simp only [Result.ok.injEq, reduceCtorEq] at he
  exact ⟨hi,hp,value_lt30_of_not_ge _ hchg⟩

#print axioms common_input_value_lt30
#print axioms transfer_value_lt30_22
#print axioms withdrawal_value_lt30_22
end I1
