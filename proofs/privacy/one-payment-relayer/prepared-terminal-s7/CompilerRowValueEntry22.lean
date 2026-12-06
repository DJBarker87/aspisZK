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

/-- DRAFT std row (new, not adopted): at the reached `Option U32` instantiation the emitted native
equality returns the decision of equality.  Satisfying model: `fun a b => ok (decide (a = b))`
(see `stdOptionEqU32_model`).  Argument-determined: no environment is read. -/
def StdOptionEqU32 : Prop :=
  ∀ a b : Option U32, core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 a b=ok (decide (a=b))

theorem stdOptionEqU32_model : ∃ f : Option U32 → Option U32 → Result Bool, ∀ a b, f a b=ok (decide (a=b)) :=
  ⟨fun a b => ok (decide (a=b)),fun _ _ => rfl⟩

theorem option_ne_false (std : StdOptionEqU32) (a b : Option U32)
    (h : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) a b=ok false) :
    a=b := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption] at h
  rw [std a b] at h
  simpa using h


/-- Added, unproved source-law premises for precisely the reached fee closures. -/
def StdFeeAndThenTransfer22 : Prop :=
  ∀ (o : Option U32) (p : payment_relation.PoolV1PrivateTransferPublicV1),
    core.option.Option.and_then
      pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32
      o p = ok (o.bind (fun ab => U32.checked_add ab p.fee_amount))

def StdFeeAndThenWithdrawal22 : Prop :=
  ∀ (o : Option U32) (p : payment_relation.PoolV1WithdrawalPublicV1),
    core.option.Option.and_then
      pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32
      o p = ok (o.bind (fun ab => U32.checked_add ab p.fee_amount))

theorem transfer_value_conservation22 (std : StdOptionEqU32) (andThen : StdFeeAndThenTransfer22) (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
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
  simp only [value_limit_eq, bind_tc_eq, lift, bind_ok] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hrec
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  rename_i hchg
  obtain ⟨o1,ho1,h⟩ := bind_returns _ _ _ h
  obtain ⟨b2,hb2,h⟩ := bind_returns _ _ _ h
  cases b2
  · simp only [Bool.false_eq_true,↓reduceIte] at h
    have heq := option_ne_false std _ _ hb2
    rw [andThen] at ho1
    rw [← Result.ok_injective ho1] at heq
    have hs := CheckedFeeSumS7Core.checked_sum3 w.recipient.value w.change.value p.fee_amount w.input.pair.value heq
    exact ⟨hi,value_below_limit _ hrec,value_below_limit _ hchg,hs,_,_,h⟩
  · simp [reduceCtorEq] at h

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

theorem withdrawal_value_conservation22 (std : StdOptionEqU32) (andThen : StdFeeAndThenWithdrawal22) (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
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
  obtain ⟨o1,ho1,h⟩ := bind_returns _ _ _ h
  obtain ⟨b2,hb2,h⟩ := bind_returns _ _ _ h
  cases b2
  · simp only [Bool.false_eq_true,↓reduceIte] at h
    have heq := option_ne_false std _ _ hb2
    rw [andThen] at ho1
    rw [← Result.ok_injective ho1] at heq
    have hs := CheckedFeeSumS7Core.checked_sum3 p.amount w.change.value p.fee_amount w.input.pair.value heq
    exact ⟨hi,hp,value_below_limit _ hchg,hs,_,_,h⟩
  · simp [reduceCtorEq] at h

#print axioms transfer_value_conservation22
#print axioms withdrawal_value_conservation22
end I1
