import EntryComposition
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem transfer_to_compile_copies
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (c : Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ anchor, compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change
      { anchor := p.anchor_root, nullifier := p.nullifier,
        recipient_commitment := some p.recipient_commitment,
        change_commitment := p.change_commitment, asset := p.asset_id } anchor s = ok (.Ok c) := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨r0, _, h⟩ := bind_returns _ _ _ h
  cases r0 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r1, _, h⟩ := bind_returns _ _ _ h
  cases r1 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r2, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r3, _, h⟩ := bind_returns _ _ _ h
  cases r3 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨temp, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r4, _, h⟩ := bind_returns _ _ _ h
  cases r4 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b0, _, h⟩ := bind_returns _ _ _ h
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b1, _, h⟩ := bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨fee_sum, _, h⟩ := bind_returns _ _ _ h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨lim, _, h⟩ := bind_returns _ _ _ h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · simp only [Result.ok.injEq, reduceCtorEq] at h
    · exact ⟨_, h⟩

theorem withdrawal_to_compile_copies
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (c : Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ anchor, compile_forest_from_copies w.input p.amount none w.change
      { anchor := p.anchor_root, nullifier := p.nullifier,
        recipient_commitment := none,
        change_commitment := p.change_commitment, asset := p.asset_id } anchor s = ok (.Ok c) := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r0, _, h⟩ := bind_returns _ _ _ h
  cases r0 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r1, _, h⟩ := bind_returns _ _ _ h
  cases r1 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨r2, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r3, _, h⟩ := bind_returns _ _ _ h
  cases r3 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨temp, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨r4, _, h⟩ := bind_returns _ _ _ h
  cases r4 <;> simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b0, _, h⟩ := bind_returns _ _ _ h
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨b1, _, h⟩ := bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨fee_sum, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨lim, _, h⟩ := bind_returns _ _ _ h
  split at h <;> try simp only [Result.ok.injEq, reduceCtorEq] at h
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · simp only [Result.ok.injEq, reduceCtorEq] at h
    · exact ⟨_, h⟩

theorem entry_composition : EntryComposition := by
  intro transferBounds withdrawalBounds recordsClosed flatClosed columnsClosed platform
  constructor
  · intro p w ctx s c h
    have hs := transfer_return_bounds platform _ _ _ _ _ h
    have hv := transferBounds platform _ _ _ _ _ h
    obtain ⟨anchor, hc⟩ := transfer_to_compile_copies p w ctx s c h
    exact compile_copies_return recordsClosed flatClosed columnsClosed platform
      _ _ _ _ _ _ _ _ hs hv.1 hv.2.1 hv.2.2 hc
  · intro p w ctx s c h
    have hs := withdrawal_return_bounds platform _ _ _ _ _ h
    have hv := withdrawalBounds platform _ _ _ _ _ h
    obtain ⟨anchor, hc⟩ := withdrawal_to_compile_copies p w ctx s c h
    exact compile_copies_return recordsClosed flatClosed columnsClosed platform
      _ _ _ _ _ _ _ _ hs hv.1 hv.2.1 hv.2.2 hc

theorem i1_target : I1Target :=
  entry_composition transfer_value_bounds withdrawal_value_bounds records_closed flat_closed columns_closed

#print axioms entry_composition
#print axioms i1_target
end I1
