import CompilerRowFacts28
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem facts_transfer28 (std : StdRangeInclusiveContains) (mapRow : StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32)
    (andThen : I1.StdFeeAndThenTransfer22) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ anchor, compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change
      { anchor := p.anchor_root, nullifier := p.nullifier, recipient_commitment := some p.recipient_commitment,
        change_commitment := p.change_commitment, asset := p.asset_id } anchor s = ok (.Ok c) ∧
      CompilerFacts28 c true p.asset_id p.fee_amount := by
  obtain ⟨anchor, hf, hspend⟩ := transfer_entry28 p w ctx s c h
  refine ⟨anchor, hf, ?_⟩
  obtain ⟨records, hnew, hs⟩ := compile_storage _ _ _ _ _ _ _ c hf
  have hvar := compile_variant12 _ _ _ _ _ _ _ c hf
  have flag := copy_records_flag12 _ _ _ _ _ _ records hnew
  have hasset := copy_records_asset28 _ _ _ _ _ _ records hnew
  have flag' : records.p.transfer = true := by rw [flag]; rfl
  have var : c.trace.variant = (if true then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
      else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) := by rw [hvar]; rfl
  obtain ⟨tr', hv', hocc⟩ := compile_occ27 mapRow platform _ _ _ _ _ _ _ c hf rfl hspend
  have e : tr' = true := variant_inj28 _ _ (hv'.symm.trans var)
  subst e
  have sched := sched_bank_of_storage26 std platform c records.w records.p hs
  have asset := asset_bank_of_storage26 std platform c records.w records.p hs
  rw [flag'] at sched asset
  rw [hasset] at asset
  exact ⟨var, node_zero_rows_transfer25 platform p w ctx s c h, sched, path_bank_transfer26 platform p w ctx s c h,
    value_rows_transfer22 optU32 andThen platform p w ctx s c h, value_range_rows_transfer22 optU32 platform p w ctx s c h, hocc, asset⟩

#print axioms facts_transfer28

theorem facts_withdrawal28 (std : StdRangeInclusiveContains) (mapRow : StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32)
    (andThen : I1.StdFeeAndThenWithdrawal22) (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ anchor, compile_forest_from_copies w.input p.amount none w.change
      { anchor := p.anchor_root, nullifier := p.nullifier, recipient_commitment := none,
        change_commitment := p.change_commitment, asset := p.asset_id } anchor s = ok (.Ok c) ∧
      CompilerFacts28 c false p.asset_id p.fee_amount := by
  obtain ⟨anchor, hf, hspend⟩ := withdrawal_entry28 p w ctx s c h
  refine ⟨anchor, hf, ?_⟩
  obtain ⟨records, hnew, hs⟩ := compile_storage _ _ _ _ _ _ _ c hf
  have hvar := compile_variant12 _ _ _ _ _ _ _ c hf
  have flag := copy_records_flag12 _ _ _ _ _ _ records hnew
  have hasset := copy_records_asset28 _ _ _ _ _ _ records hnew
  have flag' : records.p.transfer = false := by rw [flag]; rfl
  have var : c.trace.variant = (if false then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
      else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) := by rw [hvar]; rfl
  obtain ⟨tr', hv', hocc⟩ := compile_occ27 mapRow platform _ _ _ _ _ _ _ c hf rfl hspend
  have e : tr' = false := variant_inj28 _ _ (hv'.symm.trans var)
  subst e
  have sched := sched_bank_of_storage26 std platform c records.w records.p hs
  have asset := asset_bank_of_storage26 std platform c records.w records.p hs
  rw [flag'] at sched asset
  rw [hasset] at asset
  exact ⟨var, node_zero_rows_withdrawal25 platform p w ctx s c h, sched, path_bank_withdrawal26 platform p w ctx s c h,
    value_rows_withdrawal22 optU32 andThen platform p w ctx s c h, value_range_rows_withdrawal22 optU32 platform p w ctx s c h, hocc, asset⟩

#print axioms facts_withdrawal28
end I2
