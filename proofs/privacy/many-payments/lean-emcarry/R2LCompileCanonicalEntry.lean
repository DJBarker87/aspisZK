import R2LCompileCanonicalWitness
import CompilerRowBindEntry32b

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Success of the actual transfer compiler forces its first exact witness
check to pass. No later check, allocation or trace fact is assumed here. -/
theorem transfer_witness_canonical (platform : I1.PlatformWord64)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    WitnessCanonical w.input (some w.recipient) w.change s p.asset_id := by
  by_contra hc
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  rw [witness_canonical_spec platform] at h
  simp only [hc, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok] at h
  have he := Result.ok_injective h
  cases he

theorem withdrawal_witness_canonical (platform : I1.PlatformWord64)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    WitnessCanonical w.input none w.change s p.asset_id := by
  by_contra hc
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  rw [witness_canonical_spec platform] at h
  simp only [hc, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok] at h
  have he := Result.ok_injective h
  cases he

theorem transfer_validate_fee
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ()) := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
  rcases cf with _ | residual
  · obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases cf1 with val | residual
    · obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
      rcases cf2 with _ | residual
      · cases r2 with
        | Err e =>
          simp only [core.result.Result.map_err, P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairTraceErrorV1,
            bind_ok] at hr3
          obtain ⟨_, _, hr3⟩ := I1.bind_returns _ _ _ hr3
          have he := Result.ok_injective hr3
          subst r3
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          cases Result.ok_injective hcf2
        | Ok u =>
          unfold payment_relation.validate_pool_v1_private_transfer_public_v1 at hr2
          obtain ⟨cpv, _, hr2⟩ := I1.bind_returns _ _ _ hr2
          obtain ⟨rc, _, hr2⟩ := I1.bind_returns _ _ _ hr2
          obtain ⟨cfc, _, hr2⟩ := I1.bind_returns _ _ _ hr2
          rcases cfc with _ | residual
          · obtain ⟨rf, hrf, hr2⟩ := I1.bind_returns _ _ _ hr2
            obtain ⟨cff, hcff, hr2⟩ := I1.bind_returns _ _ _ hr2
            rcases cff with _ | residual
            · cases rf with
              | Ok _ => exact hrf
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcff
                cases Result.ok_injective hcff
            · rcases residual with x | e
              · cases x
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok] at hr2
              cases Result.ok_injective hr2
          · rcases residual with x | e
            · cases x
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok] at hr2
            cases Result.ok_injective hr2
      · rcases residual with x | e
        · cases x
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at h
        cases Result.ok_injective h
    · rcases residual with x | e
      · cases x
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at h
      cases Result.ok_injective h
  · rcases residual with x | e
    · cases x
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at h
    cases Result.ok_injective h

theorem withdrawal_validate_fee
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = ok (.Ok ()) := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
  rcases cf with _ | residual
  · obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases cf1 with val | residual
    · obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
      rcases cf2 with _ | residual
      · cases r2 with
        | Err e =>
          simp only [core.result.Result.map_err, P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairTraceErrorV1,
            bind_ok] at hr3
          obtain ⟨_, _, hr3⟩ := I1.bind_returns _ _ _ hr3
          have he := Result.ok_injective hr3
          subst r3
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          cases Result.ok_injective hcf2
        | Ok u =>
          unfold payment_relation.validate_pool_v1_withdrawal_public_v1 at hr2
          obtain ⟨cpv, _, hr2⟩ := I1.bind_returns _ _ _ hr2
          obtain ⟨rc, _, hr2⟩ := I1.bind_returns _ _ _ hr2
          obtain ⟨cfc, _, hr2⟩ := I1.bind_returns _ _ _ hr2
          rcases cfc with _ | residual
          · obtain ⟨rf, hrf, hr2⟩ := I1.bind_returns _ _ _ hr2
            obtain ⟨cff, hcff, hr2⟩ := I1.bind_returns _ _ _ hr2
            rcases cff with _ | residual
            · cases rf with
              | Ok _ => exact hrf
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcff
                cases Result.ok_injective hcff
            · rcases residual with x | e
              · cases x
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok] at hr2
              cases Result.ok_injective hr2
          · rcases residual with x | e
            · cases x
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok] at hr2
            cases Result.ok_injective hr2
      · rcases residual with x | e
        · cases x
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at h
        cases Result.ok_injective h
    · rcases residual with x | e
      · cases x
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at h
      cases Result.ok_injective h
  · rcases residual with x | e
    · cases x
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at h
    cases Result.ok_injective h

#print axioms transfer_witness_canonical
#print axioms withdrawal_witness_canonical
#print axioms transfer_validate_fee
#print axioms withdrawal_validate_fee
end PTOP.R2L.Compile
end
