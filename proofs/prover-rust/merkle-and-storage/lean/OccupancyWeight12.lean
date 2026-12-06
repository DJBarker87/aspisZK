import CarryWeight12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace

theorem transfer_withdrawal_weight12 index :
    copy_weight .WithdrawalOnly index .PrivateTransfer = ok aspis_core.field.M31.ZERO := by
  unfold copy_weight
  simp [PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq,
    PoolV1PairTraceVariantV1.read_discriminant,aspis_core.field.M31.ZERO,lift,bind_ok,
    core.convert.num.FromU32Bool.from]

theorem private_weight_active12 transfer variant weight index out
    (hv : variant = if transfer then PoolV1PairTraceVariantV1.PrivateTransfer else PoolV1PairTraceVariantV1.Withdrawal)
    (ww : weight=.PrivateTransferOnly) (hw : copy_weight weight index variant = ok out)
    (nz : out ≠ aspis_core.field.M31.ZERO) : transfer=true := by
  apply carry_active12 transfer variant 27#u8 weight index out hv ?_ hw nz (Or.inl rfl)
  simpa [carryWeight12] using ww

theorem withdrawal_weight_active12 transfer variant weight index out
    (hv : variant = if transfer then PoolV1PairTraceVariantV1.PrivateTransfer else PoolV1PairTraceVariantV1.Withdrawal)
    (ww : weight=.WithdrawalOnly) (hw : copy_weight weight index variant = ok out)
    (nz : out ≠ aspis_core.field.M31.ZERO) : transfer=false := by
  cases ht : transfer
  · rfl
  · have hvariant : variant=.PrivateTransfer := by simpa only [ht,↓reduceIte] using hv
    rw [ww,hvariant,transfer_withdrawal_weight12] at hw
    exact False.elim (nz (Result.ok_injective hw).symm)

#print axioms private_weight_active12
#print axioms withdrawal_weight_active12
end I2
