import CarryForest12
import CarryBank12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace

theorem withdrawal_private_weight12 index :
    copy_weight .PrivateTransferOnly index .Withdrawal = ok aspis_core.field.M31.ZERO := by
  unfold copy_weight
  simp [PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq,
    PoolV1PairTraceVariantV1.read_discriminant,aspis_core.field.M31.ZERO,lift,bind_ok,
    core.convert.num.FromU32Bool.from]

theorem carry_active12 transfer variant f weight index out
    (hv : variant = if transfer then PoolV1PairTraceVariantV1.PrivateTransfer else PoolV1PairTraceVariantV1.Withdrawal)
    (hw : weight = carryWeight12 f)
    (hn : copy_weight weight index variant = ok out)
    (nz : out ≠ aspis_core.field.M31.ZERO)
    (active : f.val=27 ∨ f.val=28) : transfer=true := by
  cases ht : transfer
  · have hvariant : variant = .Withdrawal := by simpa only [ht,Bool.false_eq_true,↓reduceIte] using hv
    have wt : weight = .PrivateTransferOnly := by
      rcases active with hf | hf
      · have he : f=27#u8 := UScalar.eq_of_val_eq hf
        simpa [carryWeight12,he] using hw
      · have he : f=28#u8 := UScalar.eq_of_val_eq hf
        simpa [carryWeight12,he] using hw
    rw [wt,hvariant,withdrawal_private_weight12] at hn
    exact False.elim (nz (Result.ok_injective hn).symm)
  · rfl

#print axioms withdrawal_private_weight12
#print axioms carry_active12
end I2
