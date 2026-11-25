import ValidJoin49b
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- Dispatch case kind zero, independent of the payment variant. -/
theorem link_one49 (e : CopyLink) (append : U64) (variant : CopyVariant)
    (added_kind49 : e.weight_kind = 0#u8) :
    link_weight e append variant = ok 1#u32 := by
  unfold link_weight
  rw [added_kind49]
  simp only [UScalar.ofNatCore, BitVec.ofFin_eq_ofNat]
  simp [aspis_core.field.M31.ONE]
  exact UScalar.eq_of_val_eq rfl

/-- Dispatch kind one, transfer case. -/
theorem link_transfer_transfer49 (e : CopyLink) (append : U64)
    (added_kind49 : e.weight_kind = 1#u8) :
    link_weight e append .PrivateTransfer = ok 1#u32 := by
  unfold link_weight
  rw [added_kind49]
  simp only [UScalar.ofNatCore, BitVec.ofFin_eq_ofNat]
  simp [PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
    PoolV1PairForestCompiledVariantV1.read_discriminant, core.convert.num.FromU32Bool.from,
    lift, bind_ok]
  exact UScalar.eq_of_val_eq rfl

theorem link_transfer_withdrawal49 (e : CopyLink) (append : U64)
    (added_kind49 : e.weight_kind = 1#u8) :
    link_weight e append .Withdrawal = ok 0#u32 := by
  unfold link_weight
  rw [added_kind49]
  simp only [UScalar.ofNatCore, BitVec.ofFin_eq_ofNat]
  simp [PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
    PoolV1PairForestCompiledVariantV1.read_discriminant, core.convert.num.FromU32Bool.from,
    lift, bind_ok]
  exact UScalar.eq_of_val_eq rfl

theorem link_withdrawal_transfer49 (e : CopyLink) (append : U64)
    (added_kind49 : e.weight_kind = 2#u8) :
    link_weight e append .PrivateTransfer = ok 0#u32 := by
  unfold link_weight
  rw [added_kind49]
  simp only [UScalar.ofNatCore, BitVec.ofFin_eq_ofNat]
  simp [PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
    PoolV1PairForestCompiledVariantV1.read_discriminant, core.convert.num.FromU32Bool.from,
    lift, bind_ok]
  exact UScalar.eq_of_val_eq rfl

theorem link_withdrawal_withdrawal49 (e : CopyLink) (append : U64)
    (added_kind49 : e.weight_kind = 2#u8) :
    link_weight e append .Withdrawal = ok 1#u32 := by
  unfold link_weight
  rw [added_kind49]
  simp only [UScalar.ofNatCore, BitVec.ofFin_eq_ofNat]
  simp [PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
    PoolV1PairForestCompiledVariantV1.read_discriminant, core.convert.num.FromU32Bool.from,
    lift, bind_ok]
  exact UScalar.eq_of_val_eq rfl

#print axioms link_one49
#print axioms link_transfer_transfer49
#print axioms link_transfer_withdrawal49
#print axioms link_withdrawal_transfer49
#print axioms link_withdrawal_withdrawal49
end I3
