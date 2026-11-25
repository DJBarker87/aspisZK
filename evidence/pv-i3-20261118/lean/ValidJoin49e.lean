import ValidJoin49c
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- Dispatch kind three; the payment variant is immaterial in this case. -/
theorem link_left49 (e : CopyLink) (append : U64) (variant : CopyVariant)
    (added_kind49 : e.weight_kind = 3#u8) :
    link_weight e append variant = ok (U32.wrapping_sub 1#u32
      (UScalar.cast .U32 ((U64.wrapping_shr append
        (core.convert.num.FromU32U8.from e.weight_level)) &&& 1#u64))) := by
  unfold link_weight
  rw [added_kind49]
  simp [UScalar.ofNatCore, BitVec.ofFin_eq_ofNat, lift, bind_ok]

/-- Dispatch kind four; the payment variant is immaterial in this case. -/
theorem link_right49 (e : CopyLink) (append : U64) (variant : CopyVariant)
    (added_kind49 : e.weight_kind = 4#u8) :
    link_weight e append variant = ok (UScalar.cast .U32 ((U64.wrapping_shr append
      (core.convert.num.FromU32U8.from e.weight_level)) &&& 1#u64)) := by
  unfold link_weight
  rw [added_kind49]
  simp [UScalar.ofNatCore, BitVec.ofFin_eq_ofNat, lift, bind_ok]

/-- Transport of the pure low-bit subtraction to the bounded emitted scalar.
ADDED level is a local descriptor bound, supplied by link_levels48. -/
theorem scalar_left_value49 (append : U64) (level : U8)
    (added_level49 : level.val < 64) :
    (U32.wrapping_sub 1#u32 (UScalar.cast .U32
      ((U64.wrapping_shr append (core.convert.num.FromU32U8.from level)) &&& 1#u64))).val =
      1 - ((append.val >>> level.val) &&& 1) := by
  have hb := copy_low_bit_value (U64.wrapping_shr append (core.convert.num.FromU32U8.from level))
  rw [I1.sub32_no_wrap _ _ (by simpa using hb),
    show (1#u32).val = 1 from rfl, low_bit48 append level added_level49]

#print axioms link_left49
#print axioms link_right49
#print axioms scalar_left_value49
end I3
