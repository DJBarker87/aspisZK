import RegistryPath9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def tupleOffset9 (tweak : Bool) (lane : Nat) : aspis_core.field.M31 :=
  if tweak ∧ lane = 7 then 1051521018#u32 else aspis_core.field.M31.ZERO

theorem tuple_cells_read9 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) row start tweak tuple
    (hr : row.val < 1024) (hs : start.val ≤ 8)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start 8#usize tweak = ok tuple)
    (word : Nat → aspis_core.field.M31)
    (reads : ∀ lane : Usize, lane.val < 8 →
      aspis_core.field.M31.add
        (((bankByKind c.trace.stable.c1 c.trace.late (registryBankKind row.val))[(Usize.wrapping_add start lane).val]!).val[row.val]!)
        (tupleOffset9 tweak lane.val) = ok (word lane.val)) :
    ∀ lane : Usize, lane.val < 16 → tuple_limb_value c.trace tuple.limbs[lane.val]! =
      ok (if lane.val < 8 then word lane.val else aspis_core.field.M31.ZERO) := by
  intro lane hl
  rw [tuple_cells8_read platform row start tweak tuple h lane hl]
  by_cases small : lane.val < 8
  · simp only [small,↓reduceIte,pathTupleLimb]
    have va := wrap_add_small platform start lane (by omega)
    have cb : (Usize.wrapping_add start lane).val < 16 := by rw [va]; change start.val+lane.val < 16; omega
    have cr := cast_small7 platform row hr
    have cc := cast_column7 platform (Usize.wrapping_add start lane) cb
    have shape : I1.BankShape (bankByKind c.trace.stable.c1 c.trace.late (registryBankKind row.val)) := by
      unfold registryBankKind
      cases intendedLate row.val <;> simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
      · exact hcan.1
      · exact hcan.2.1
    apply tuple_cell_return7 c.trace _ _ _ _ _ shape (by rw [cc]; exact cb) (by rw [cr]; exact hr)
    simpa only [cr,cc,tupleOffset9] using reads lane small
  · simp only [small,↓reduceIte,tuple_limb_value]

 theorem field_add_zero9 (a : U32) (ha : I1.CanonM a) :
    aspis_core.field.M31.add a aspis_core.field.M31.ZERO = ok a := by
  obtain ⟨z,hz,vz⟩ := field_add_value a aspis_core.field.M31.ZERO ha (by unfold I1.CanonM aspis_core.field.M31.ZERO; decide)
  have ze : z = a := UScalar.eq_of_val_eq (by simpa [aspis_core.field.M31.ZERO,show ¬2147483647 ≤ a.val from (by exact Nat.not_le_of_gt ha)] using vz)
  simpa only [ze] using hz

#print axioms tuple_cells_read9
#print axioms field_add_zero9
end I2
