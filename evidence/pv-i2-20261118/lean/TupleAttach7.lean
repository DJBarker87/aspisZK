import TupleCell7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem cast_small7 (platform : I1.PlatformWord64) (x : Usize) (hx : x.val < 1024) :
    (UScalar.cast .Usize (UScalar.cast .U16 x)).val = x.val := by
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
  simp only [UScalarTy.numBits,UScalarTy.Usize_numBits_eq,platform,I1.PlatformWord64]
  omega

theorem cast_column7 (platform : I1.PlatformWord64) (x : Usize) (hx : x.val < 16) :
    (UScalar.cast .Usize (UScalar.cast .U8 x)).val = x.val := by
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
  simp only [UScalarTy.numBits,UScalarTy.Usize_numBits_eq,platform,I1.PlatformWord64]
  omega

theorem tuple_cells_limb_returns7 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) (row start : Usize) tweak tuple
    (hr : row.val < 1024) (hs : start.val ≤ 8)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start 8#usize tweak = ok tuple) :
    ∀ lane : Usize, lane.val < 16 → ∃ x,
      tuple_limb_value c.trace tuple.limbs[lane.val]! = ok x := by
  intro lane hl
  rw [tuple_cells8_read platform row start tweak tuple h lane hl]
  by_cases small : lane.val < 8
  · simp only [small,↓reduceIte,pathTupleLimb]
    have va := wrap_add_small platform start lane (by omega)
    change (Usize.wrapping_add start lane).val = start.val+lane.val at va
    have cb : (Usize.wrapping_add start lane).val < 16 := by rw [va]; omega
    have cr := cast_small7 platform row hr
    have cc := cast_column7 platform (Usize.wrapping_add start lane) cb
    let offset : aspis_core.field.M31 := if tweak ∧ lane.val = 7 then 1051521018#u32 else aspis_core.field.M31.ZERO
    have oc : I1.CanonM offset := by dsimp [offset]; split <;> simp only [I1.CanonM,aspis_core.field.M31.ZERO] <;> decide
    have shape : I1.BankShape (bankByKind c.trace.stable.c1 c.trace.late (registryBankKind row.val)) := by
      unfold registryBankKind
      cases intendedLate row.val <;> simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
      · exact hcan.1
      · exact hcan.2.1
    have can := bank_word_canonical7 _ shape
      (UScalar.cast .Usize (UScalar.cast .U8 (Usize.wrapping_add start lane))).val
      (UScalar.cast .Usize (UScalar.cast .U16 row)).val (by rw [cc]; exact cb) (by rw [cr]; exact hr)
    obtain ⟨x,hx,_⟩ := field_add_value _ offset can oc
    exact ⟨x,tuple_cell_return7 c.trace (registryBankKind row.val) _ _ offset x shape
      (by rw [cc]; exact cb) (by rw [cr]; exact hr) hx⟩
  · simp only [small,↓reduceIte,tuple_limb_value]
    exact ⟨_,rfl⟩

#print axioms cast_small7
#print axioms tuple_cells_limb_returns7
end I2
