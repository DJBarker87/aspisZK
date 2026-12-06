import TupleRead12
import PathEquality9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem tuple_cells_values12 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) row start count tuple
    (hr : row.val < 1024) (hc : count.val ≤ 16) (hs : start.val+count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_trace.tuple_cells row start count false = ok tuple) :
    ∀ lane : Usize, lane.val < 16 → tuple_limb_value c.trace tuple.limbs[lane.val]! =
      ok (if lane.val < count.val then bankWord9 c (start.val+lane.val) row.val else aspis_core.field.M31.ZERO) := by
  rw [legacy_tuple_cells_eq_forest10] at h
  intro lane hl
  rw [tuple_cells_read12 platform row start count tuple hc h lane hl]
  by_cases small : lane.val < count.val
  · simp only [small,↓reduceIte,pathTupleLimb,Bool.false_eq_true,false_and]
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
    simp only [cr,cc,va]
    exact field_add_zero9 _ (registry_word_canonical7 c hcan _ _ (by omega) hr)
  · simp only [small,↓reduceIte,tuple_limb_value]

theorem simple_tuple_equal12 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) rp sp rc sc count producer consumer
    (hrp : rp.val < 1024) (hrc : rc.val < 1024) (hc : count.val ≤ 16)
    (hsp : sp.val+count.val ≤ 16) (hsc : sc.val+count.val ≤ 16)
    (hp : aspis_statement.pool_v1.pair_trace.tuple_cells rp sp count false = ok producer)
    (hq : aspis_statement.pool_v1.pair_trace.tuple_cells rc sc count false = ok consumer)
    (equal : ∀ k, k < count.val → bankWord9 c (sp.val+k) rp.val = bankWord9 c (sc.val+k) rc.val) :
    ∃ out, tuple_value c.trace producer = ok out ∧ tuple_value c.trace consumer = ok out := by
  apply tuple_returns_equal9 platform c.trace producer consumer
    (fun k => if k < count.val then bankWord9 c (sp.val+k) rp.val else aspis_core.field.M31.ZERO)
  · exact tuple_cells_values12 platform c hcan rp sp count producer hrp hc hsp hp
  · intro lane hl
    rw [tuple_cells_values12 platform c hcan rc sc count consumer hrc hc hsc hq lane hl]
    by_cases small : lane.val < count.val
    · simp only [small,↓reduceIte,equal lane.val small]
    · simp only [small,↓reduceIte]

#print axioms tuple_cells_values12
#print axioms simple_tuple_equal12
end I2
