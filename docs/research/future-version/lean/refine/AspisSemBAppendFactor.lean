import AspisSemBRightDigest
import AspisSemBCarry
import AspisSemBEmptyRoot
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

theorem semB_level_cast (level : Usize) (hl : level.val<20) :
    (UScalar.cast .U32 level).val=level.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- Exact native branch selection; the width and wrapping shift are discharged
on the actual caller's twenty-level domain. -/
theorem semB_append_factor (index : U64) (level : Usize)
    (frontier : Array aspis_core.field.M31 8#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31)
    (hl : level.val<20) (ch : CanonQM31 high) :
    append_level_packed_selector_tensor index level frontier opened high =
      if (index.val >>> level.val) &&& 1=0 then
        (do let expected ← empty_root level
            let a ← semBRightSource expected opened high
            .ok (a,Array.repeat 2#usize aspis_core.field.QM31.ZERO))
      else (do let a ← left_digest_packed_selector_tensor high opened frontier
               .ok (Array.repeat 2#usize aspis_core.field.QM31.ZERO,a)) := by
  obtain ⟨p,hp,_⟩ := prepared_new_invariant high ch
  have eb : U64.wrapping_shr index (UScalar.cast .U32 level) &&& 1#u64=0#u64 ↔
      (index.val >>> level.val) &&& 1=0 := by
    rw [semB_carry_low,semB_u64_shift _ _ (by rw [semB_level_cast level hl]; omega),
      semB_level_cast level hl]
  simp only [append_level_packed_selector_tensor,semBRightSource,
    left_digest_packed_selector_tensor,hp,lift,bind_ok]
  by_cases h : (index.val >>> level.val) &&& 1=0
  · rw [if_pos h,if_pos (eb.mpr h)]
    simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok]
  · rw [if_neg h,if_neg (fun x => h (eb.mp x))]
    simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok]

#check semB_level_cast
#check semB_append_factor
#print axioms semB_level_cast
#print axioms semB_append_factor
end AspisRefine.Semantic
