import OutputChildren12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def appendNode12 (level : U32) : Usize := usizen9 (34+level.val)

theorem append_node_val12 (level : U32) (hl : level.val<20) : (appendNode12 level).val=34+level.val :=
  usizen9_val _ (by omega)

theorem append_cast_val12 (_platform : I1.PlatformWord64) (level : U32) (_hl : level.val<20) :
    (UScalar.cast .Usize level).val=level.val :=
  PlatformWord.cast_u32_to_usize_val level

theorem append_try_from12 (platform : I1.PlatformWord64) (level : U32) (hl : level.val<20) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (UScalar.cast .Usize level) = ok (.Ok level) := by
  obtain ⟨r,hr,info⟩ := spec_return7 _ _ (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (UScalar.cast .Usize level))
  have bound : (UScalar.cast .Usize level).val≤U32.max := by rw [append_cast_val12 platform level hl]; simp only [U32.max,U32.numBits,UScalarTy.numBits]; omega
  obtain ⟨x,hx,hval⟩ := info.1 bound
  have eq : x=level := UScalar.eq_of_val_eq (hval.trans (append_cast_val12 platform level hl))
  simpa only [hx,eq] using hr

theorem append_children_expr12 (platform : I1.PlatformWord64) w p level (hl : level.val<20) :
    children w p (appendNode12 level) = (do
      let cur ← app_cur_r w p level
      let sib ← app_sib_r p level
      let bit ← app_bit_r p level
      ordered_r cur sib bit) := by
  have value := append_node_val12 level hl
  have h4 : 4#usize≤appendNode12 level := by change 4≤(appendNode12 level).val; omega
  have h24 : ¬appendNode12 level≤24#usize := by change ¬(appendNode12 level).val≤24; omega
  have h54 : ¬54#usize≤appendNode12 level := by change ¬54≤(appendNode12 level).val; omega
  have h33 : appendNode12 level≠33#usize := by intro h; have v := congrArg UScalar.val h; change (appendNode12 level).val=33 at v; omega
  have h34 : 34#usize≤appendNode12 level := by change 34≤(appendNode12 level).val; omega
  have h53 : appendNode12 level≤53#usize := by change (appendNode12 level).val≤53; omega
  have sub : Usize.wrapping_sub (appendNode12 level) 34#usize = UScalar.cast .Usize level := by
    apply UScalar.eq_of_val_eq
    rw [wrap_sub_small platform _ _ (by change 34≤(appendNode12 level).val; omega),append_cast_val12 platform level hl,value]
    change 34+level.val-34=level.val
    omega
  have cast_back : UScalar.cast .U32 (UScalar.cast .Usize level) = level := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by rw [append_cast_val12 platform level hl]; change level.val < 4294967296; omega)]
    exact append_cast_val12 platform level hl
  unfold children
  simp only [h4,h24,h54,h33,h34,h53,↓reduceIte,lift,bind_ok,sub,cast_back]

#print axioms append_children_expr12
end I2
