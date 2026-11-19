import AspisPoolHashLinearProbe3
/-! One bounded internal-linear cell, kept separate from every tree loop. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1
 theorem shl_mod3 (x : U64) (s : U32) :
    (U64.wrapping_shl x s).val = (x.val*2^(s.val%64))%2^64 := by
  change (U64.wrapping_shl x s).bv.toNat = _
  rw [U64.wrapping_shl_bv_eq,BitVec.shiftLeft_eq,BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  rfl
attribute [local step] numeric_get3 linear_put_exact3 reduce_exact3
set_option maxRecDepth 4000 in
 theorem internal_probe3 : aspis_statement.poseidon2.internal_linear_lazy
  (Array.make 16#usize [157255514#u32,453156181#u32,1829377102#u32,686396561#u32,1004576258#u32,597896903#u32,998301172#u32,549287367#u32,299839417#u32,759346042#u32,1790826613#u32,1468256415#u32,1148501286#u32,1154027811#u32,1955760242#u32,1390874036#u32]) = .ok (Array.make 16#usize [896782363#u32,1664449572#u32,575080301#u32,1809395988#u32,657968867#u32,40225604#u32,944676190#u32,2005946527#u32,936033121#u32,182868266#u32,1066710565#u32,87873984#u32,1607970796#u32,209436980#u32,208425826#u32,1441236125#u32]) := by
  have hs : aspis_statement.poseidon2.internal_linear_lazy
    (Array.make 16#usize [157255514#u32,453156181#u32,1829377102#u32,686396561#u32,1004576258#u32,597896903#u32,998301172#u32,549287367#u32,299839417#u32,759346042#u32,1790826613#u32,1468256415#u32,1148501286#u32,1154027811#u32,1955760242#u32,1390874036#u32]) ⦃ fun out => out = (Array.make 16#usize [896782363#u32,1664449572#u32,575080301#u32,1809395988#u32,657968867#u32,40225604#u32,944676190#u32,2005946527#u32,936033121#u32,182868266#u32,1066710565#u32,87873984#u32,1607970796#u32,209436980#u32,208425826#u32,1441236125#u32]) ⦄ := by
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp [Array.index_usize,aspis_statement.poseidon2.INTERNAL_SHIFTS,aspis_core.field.P,lift,bind_ok]
    step*
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.make_val,UScalar.ofNatCore_val_eq]
    all_goals norm_num [List.getElem_set,U64.wrapping_add_val_eq,U64.wrapping_sub_val_eq,shl_mod3,
      UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,core.convert.num.FromU32U8.from_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals simp_all only [UScalar.ofNatCore_val_eq]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms shl_mod3
#print axioms internal_probe3
end AspisRefine.PoolHash3
end
