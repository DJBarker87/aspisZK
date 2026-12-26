import MixFour
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

theorem row_other {n : Usize} (a : Grid n) (i k : Usize) (v : U64) (j : ℕ)
    (e : j ≠ i.val) : row (changeW a i k v) j = row a j := by
  simp [row,changeW,Aeneas.Std.Array.set,Ne.symm e]

theorem mix_step (a b c d : Quintic) (x : Tiles) (y : Totals) (i k : Usize)
    (hi : i.val+4 ≤ 24) (hk : k.val < 5) :
    let w := mixW a b c d
    external_linear_lazy_24_f_loop0_loop0.body i a b c d x y k =
      Result.ok (.cont (raw4 x i k w,sum4 y k w,Usize.wrapping_add k 1#usize)) := by
  have h0 : i.val < (24#usize).val := by simp; omega
  have h1 : (Usize.wrapping_add i 1#usize).val < (24#usize).val := by
    rw [offset4 _ hi _ (by decide)]; simp; omega
  have h2 : (Usize.wrapping_add i 2#usize).val < (24#usize).val := by
    rw [offset4 _ hi _ (by decide)]; simp; omega
  have h3 : (Usize.wrapping_add i 3#usize).val < (24#usize).val := by
    rw [offset4 _ hi _ (by decide)]; simp; omega
  have e0 : (0#usize).val < (4#usize).val := by decide
  have e1 : (1#usize).val < (4#usize).val := by decide
  have e2 : (2#usize).val < (4#usize).val := by decide
  have e3 : (3#usize).val < (4#usize).val := by decide
  simp only [external_linear_lazy_24_f_loop0_loop0.body,show k < 5#usize from hk,
    ↓reduceIte,read_at _ _ hk,read_mut_w _ _ h0,read_mut_w _ _ h1,read_mut_w _ _ h2,
    read_mut_w _ _ h3,read_mut_w _ _ e0,read_mut_w _ _ e1,read_mut_w _ _ e2,read_mut_w _ _ e3,
    read_row_w _ _ e0,read_row_w _ _ e1,read_row_w _ _ e2,read_row_w _ _ e3,read_w _ _ hk,
    write_w _ _ hk,bind_ok,bind_lift,Aeneas.Std.uncurry]
  have other (t : Totals) (m : Usize) (u : Wide5) (j : ℕ) (e : j ≠ m.val) :
      row (Aeneas.Std.Array.set t m u) j = row t j := by
    simp [row,Aeneas.Std.Array.set,Ne.symm e]
  simp only [raw4,sum4,write4,changeW,atW,mixW,addW,twice,liftW,other _ 0#usize _ (1#usize).val (by decide),other _ 0#usize _ (2#usize).val (by decide),
    other _ 0#usize _ (3#usize).val (by decide),other _ 1#usize _ (2#usize).val (by decide),
    other _ 1#usize _ (3#usize).val (by decide),other _ 2#usize _ (3#usize).val (by decide)]
  rfl

#print axioms row_other
#print axioms mix_step
end Mixing
end
end V2.Refine
