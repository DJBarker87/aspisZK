import MixStep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

theorem inner (a b c d : Quintic) (x : Tiles) (y : Totals) (i k : Usize)
    (hi : i.val+4 ≤ 24) :
    let w := mixW a b c d
    ∃ u v, external_linear_lazy_24_f_loop0_loop0 x y i a b c d k = Result.ok (u,v) ∧
      (∀ j t, t < 5 → atW u j t = if i.val ≤ j ∧ j < i.val+4 ∧ k.val ≤ t then
        w (j-i.val) t else atW x j t) ∧
      (∀ j < 4, ∀ t < 5, atW v j t = if k.val ≤ t then
        addW (atW y j) (w j) t else atW y j t) := by
  intro w
  generalize hf : 5-k.val = m
  induction m generalizing k x y with
  | zero =>
    have done : ¬ k < 5#usize := by change ¬ k.val < 5; omega
    refine ⟨x,y,?_,fun j t ht => (ite_eq_right (by omega)).symm,
      fun j hj t ht => (ite_eq_right (by omega)).symm⟩
    unfold external_linear_lazy_24_f_loop0_loop0
    rw [loop]
    simp only [external_linear_lazy_24_f_loop0_loop0.body,done,↓reduceIte,bind_ok]
  | succ m ih =>
    have hk : k.val < 5 := by omega
    have next := next_val k 5#usize hk
    obtain ⟨u,v,ev,ru,rv⟩ := ih (raw4 x i k w) (sum4 y k w) (Usize.wrapping_add k 1#usize) (by omega)
    refine ⟨u,v,?_,?_,?_⟩
    · unfold external_linear_lazy_24_f_loop0_loop0 at ev ⊢
      rw [loop]
      simp only [mix_step _ _ _ _ _ _ _ _ hi hk,bind_ok]
      exact ev
    · intro j t ht
      rw [ru _ _ ht,raw4,four_changes _ _ _ _ _ _ _
        (offset4 _ hi _ (by decide)) (offset4 _ hi _ (by decide)) (offset4 _ hi _ (by decide)) hi hk,next]
      split_ifs <;> first | rfl | omega
    · intro j hj t ht
      have e := four_changes y 0#usize 1#usize 2#usize 3#usize k (fun z => addW (atW y z) (w z))
        rfl rfl rfl (by decide) hk j t
      change atW (sum4 y k w) j t = _ at e
      simp only [UScalar.ofNatCore_val_eq,Nat.zero_le,Nat.zero_add,hj,true_and,Nat.sub_zero] at e
      rw [rv j hj t ht,next]
      simp only [addW] at e ⊢
      rw [e]
      split_ifs <;> first | rfl | omega

#print axioms inner
end Mixing
end
end V2.Refine
