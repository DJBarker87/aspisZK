import MixGroups
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

theorem accum_loop (s : State24) (z : Vector24) (hs : Represents24 s z)
    (x : Tiles) (y : Totals) (g : Usize) (hg : g.val ≤ 6) (acc : Accum x y z g.val) :
    ∃ u v, external_linear_lazy_24_f_loop0 s x y g = Result.ok (u,v) ∧ Accum u v z 6 := by
  generalize hf : 6-g.val = n
  induction n generalizing x y g with
  | zero =>
    have stop : ¬g < 6#usize := by change ¬g.val < 6; omega
    rw [show g.val = 6 by omega] at acc
    refine ⟨x,y,?_,acc⟩
    unfold external_linear_lazy_24_f_loop0
    rw [loop]
    simp only [external_linear_lazy_24_f_loop0.body,stop,↓reduceIte,bind_ok]
  | succ n ih =>
    have lt : g.val < 6 := by omega
    have next := next_val g 6#usize lt
    obtain ⟨a,b,step,ok⟩ := accum_step s z hs x y g lt acc
    rw [← next] at ok
    obtain ⟨u,v,e,h⟩ := ih a b (Usize.wrapping_add g 1#usize) (by omega) ok (by omega)
    refine ⟨u,v,?_,h⟩
    unfold external_linear_lazy_24_f_loop0 at e ⊢
    rw [loop]
    simp only [step,bind_ok]
    exact e

def zeroGrid (n : Usize) := Array.repeat n (Array.repeat 5#usize 0#u64)

theorem start (z : Vector24) : Accum (zeroGrid 24#usize) (zeroGrid 4#usize) z 0 := by
  refine ⟨fun j hj => by omega,?_⟩
  intro j hj
  have zero (t : ℕ) (ht : t < 5) : atW (zeroGrid 4#usize) j t = 0#u64 := by
    simp only [atW,limb,row,zeroGrid,Array.repeat_val,List.getElem?_replicate,UScalar.ofNatCore_val_eq,hj,ht,↓reduceIte,Option.getD_some]
  apply replace (w := fun _ => 0#u64) _ zero
  exact ⟨fun k _ => by simp,by simp [evalW,eval5]⟩

theorem mixed (x : Tiles) (y : Totals) (z : Vector24) (acc : Accum x y z 6)
    (i : ℕ) (hi : i < 24) :
    Good (addW (atW x i) (atW y (i%4))) 49 (V2.Sound.IOP.Payment.external z i) := by
  have h := added (acc.1 i hi) (acc.2 (i%4) (by omega)) (by decide)
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

#print axioms accum_loop
#print axioms start
#print axioms mixed
end Mixing
end
end V2.Refine
