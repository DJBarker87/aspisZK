import MixAll
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

open V2.Sound.IOP.Payment

theorem finish_step (x : Tiles) (y : Totals) (z : Vector24) (acc : Accum x y z 6) :
    applies24 (external_linear_lazy_24_f_loop1.body x y) (fun j _ => external z j.val) 24#usize := by
  constructor
  · intro s i hs hi
    have lo : (i &&& 3#usize).val = i.val % 4 := by
      rw [UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod i.val 2
    have lt : (i &&& 3#usize).val < (4#usize).val := by rw [lo]; exact Nat.mod_lt _ (by decide)
    let w := addW (atW x i.val) (atW y (i.val%4))
    have h : Good w 49 (external z i.val) := mixed x y z acc i.val hi
    have bound (k : ℕ) (hk : k < 5) : (w k).val ≤ 4611686009837453316 :=
      le_trans (h.1 k hk) (by decide)
    obtain ⟨a,ea,ca,ra⟩ := red1_refines _ (bound 0 (by decide))
    obtain ⟨b,eb,cb,rb⟩ := red1_refines _ (bound 1 (by decide))
    obtain ⟨c,ec,cc,rc⟩ := red1_refines _ (bound 2 (by decide))
    obtain ⟨d,ed,cd,rd⟩ := red1_refines _ (bound 3 (by decide))
    obtain ⟨e,ee,ce,re⟩ := red1_refines _ (bound 4 (by decide))
    refine lane_update hs hi (five a b c d e) ⟨ca,cb,cc,cd,ce⟩ ?_ ?_
    · rw [abs_five,ra,rb,rc,rd,re]
      exact h.2
    intro t et
    unfold five at et
    unfold w addW atW at ea eb ec ed ee
    simp only [external_linear_lazy_24_f_loop1.body,hi,↓reduceIte,read_row_w _ _ hi,
      read_row_w _ _ lt,lo,idx0,idx1,idx2,idx3,idx4,ea,eb,ec,ed,ee,bind_lift,bind_ok,et]
  · intro s i hi
    simp only [external_linear_lazy_24_f_loop1.body,hi,↓reduceIte]

theorem linear : Linear24 := by
  intro s z hs
  obtain ⟨u,v,ev,h⟩ := accum_loop s z hs _ _ 0#usize (by decide) (start z)
  obtain ⟨a,ea,ca,ra⟩ := lane_layer (finish_step u v z h) s hs.1
  refine ⟨a,?_,ca,ra⟩
  unfold zeroGrid at ev
  simp only [external_linear_lazy_24_f,ev,bind_ok,Aeneas.Std.uncurry]
  exact ea

#print axioms finish_step
#print axioms linear
end Mixing
end
end V2.Refine
