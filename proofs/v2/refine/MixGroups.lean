import MixInner
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

def Accum (x : Tiles) (y : Totals) (z : Vector24) (g : ℕ) :=
  (∀ j < 4*g, Good (atW x j) 7 (mixF z j)) ∧
  ∀ j < 4, Good (atW y j) (7*g) (∑ t ∈ Finset.range g, mixF z (4*t+j))

theorem accum_step (s : State24) (z : Vector24) (hs : Represents24 s z)
    (x : Tiles) (y : Totals) (g : Usize) (hg : g.val < 6) (acc : Accum x y z g.val) :
    ∃ u v, external_linear_lazy_24_f_loop0.body s x y g =
      Result.ok (.cont (u,v,Usize.wrapping_add g 1#usize)) ∧ Accum u v z (g.val+1) := by
  let i := Usize.wrapping_mul 4#usize g
  have lim : 24 < UScalar.size .Usize := UScalar.hSize 24#usize
  have ei : i.val = 4*g.val := by
    rw [show i = _ from rfl,Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have hi : i.val+4 ≤ 24 := by omega
  have read (k : Usize) (p : ℕ) (h : k.val = p) (lt : p < 24) :
      ∃ a, Array.index_usize s k = Result.ok a ∧ CanonF a ∧ absF a = z p := by
    have b : k.val < 24 := by omega
    exact ⟨_,lane_read _ _ b,hs.1 _,(hs.2 _).trans (congrArg z h)⟩
  obtain ⟨a,ea,ca,va⟩ := read i _ ei (by omega)
  obtain ⟨b,eb,cb,vb⟩ := read (Usize.wrapping_add i 1#usize) (4*g.val+1)
    (by rw [offset4 _ hi _ (by decide),ei]; rfl) (by omega)
  obtain ⟨c,ec,cc,vc⟩ := read (Usize.wrapping_add i 2#usize) (4*g.val+2)
    (by rw [offset4 _ hi _ (by decide),ei]; rfl) (by omega)
  obtain ⟨d,ed,cd,vd⟩ := read (Usize.wrapping_add i 3#usize) (4*g.val+3)
    (by rw [offset4 _ hi _ (by decide),ei]; rfl) (by omega)
  obtain ⟨u,v,ev,ru,rv⟩ := inner a b c d x y i 0#usize hi
  have good := mix_good ca cb cc cd va vb vc vd
  refine ⟨u,v,?_,?_,?_⟩
  · unfold i at ea eb ec ed ev
    simp only [external_linear_lazy_24_f_loop0.body,show g < 6#usize from hg,
      ↓reduceIte,bind_ok,bind_lift,ea,eb,ec,ed,ev,Aeneas.Std.uncurry]
  · intro j hj
    by_cases old : j < 4*g.val
    · apply replace (acc.1 _ old)
      intro t ht
      rw [ru _ _ ht,ite_eq_right (by omega)]
    have hv := good (j-i.val) (by omega)
    rw [show 4*g.val+(j-i.val) = j by omega] at hv
    apply replace hv
    intro t ht
    rw [ru _ _ ht,ite_eq_left ⟨by omega,by omega,Nat.zero_le _⟩]
  · intro j hj
    rw [Finset.sum_range_succ,show 7*(g.val+1) = 7*g.val+7 by omega]
    apply replace (added (acc.2 j hj) (good _ hj) (by omega))
    intro t ht
    simp only [rv j hj t ht,UScalar.ofNatCore_val_eq,Nat.zero_le,↓reduceIte]

#print axioms accum_step
end Mixing
end
end V2.Refine
