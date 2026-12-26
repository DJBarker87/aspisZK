import DensePush
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem dense_four {a b c d x y z t : Quintic}
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d)
    (hx : CanonF x) (hy : CanonF y) (hz : CanonF z) (ht : CanonF t) :
    ∃ q, sum_products4 (Array.make 4#usize [a,b,c,d]) (Array.make 4#usize [x,y,z,t]) = Result.ok q ∧
      CanonF q ∧ absF q = absF a*absF x + absF b*absF y + absF c*absF z + absF d*absF t := by
  obtain ⟨s0,e0,h0⟩ := dense_initial
  obtain ⟨s1,e1,h1⟩ := dense_push h0 (by decide) ha hx
  obtain ⟨s2,e2,h2⟩ := dense_push h1 (by decide) hb hy
  obtain ⟨s3,e3,h3⟩ := dense_push h2 (by decide) hc hz
  obtain ⟨s4,e4,h4⟩ := dense_push h3 (by decide) hd ht
  obtain ⟨q,eq,cq,rq⟩ := dense_finish s4
  have ra : Array.index_usize (Array.make 4#usize [a,b,c,d]) 0#usize = Result.ok a := rfl
  have rb : Array.index_usize (Array.make 4#usize [a,b,c,d]) 1#usize = Result.ok b := rfl
  have rc : Array.index_usize (Array.make 4#usize [a,b,c,d]) 2#usize = Result.ok c := rfl
  have rd : Array.index_usize (Array.make 4#usize [a,b,c,d]) 3#usize = Result.ok d := rfl
  have rx : Array.index_usize (Array.make 4#usize [x,y,z,t]) 0#usize = Result.ok x := rfl
  have ry : Array.index_usize (Array.make 4#usize [x,y,z,t]) 1#usize = Result.ok y := rfl
  have rz : Array.index_usize (Array.make 4#usize [x,y,z,t]) 2#usize = Result.ok z := rfl
  have rt : Array.index_usize (Array.make 4#usize [x,y,z,t]) 3#usize = Result.ok t := rfl
  refine ⟨q,?_,cq,?_⟩
  · simp only [sum_products4,e0,ra,rb,rc,rd,rx,ry,rz,rt,e1,e2,e3,e4,eq,bind_ok]
  · simpa only [zero_add] using rq.trans h4.2

abbrev Six := Array Quintic 6#usize
abbrev Seven := Array Quintic 7#usize

theorem residual_at {s : Six} {v : Vector24} (hs : Represents6 s v)
    {target : Quintic} (ct : CanonF target) {g : Usize} (lt : g.val < 6) :
    ∃ a b, Array.index_usize s g = Result.ok a ∧ Quintic.sub target a = Result.ok b ∧
      CanonF b ∧ absF b = absF target - IOP.Payment.pack v g.val := by
  obtain ⟨a,ea,ca,ra⟩ := hs ⟨g.val,lt⟩
  change s.val[g.val]? = some a at ea
  obtain ⟨b,eb,cb,rb⟩ := f_sub _ _ ct ca
  exact ⟨a,b,by simp [Array.index_usize,ea],eb,cb,by rw [rb,ra]⟩

#print axioms dense_four
#print axioms residual_at
end
end V2.Refine
