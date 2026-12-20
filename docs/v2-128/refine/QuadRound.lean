import AuxiliaryPack
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem eval_quad_refines (s : State24) (z l : Vector24) (a b c d x y t : Quintic)
    (hs : Represents24 s z) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d)
    (va : absF a = l 2) (vb : absF b = l 3) (vc : absF c = l 4) (vd : absF d = l 5)
    (hx : CanonF x) (hy : CanonF y) (ht : CanonF t)
    (vx : absF x = z 24) (vy : absF y = z 25) (vt : absF t = z 26) :
    ∃ out q, eval_quad_24_f s (Array.make 3#usize [x,y,t]) (Array.make 4#usize [a,b,c,d]) =
        Result.ok (out,q) ∧ Represents6 out (fourRounds (quadRC l) z).1 ∧
      CanonF q ∧ absF q = pack (fourRounds (quadRC l) z).2 0 := by
  obtain ⟨k0,e0,c0,v0⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 0 (by decide)
  obtain ⟨k1,e1,c1,v1⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 1 (by decide)
  obtain ⟨k2,e2,c2,v2⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 2 (by decide)
  obtain ⟨k3,e3,c3,v3⟩ := quad_weight a b c d l ha hb hc hd va vb vc vd 3 (by decide)
  obtain ⟨_,_,_,s1,a0,b0,d0,f0,h1⟩ := internal_round s z _ _ _ _ hs (hs.1 0) c0 (hs.2 0) v0
  obtain ⟨r0,er0,cr0,vr0⟩ := subtract_first h1 hx vx
  obtain ⟨_,_,_,s2,a1,b1,d1,f1,h2⟩ := internal_round s1 _ _ _ _ _ h1 hx c1 vx v1
  obtain ⟨r1,er1,cr1,vr1⟩ := subtract_first h2 hy vy
  obtain ⟨_,_,_,s3,a2,b2,d2,f2,h3⟩ := internal_round s2 _ _ _ _ _ h2 hy c2 vy v2
  obtain ⟨r2,er2,cr2,vr2⟩ := subtract_first h3 ht vt
  obtain ⟨_,_,_,s4,a3,b3,d3,f3,h4⟩ := internal_round s3 _ _ _ _ _ h3 ht c3 vt v3
  obtain ⟨out,run,ok⟩ := packing_groups _ _ h4
  obtain ⟨q,eq,cq,rq⟩ := pack_auxiliary r0 r1 r2 (fourRounds (quadRC l) z).2
    cr0 cr1 cr2 vr0 vr1 vr2 rfl
  refine ⟨out,q,?_,ok,cq,rq⟩
  have ep : core.array.from_fn 6#usize
      eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic s4 = Result.ok out := run
  let aux := Array.make 3#usize [x,y,t]
  have ex : Array.index_usize aux 0#usize = Result.ok x := rfl
  have ey : Array.index_usize aux 1#usize = Result.ok y := rfl
  have et : Array.index_usize aux 2#usize = Result.ok t := rfl
  unfold aux at ex ey et
  simp only [Nat.reduceAdd] at e0 e1 e2 e3
  simp only [eval_quad_24_f,bind_lift,bind_ok,
      rc24_assert 0#usize (by decide),rc24_read 0#usize (by decide),
      rc24_assert 1#usize (by decide),rc24_read 1#usize (by decide),
      rc24_assert 2#usize (by decide),rc24_read 2#usize (by decide),
      rc24_assert 3#usize (by decide),rc24_read 3#usize (by decide),
      rc24_assert 4#usize (by decide),rc24_read 4#usize (by decide),
      rc24_assert 5#usize (by decide),rc24_read 5#usize (by decide),
      rc24_assert 6#usize (by decide),rc24_read 6#usize (by decide),
      rc24_assert 7#usize (by decide),rc24_read 7#usize (by decide),
      rc24_assert 8#usize (by decide),rc24_read 8#usize (by decide),
      rc24_assert 9#usize (by decide),rc24_read 9#usize (by decide),
      rc24_assert 10#usize (by decide),rc24_read 10#usize (by decide),
      rc24_assert 11#usize (by decide),rc24_read 11#usize (by decide),
      rc24_assert 12#usize (by decide),rc24_read 12#usize (by decide),
      rc24_assert 13#usize (by decide),rc24_read 13#usize (by decide),
      rc24_assert 14#usize (by decide),rc24_read 14#usize (by decide),
      rc24_assert 15#usize (by decide),rc24_read 15#usize (by decide),
      UScalar.ofNatCore_val_eq,e0,e1,e2,e3,read_first,ex,ey,et,
      a0,b0,d0,f0,er0,a1,b1,d1,f1,er1,a2,b2,d2,f2,er2,a3,b3,d3,f3,ep,eq]

#print axioms eval_quad_refines
end
end V2.Refine
