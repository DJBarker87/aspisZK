import Horner
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

theorem fused_off64 : Decic.mul_add.OFF64 = Result.ok 137438953408#u64 := by
  unfold Decic.mul_add.OFF64 P_U64
  rfl

theorem fused_off128 : Decic.mul_add.OFF128 = Result.ok 274877906816#u64 := by
  unfold Decic.mul_add.OFF128 P_U64
  rfl

theorem g_mul_add (x y w : Decic) (hx : CanonG x) (hy : CanonG y) (hw : CanonG w) :
    ∃ z, Decic.mul_add x y w = Result.ok z ∧ CanonG z ∧ absG z = absG x * absG y + absG w := by
  obtain ⟨⟨s0,s1,s2,s3,s4⟩,⟨t0,t1,t2,t3,t4⟩⟩ := hw
  obtain ⟨u,eu,cu,ru⟩ := f_add _ _ hx.1 hx.2
  obtain ⟨v,ev,cv,rv⟩ := f_add _ _ hy.1 hy.2
  obtain ⟨l,el,a0,a1,a2,a3,a4,l0,l1,l2,l3,l4,rl⟩ := raw_product _ _ hx.1 hy.1
  obtain ⟨h,eh,b0,b1,b2,b3,b4,h0,h1,h2,h3,h4,rh⟩ := raw_product _ _ hx.2 hy.2
  obtain ⟨m,em,d0,d1,d2,d3,d4,m0,m1,m2,m3,m4,rm⟩ := raw_product _ _ cu cv
  obtain ⟨p0,ep0,cp0,rp0⟩ := reduce_fit (sum_fit (low_fit l0 h0) (addend s0) (by decide)) (by decide)
  obtain ⟨p1,ep1,cp1,rp1⟩ := reduce_fit (sum_fit (low_fit l1 h1) (addend s1) (by decide)) (by decide)
  obtain ⟨p2,ep2,cp2,rp2⟩ := reduce_fit (sum_fit (low_fit l2 h2) (addend s2) (by decide)) (by decide)
  obtain ⟨p3,ep3,cp3,rp3⟩ := reduce_fit (sum_fit (low_fit l3 h3) (addend s3) (by decide)) (by decide)
  obtain ⟨p4,ep4,cp4,rp4⟩ := reduce_fit (sum_fit (low_fit l4 h4) (addend s4) (by decide)) (by decide)
  obtain ⟨q0,eq0,cq0,rq0⟩ := reduce_fit (sum_fit (high_fit m0 l0 h0) (addend t0) (by decide)) (by decide)
  obtain ⟨q1,eq1,cq1,rq1⟩ := reduce_fit (sum_fit (high_fit m1 l1 h1) (addend t1) (by decide)) (by decide)
  obtain ⟨q2,eq2,cq2,rq2⟩ := reduce_fit (sum_fit (high_fit m2 l2 h2) (addend t2) (by decide)) (by decide)
  obtain ⟨q3,eq3,cq3,rq3⟩ := reduce_fit (sum_fit (high_fit m3 l3 h3) (addend t3) (by decide)) (by decide)
  obtain ⟨q4,eq4,cq4,rq4⟩ := reduce_fit (sum_fit (high_fit m4 l4 h4) (addend t4) (by decide)) (by decide)
  refine ⟨⟨five p0 p1 p2 p3 p4,five q0 q1 q2 q3 q4⟩, ?_,
    ⟨⟨cp0,cp1,cp2,cp3,cp4⟩,⟨cq0,cq1,cq2,cq3,cq4⟩⟩, ?_⟩
  · simp only [Decic.mul_add,el,eh,eu,ev,em,idx0,idx1,idx2,idx3,idx4,fused_off64,fused_off128,
      bind_lift,bind_ok,ep0,ep1,ep2,ep3,ep4,eq0,eq1,eq2,eq3,eq4,five]
  · simp only [absG,abs_five,rp0,rp1,rp2,rp3,rp4,rq0,rq1,rq2,rq3,rq4,
      eval5_add,eval5_sub,rl,rh,rm,ru,rv]
    rw [← cross_product]
    unfold absF
    simp only [map_add]
    ring


theorem cubic (x a b c d : Decic) (hx : CanonG x) (ha : CanonG a) (hb : CanonG b)
    (hc : CanonG c) (hd : CanonG d) :
    ∃ z, cubic_g x (Array.make 4#usize [a,b,c,d]) = Result.ok z ∧ CanonG z ∧
      absG z = absG a + absG b * absG x + absG c * absG x ^ 2 + absG d * absG x ^ 3 := by
  obtain ⟨i,ei,ci,ri⟩ := g_mul_add _ _ _ hd hx hc
  obtain ⟨j,ej,cj,rj⟩ := g_mul_add _ _ _ ci hx hb
  obtain ⟨k,ek,ck,rk⟩ := g_mul_add _ _ _ cj hx ha
  let h := Array.make 4#usize [a,b,c,d]
  have read : Array.index_usize h 0#usize = Result.ok a ∧ Array.index_usize h 1#usize = Result.ok b ∧
      Array.index_usize h 2#usize = Result.ok c ∧ Array.index_usize h 3#usize = Result.ok d :=
    ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨e0,e1,e2,e3⟩ := read
  refine ⟨k,?_,ck,?_⟩
  · change cubic_g x h = _
    simp only [cubic_g,e0,e1,e2,e3,bind_ok,ei,ej,ek]
  rw [rk,rj,ri]
  ring

#print axioms fused_off64
#print axioms fused_off128
#print axioms g_mul_add
#print axioms cubic
end
end V2.Refine
