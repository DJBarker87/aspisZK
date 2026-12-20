import Sums
import Multiply

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

theorem off64 : Decic.mul.OFF64 = Result.ok 137438953408#u64 := by
  unfold Decic.mul.OFF64 P_U64
  rfl

theorem off128 : Decic.mul.OFF128 = Result.ok 274877906816#u64 := by
  unfold Decic.mul.OFF128 P_U64
  rfl

theorem low_fit {x y : U64} {a b : M} (hx : Fits x cap a) (hy : Fits y cap b) :
    Fits (U64.wrapping_sub (U64.wrapping_add x 137438953408#u64) y)
      274877906816 (a-b) := by
  have e : (137438953408#u64).val = cap := rfl
  have hc : (cap : M) = 0 := by
    change ((64*p : ℕ) : M) = 0
    rw [Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have h := hx.1
  have h' := hy.1
  have ha := u64_add_no_wrap x 137438953408#u64 (by rw [e]; unfold cap at *; omega)
  rw [e] at ha
  have hl : y.val ≤ x.val + cap := by omega
  rw [Fits,u64_sub_no_wrap _ _ (by rw [ha]; exact hl),ha,Nat.cast_sub hl,Nat.cast_add,
    hx.2,hy.2,hc,add_zero]
  exact ⟨by unfold cap at *; omega,rfl⟩

theorem high_fit {x y z : U64} {a b c : M}
    (hx : Fits x cap a) (hy : Fits y cap b) (hz : Fits z cap c) :
    Fits (U64.wrapping_sub (U64.wrapping_sub (U64.wrapping_add x 274877906816#u64) y) z)
      412316860224 (a-b-c) := by
  have e : (274877906816#u64).val = 2*cap := rfl
  have hc : ((2*cap : ℕ) : M) = 0 := by
    change ((128*p : ℕ) : M) = 0
    rw [Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have h := hx.1
  have h' := hy.1
  have h'' := hz.1
  have ha := u64_add_no_wrap x 274877906816#u64 (by rw [e]; unfold cap at *; omega)
  rw [e] at ha
  have hl : y.val ≤ x.val + 2*cap := by omega
  have hm : z.val ≤ x.val + 2*cap - y.val := by omega
  have hb := u64_sub_no_wrap (U64.wrapping_add x 274877906816#u64) y (by rw [ha]; exact hl)
  rw [ha] at hb
  rw [Fits,u64_sub_no_wrap _ _ (by rw [hb]; exact hm),hb,Nat.cast_sub hm,Nat.cast_sub hl,
    Nat.cast_add,hx.2,hy.2,hz.2,hc,add_zero]
  exact ⟨by unfold cap at *; omega,rfl⟩

theorem root2 : (AdjoinRoot.root (quadratic F))^2 = -1 := by
  have h : Polynomial.aeval (AdjoinRoot.root (quadratic F)) (quadratic F) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : ∀ t : G, Polynomial.aeval t (quadratic F) = t^2+1 := by
    intro t
    simp only [quadratic_eq,map_add,map_pow,Polynomial.aeval_X,map_one]
  rw [e] at h
  exact eq_neg_of_add_eq_zero_left h

theorem cross_product (a b c d : F) :
    let j := algebraMap F G
    let t := AdjoinRoot.root (quadratic F)
    j (a*c-b*d) + t*j ((a+b)*(c+d)-a*c-b*d) =
      (j a+t*j b)*(j c+t*j d) := by
  simp only [map_sub,map_mul,map_add]
  linear_combination -(algebraMap F G b * algebraMap F G d) * root2

theorem g_mul (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.mul x y = Result.ok z ∧ CanonG z ∧ absG z = absG x * absG y := by
  obtain ⟨u,eu,cu,ru⟩ := f_add _ _ hx.1 hx.2
  obtain ⟨v,ev,cv,rv⟩ := f_add _ _ hy.1 hy.2
  obtain ⟨l,el,a0,a1,a2,a3,a4,l0,l1,l2,l3,l4,rl⟩ := raw_product _ _ hx.1 hy.1
  obtain ⟨h,eh,b0,b1,b2,b3,b4,h0,h1,h2,h3,h4,rh⟩ := raw_product _ _ hx.2 hy.2
  obtain ⟨m,em,d0,d1,d2,d3,d4,m0,m1,m2,m3,m4,rm⟩ := raw_product _ _ cu cv
  obtain ⟨p0,ep0,cp0,rp0⟩ := reduce_fit (low_fit l0 h0) (by decide)
  obtain ⟨p1,ep1,cp1,rp1⟩ := reduce_fit (low_fit l1 h1) (by decide)
  obtain ⟨p2,ep2,cp2,rp2⟩ := reduce_fit (low_fit l2 h2) (by decide)
  obtain ⟨p3,ep3,cp3,rp3⟩ := reduce_fit (low_fit l3 h3) (by decide)
  obtain ⟨p4,ep4,cp4,rp4⟩ := reduce_fit (low_fit l4 h4) (by decide)
  obtain ⟨q0,eq0,cq0,rq0⟩ := reduce_fit (high_fit m0 l0 h0) (by decide)
  obtain ⟨q1,eq1,cq1,rq1⟩ := reduce_fit (high_fit m1 l1 h1) (by decide)
  obtain ⟨q2,eq2,cq2,rq2⟩ := reduce_fit (high_fit m2 l2 h2) (by decide)
  obtain ⟨q3,eq3,cq3,rq3⟩ := reduce_fit (high_fit m3 l3 h3) (by decide)
  obtain ⟨q4,eq4,cq4,rq4⟩ := reduce_fit (high_fit m4 l4 h4) (by decide)
  refine ⟨⟨five p0 p1 p2 p3 p4,five q0 q1 q2 q3 q4⟩, ?_,
    ⟨⟨cp0,cp1,cp2,cp3,cp4⟩,⟨cq0,cq1,cq2,cq3,cq4⟩⟩, ?_⟩
  · simp only [Decic.mul,el,eh,eu,ev,em,idx0,idx1,idx2,idx3,idx4,off64,off128,
      bind_lift,bind_ok,ep0,ep1,ep2,ep3,ep4,eq0,eq1,eq2,eq3,eq4,five]
  · simp only [absG,abs_five,rp0,rp1,rp2,rp3,rp4,rq0,rq1,rq2,rq3,rq4,
      eval5_sub,rl,rh,rm,ru,rv]
    exact cross_product _ _ _ _

#print axioms off64
#print axioms off128
#print axioms low_fit
#print axioms high_fit
#print axioms root2
#print axioms cross_product
#print axioms g_mul
end
end V2.Refine
