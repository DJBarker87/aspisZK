import PrepDot
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

theorem prepared_mul (b : Multiplier) (x : Quintic)
    (h : built b) (hx : CanonF x) :
    ∃ z, aspis_core.field.quintic.Prepared.mul b x = Result.ok z ∧
      CanonF z ∧ absF z = absF x * absF b.value := by
  obtain ⟨⟨a0,a1,a2,a3,a4⟩,m1,m2,m3,m4,s0,s1,s2,s3,r1,r2,r3,r4,t0,t1,t2,t3⟩ := h
  obtain ⟨z0,e0,c0,u0⟩ := reduce_fit (dot_fit hx a0 m4 m3 m2 m1) (by decide)
  obtain ⟨z1,e1,c1,u1⟩ := reduce_fit (dot_fit hx a1 s0 s3 s2 s1) (by decide)
  obtain ⟨z2,e2,c2,u2⟩ := reduce_fit (dot_fit hx a2 a1 s0 s3 s2) (by decide)
  obtain ⟨z3,e3,c3,u3⟩ := reduce_fit (dot_fit hx a3 a2 a1 s0 s3) (by decide)
  obtain ⟨z4,e4,c4,u4⟩ := reduce_fit (dot_fit hx a4 a3 a2 a1 s0) (by decide)
  refine ⟨five z0 z1 z2 z3 z4,?_,⟨c0,c1,c2,c3,c4⟩,?_⟩
  · unfold dotRaw wide at e0 e1 e2 e3 e4
    simp only [aspis_core.field.quintic.Prepared.mul,idx0,idx1,idx2,idx3,idx4,bind_ok,
      bind_lift,fold_eq,e0,e1,e2,e3,e4,five]
  · rw [abs_five,u0,u1,u2,u3,u4,t0,t1,t2,t3,r1,r2,r3,r4,prepared_dot_product]
    rfl

theorem prepared_mul_add (b : Multiplier) (x w : Quintic)
    (h : built b) (hx : CanonF x) (hw : CanonF w) :
    ∃ z, aspis_core.field.quintic.Prepared.mul_add b x w = Result.ok z ∧
      CanonF z ∧ absF z = absF x * absF b.value + absF w := by
  obtain ⟨⟨a0,a1,a2,a3,a4⟩,m1,m2,m3,m4,s0,s1,s2,s3,r1,r2,r3,r4,t0,t1,t2,t3⟩ := h
  obtain ⟨w0,w1,w2,w3,w4⟩ := hw
  obtain ⟨z0,e0,c0,u0⟩ := reduce_fit (sum_fit (dot_fit hx a0 m4 m3 m2 m1) (limb_fit w0) (by decide)) (by decide)
  obtain ⟨z1,e1,c1,u1⟩ := reduce_fit (sum_fit (dot_fit hx a1 s0 s3 s2 s1) (limb_fit w1) (by decide)) (by decide)
  obtain ⟨z2,e2,c2,u2⟩ := reduce_fit (sum_fit (dot_fit hx a2 a1 s0 s3 s2) (limb_fit w2) (by decide)) (by decide)
  obtain ⟨z3,e3,c3,u3⟩ := reduce_fit (sum_fit (dot_fit hx a3 a2 a1 s0 s3) (limb_fit w3) (by decide)) (by decide)
  obtain ⟨z4,e4,c4,u4⟩ := reduce_fit (sum_fit (dot_fit hx a4 a3 a2 a1 s0) (limb_fit w4) (by decide)) (by decide)
  refine ⟨five z0 z1 z2 z3 z4,?_,⟨c0,c1,c2,c3,c4⟩,?_⟩
  · unfold dotRaw wide at e0 e1 e2 e3 e4
    simp only [aspis_core.field.quintic.Prepared.mul_add,idx0,idx1,idx2,idx3,idx4,bind_ok,
      bind_lift,fold_eq,e0,e1,e2,e3,e4,five]
  · rw [abs_five,u0,u1,u2,u3,u4,eval5_add,t0,t1,t2,t3,r1,r2,r3,r4,prepared_dot_product]
    rfl

#print axioms prepared_mul
#print axioms prepared_mul_add
end
end V2.Refine
