import Product

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

theorem raw_intro {a b c d e : M} {u v w x y : U64} {z : F}
    (hu : Fits u cap a) (hv : Fits v cap b) (hw : Fits w cap c)
    (hx : Fits x cap d) (hy : Fits y cap e) (eq : eval5 a b c d e = z) :
    Raw (five u v w x y) z :=
  ⟨a,b,c,d,e,hu,hv,hw,hx,hy,eq⟩

theorem raw_product (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.mul_raw x y = Result.ok z ∧ Raw z (absF x * absF y) := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨y0,y1,y2,y3,y4⟩ := hy
  have c0 := fold_fit (product_fit x0 y0)
  have c1 := fold_fit (sum_fit (product_fit x0 y1) (product_fit x1 y0) (by decide))
  have c2 := fold_fit (sum_fit (sum_fit (product_fit x0 y2) (product_fit x1 y1) (by decide)) (product_fit x2 y0) (by decide))
  have c3 := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y3) (product_fit x1 y2) (by decide)) (product_fit x2 y1) (by decide)) (product_fit x3 y0) (by decide))
  have c4 := fold_fit (sum_fit (fold_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y4) (product_fit x1 y3) (by decide)) (product_fit x2 y2) (by decide)) (product_fit x3 y1) (by decide))) (product_fit x4 y0) (by decide))
  have c5 := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3) (by decide)) (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  have c6 := fold_fit (sum_fit (sum_fit (product_fit x2 y4) (product_fit x3 y3) (by decide)) (product_fit x4 y2) (by decide))
  have c7 := fold_fit (sum_fit (product_fit x3 y4) (product_fit x4 y3) (by decide))
  have c8 := fold_fit (product_fit x4 y4)
  have r0 := widen (sum_fit c0 (six_fit c5) (by decide)) (by decide)
  have r1 := widen (sum_fit (sum_fit c1 c5 (by decide)) (six_fit c6) (by decide)) (by decide)
  have r2 := widen (sum_fit (sum_fit c2 c6 (by decide)) (six_fit c7) (by decide)) (by decide)
  have r3 := widen (sum_fit (sum_fit c3 c7 (by decide)) (six_fit c8) (by decide)) (by decide)
  have r4 := widen (sum_fit c4 c8 (by decide)) (by decide)
  have h := raw_intro r0 r1 r2 r3 r4 (eval5_mul _ _ _ _ _ _ _ _ _ _)
  refine ⟨_, ?_, h⟩
  simp only [Quintic.mul_raw,idx0,idx1,idx2,idx3,idx4,bind_ok,bind_lift,fold_eq,wide,five]

theorem abs_five (a b c d e : U32) :
    absF (five a b c d e) = eval5 (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e) :=
  rfl

theorem f_mul (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.mul x y = Result.ok z ∧ CanonF z ∧ absF z = absF x * absF y := by
  obtain ⟨r,er,a,b,c,d,e,h0,h1,h2,h3,h4,eq⟩ := raw_product x y hx hy
  obtain ⟨z0,e0,c0,r0⟩ := reduce_fit h0 (by decide)
  obtain ⟨z1,e1,c1,r1⟩ := reduce_fit h1 (by decide)
  obtain ⟨z2,e2,c2,r2⟩ := reduce_fit h2 (by decide)
  obtain ⟨z3,e3,c3,r3⟩ := reduce_fit h3 (by decide)
  obtain ⟨z4,e4,c4,r4⟩ := reduce_fit h4 (by decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0,c1,c2,c3,c4⟩, ?_⟩
  · simp only [Quintic.mul,er,idx0,idx1,idx2,idx3,idx4,e0,e1,e2,e3,e4,bind_ok,five]
  · rw [abs_five,r0,r1,r2,r3,r4,eq]

#print axioms raw_intro
#print axioms raw_product
#print axioms abs_five
#print axioms f_mul
end
end V2.Refine
