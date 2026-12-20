import Norm

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

open scoped Classical

theorem abs_zero : absF Quintic.ZERO = 0 := by
  rw [Quintic.ZERO]
  change eval5 (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) = 0
  simp [eval5,absM31]

theorem zero_iff (x : Quintic) (hx : CanonF x) :
    x.val = Quintic.ZERO.val ↔ absF x = 0 := by
  constructor
  · intro h
    rw [show x = Quintic.ZERO from Aeneas.Std.Array.ext _ _ h,abs_zero]
  intro h
  have l (i : Fin 5) (hi : CanonM31 (limb x i.val)) : limb x i.val = 0#u32 := by
    have e := congrFun ((coordinates x).symm.trans
      ((congrArg Payload.quinticBasis (h.trans abs_zero.symm)).trans (coordinates Quintic.ZERO))) i
    have hz : limb Quintic.ZERO i.val = 0#u32 := by rw [Quintic.ZERO]; fin_cases i <;> rfl
    rw [hz] at e
    apply UScalar.val_eq_imp
    have u := congrArg ZMod.val e
    rw [absM31,absM31,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi] at u
    exact u
  obtain ⟨a,b,c,d,e⟩ := hx
  have h0 : limb x 0 = 0#u32 := l 0 a
  have h1 : limb x 1 = 0#u32 := l 1 b
  have h2 : limb x 2 = 0#u32 := l 2 c
  have h3 : limb x 3 = 0#u32 := l 3 d
  have h4 : limb x 4 = 0#u32 := l 4 e
  rw [← expand_five x,h0,h1,h2,h3,h4,Quintic.ZERO]
  rfl

theorem f_inverse (x : Quintic) (hx : CanonF x) :
    ∃ r, inv_f x = Result.ok r ∧
      r.map absF = (if absF x = 0 then none else some (absF x)⁻¹) ∧
      ∀ z, r = some z → CanonF z := by
  by_cases h : absF x = 0
  · refine ⟨none,?_,by simp [h],by simp⟩
    simp only [inv_f,zero_test,(zero_iff x hx).mpr h,decide_true,bind_ok,↓reduceIte]
  obtain ⟨u,eu,cu,ru⟩ := frob_power x FROB1 1 hx table1.1 (by rw [pow_one]; exact table1.2)
  obtain ⟨v,ev,cv,rv⟩ := frob_power x FROB2 2 hx table2.1 table2.2
  obtain ⟨a,ea,ca,ra⟩ := f_mul u v cu cv
  obtain ⟨b,eb,cb,rb⟩ := frob_power a FROB2 2 ca table2.1 table2.2
  obtain ⟨y,ey,cy,ry⟩ := f_mul a b ca cb
  have adj : absF y = adjoint (absF x) := by rw [ry,rb,ra,ru,rv,pow_one]; rfl
  obtain ⟨n,en,cn,rn⟩ := norm_limb x y hx cy adj
  obtain ⟨m,em,cm,rm⟩ := m31_inverse n cn
  obtain ⟨z,ez,cz,rz⟩ := scale y m cy cm
  refine ⟨some z,?_,?_,by simpa using cz⟩
  · have ne := mt (zero_iff x hx).mp h
    simp only [wide] at en
    simp only [inv_f,zero_test,ne,decide_false,Bool.false_eq_true,↓reduceIte,
      bind_ok,bind_lift,eu,ev,ea,eb,ey,idx0,idx1,idx2,idx3,idx4,fold_eq,en,em,ez]
  · rw [ite_eq_right h,Option.map_some,rz,rm,map_inv₀,rn,adj,mul_inv_rev,
        ← mul_assoc,mul_inv_cancel₀ (show adjoint (absF x) ≠ 0 by
          unfold adjoint
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h))
            (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h)))),one_mul]

#print axioms abs_zero
#print axioms zero_iff
#print axioms f_inverse
end
end V2.Refine
