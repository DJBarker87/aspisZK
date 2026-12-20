import Square
import Sound.Record

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

open scoped Classical

def UpperZero (x : Quintic) :=
  limb x 1 = 0#u32 ∧ limb x 2 = 0#u32 ∧ limb x 3 = 0#u32 ∧ limb x 4 = 0#u32

theorem base_value (x : Quintic) (hx : CanonF x) : UpperZero x ↔ absF x ∈ Record.excluded := by
  rw [Record.excluded,Finset.mem_image]
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨absM31 (limb x 0),Finset.mem_univ _,?_⟩
    simp [absF,a,b,c,d,absM31,eval5]
  rintro ⟨a,_,e⟩
  let v : Fin 5 → M := ![a,0,0,0,0]
  have eq : Payload.quinticBasis (absF x) = v := by
    apply Payload.quinticBasis.symm.injective
    rw [Equiv.symm_apply_apply,← e,basis5]
    change algebraMap M F a = eval5 a 0 0 0 0
    simp [eval5]
  rw [coordinates] at eq
  have zero (i : Fin 5) (h : CanonM31 (limb x i.val)) (hi : v i = 0) : limb x i.val = 0#u32 := by
    have f : absM31 (limb x i.val) = 0 := (congrFun eq i).trans hi
    apply UScalar.val_eq_imp
    have z := congrArg ZMod.val f
    rw [absM31,ZMod.val_natCast,Nat.mod_eq_of_lt h,ZMod.val_zero] at z
    exact z
  obtain ⟨_,b,c,d,f⟩ := hx
  exact ⟨zero 1 b rfl,zero 2 c rfl,zero 3 d rfl,zero 4 f rfl⟩

theorem upper_zero (x : Quintic) :
    (((limb x 1 ||| limb x 2) ||| limb x 3) ||| limb x 4) = 0#u32 ↔ UpperZero x := by
  have eq (u : U32) : u = 0#u32 ↔ u.val = 0 :=
    ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_eq_imp _ _ h⟩
  have both (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro e
      constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
        have h := congrArg (fun n => Nat.testBit n i) e <;> simp at h ⊢
      · exact h.1
      · exact h.2
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [UpperZero,eq,UScalar.val_or,both,and_assoc]

theorem den_ne (t : F) : t^2 + 1 ≠ 0 := by
  intro e
  have sqr : IsSquare (-1 : F) := ⟨t,by rw [← sq,eq_neg_of_add_eq_zero_left e]⟩
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [card_f]; exact pow_ne_zero _ prime_p.ne_zero)
  let _ := Fintype.ofFinite F
  apply FiniteField.isSquare_neg_one_iff.mp sqr
  rw [← Nat.card_eq_fintype_card,card_f]
  exact (show p ≡ 3 [MOD 4] by decide).pow 5 |>.trans (by decide : 3^5 ≡ 3 [MOD 4])

def onCircle (a : F) (u : QuinticCirclePoint) :=
  CanonF u.x ∧ CanonF u.y ∧ absF u.x = (1-a^2)/(a^2+1) ∧ absF u.y = (a+a)/(a^2+1)

theorem circle_draw (law : OptionLaws) (x : Quintic) (hx : CanonF x) :
    ∃ r, circle_point_from_param_f x = Result.ok r ∧
      (r = none ↔ absF x ∈ Record.excluded) ∧ ∀ u, r = some u → onCircle (absF x) u := by
  by_cases bad : absF x ∈ Record.excluded
  · refine ⟨none,?_,by simp [bad],by simp⟩
    simp only [circle_point_from_param_f,idx1,idx2,idx3,idx4,bind_ok,bind_lift,upper_zero,
      base_value x hx,bad,↓reduceIte]
  have one : CanonF Quintic.ONE ∧ absF Quintic.ONE = 1 := by
    rw [Quintic.ONE]
    refine ⟨by unfold CanonF CanonM31; decide,?_⟩
    simp [absF,limb,absM31,eval5]
  obtain ⟨s,es,cs,rs⟩ := f_square x hx
  obtain ⟨d,ed,cd,rd⟩ := f_add s Quintic.ONE cs one.1
  rw [rs,one.2] at rd
  obtain ⟨r,er,rr,cr⟩ := f_inverse d cd
  rw [rd,ite_eq_right (den_ne _)] at rr
  cases r with
  | none => contradiction
  | some v =>
    have cv := cr v rfl
    have rv := Option.some.inj rr
    obtain ⟨a,ea,ca,ra⟩ := f_sub Quintic.ONE s one.1 cs
    obtain ⟨b,eb,cb,rb⟩ := f_add x x hx hx
    obtain ⟨u,eu,cu,ru⟩ := f_mul a v ca cv
    obtain ⟨w,ew,cw,rw'⟩ := f_mul b v cb cv
    refine ⟨some ⟨u,w⟩,?_,by simp [bad],?_⟩
    · simp only [circle_point_from_param_f,idx1,idx2,idx3,idx4,bind_ok,bind_lift,upper_zero,
        base_value x hx,bad,↓reduceIte,es,ed,er,law.1,ea,Quintic.double,eb,eu,ew]
    intro z ez
    cases ez
    exact ⟨cu,cw,by rw [ru,ra,one.2,rs,rv,div_eq_mul_inv],by rw [rw',rb,rv,div_eq_mul_inv]⟩

#print axioms base_value
#print axioms upper_zero
#print axioms den_ne
#print axioms circle_draw
end
end V2.Refine
