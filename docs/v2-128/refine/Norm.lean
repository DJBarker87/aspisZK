import Frobenius

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

open scoped Classical

def adjoint (x : F) :=
  let a := x^p * x^(p^2 : ℕ)
  a * a^(p^2 : ℕ)

theorem norm_fixed (x : F) : (x * adjoint x)^p = x * adjoint x := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [card_f]; exact pow_ne_zero _ prime_p.ne_zero)
  let _ := Fintype.ofFinite F
  have hx : x^(p^5 : ℕ) = x := by
    rw [← card_f,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have ha : adjoint x = x^p * x^(p^2 : ℕ) * (x^(p^3 : ℕ) * x^(p^4 : ℕ)) := by
    unfold adjoint
    dsimp only
    rw [mul_pow,← pow_mul,← pow_mul,← pow_succ' p 2,← pow_add p 2 2]
  rw [ha,mul_pow,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      ← pow_succ,← pow_succ,← pow_succ,← pow_two p,hx]
  ring

theorem norm_base (x : F) : ∃ a : M, algebraMap M F a = x * adjoint x := by
  have h := (Subfield.mem_bot_iff_pow_eq_self F p).mpr (norm_fixed x)
  obtain ⟨k,e⟩ := (mem_bot_iff_intCast p F).mp h
  exact ⟨k,by rw [map_intCast,e]⟩

theorem constant_coord (a b c d e : M) :
    Payload.quinticBasis (eval5 a b c d e) 0 = a := by
  let v : Fin 5 → M := ![a,b,c,d,e]
  have h : Payload.quinticBasis.symm v = eval5 a b c d e := basis5 v
  rw [← h,Equiv.apply_symm_apply]
  rfl

theorem base_coord (a : M) : Payload.quinticBasis (algebraMap M F a) 0 = a := by
  have h := constant_coord a 0 0 0 0
  simpa only [eval5,map_zero,zero_mul,add_zero] using h

theorem scale (x : Quintic) (y : U32) (hx : CanonF x) (hy : CanonM31 y) :
    ∃ z, Quintic.mul_m31 x y = Result.ok z ∧ CanonF z ∧
      absF z = absF x * algebraMap M F (absM31 y) := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨z0,e0,c0,r0⟩ := reduce_fit (product_fit x0 hy) le_rfl
  obtain ⟨z1,e1,c1,r1⟩ := reduce_fit (product_fit x1 hy) le_rfl
  obtain ⟨z2,e2,c2,r2⟩ := reduce_fit (product_fit x2 hy) le_rfl
  obtain ⟨z3,e3,c3,r3⟩ := reduce_fit (product_fit x3 hy) le_rfl
  obtain ⟨z4,e4,c4,r4⟩ := reduce_fit (product_fit x4 hy) le_rfl
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0,c1,c2,c3,c4⟩, ?_⟩
  · simp only [wide] at e0 e1 e2 e3 e4
    simp only [Quintic.mul_m31,idx0,idx1,idx2,idx3,idx4,bind_ok,bind_lift,
      e0,e1,e2,e3,e4,five]
  · rw [abs_five,r0,r1,r2,r3,r4]
    simp only [absF,eval5,map_mul]
    ring

theorem norm_limb (x y : Quintic) (hx : CanonF x) (hy : CanonF y)
    (h : absF y = adjoint (absF x)) :
    let w := fun i j => wide (limb x i) (limb y j)
    let add := U64.wrapping_add
    let v := fold64 (add (add (add (w 1 4) (w 2 3)) (w 3 2)) (w 4 1))
    ∃ z, red1 (add (fold64 (w 0 0)) (U64.wrapping_mul 6#u64 v)) = Result.ok z ∧
      CanonM31 z ∧ algebraMap M F (absM31 z) = absF x * adjoint (absF x) := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨y0,y1,y2,y3,y4⟩ := hy
  have u := fold_fit (product_fit x0 y0)
  have v := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3)
    (by decide)) (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  obtain ⟨z,ez,cz,rz⟩ := reduce_fit (sum_fit u (six_fit v) (by decide)) (by decide)
  obtain ⟨a,ha⟩ := norm_base (absF x)
  refine ⟨z,ez,cz,?_⟩
  rw [← ha]
  congr 1
  rw [rz,← base_coord a,ha,← h,absF,absF,← eval5_mul,constant_coord]

theorem all_eq (xs ys : List U32) (h : xs.length = ys.length) :
    (List.allM (fun (x,y) => do
      let b ← core.cmp.PartialEqU32.ne x y
      Result.ok (decide (¬ b = true))) (List.zip xs ys)) =
    Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have e := ih ys (by simpa using h)
      by_cases eq : a = b
      · subst b
        simp [liftFun2] at e ⊢
        exact e
      · have ne : a.val ≠ b.val := fun v => eq (UScalar.val_eq_imp _ _ v)
        simp [liftFun2,eq,ne]
        rfl

theorem zero_test (x : Quintic) :
    Quintic.Insts.CoreCmpPartialEqQuintic.eq x Quintic.ZERO =
      Result.ok (decide (x.val = Quintic.ZERO.val)) := by
  unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
  have h : x.val.length = Quintic.ZERO.val.length := by rw [x.property,Quintic.ZERO.property]
  rw [ite_eq_left (show x.length = Quintic.ZERO.length from h)]
  exact all_eq _ _ h

#print axioms norm_fixed
#print axioms norm_base
#print axioms constant_coord
#print axioms base_coord
#print axioms scale
#print axioms norm_limb
#print axioms all_eq
#print axioms zero_test
end
end V2.Refine
