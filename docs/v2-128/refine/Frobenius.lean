import Tables

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

open V2.Sound.Certificate

theorem dot_product {a : U32} {b : U64} (ha : CanonM31 a) (hb : b.val < p) :
    Fits (U64.wrapping_mul (UScalar.cast .U64 a) b) 4611686009837453316
      (absM31 a * (b.val : M)) := by
  have h := canonical_limb_product_bound _ _ ha hb
  rw [Fits,u64_mul_no_wrap _ _ (by rw [U32.cast_U64_val_eq]; omega),
    U32.cast_U64_val_eq,Nat.cast_mul]
  exact ⟨h,rfl⟩

theorem constant_fit {x : U32} (hx : CanonM31 x) :
    Fits (UScalar.cast .U64 x) p (absM31 x) := by
  rw [Fits,U32.cast_U64_val_eq]
  exact ⟨Nat.le_of_lt hx,rfl⟩

def dot (b c d e : M) (m : Matrix4) (i : ℕ) : M :=
  b * (limb (col m 0) i).val + c * (limb (col m 1) i).val +
  d * (limb (col m 2) i).val + e * (limb (col m 3) i).val

theorem mat_value (a b c d e : M) (m : Matrix4) :
    let f := dot b c d e m
    let j := algebraMap M F
    eval5 (a + f 0) (f 1) (f 2) (f 3) (f 4) =
      j a + j b * val t (vec (col m 0)) + j c * val t (vec (col m 1)) +
        j d * val t (vec (col m 2)) + j e * val t (vec (col m 3)) := by
  simp only [eval5,dot,map_add,map_mul,map_natCast,val,vec,t]
  ring

theorem col0 (m : Matrix4) : Array.index_usize m 0#usize = Result.ok (col m 0) := by
  have h : 0 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize,col,List.getElem?_eq_getElem h]

theorem col1 (m : Matrix4) : Array.index_usize m 1#usize = Result.ok (col m 1) := by
  have h : 1 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize,col,List.getElem?_eq_getElem h]

theorem col2 (m : Matrix4) : Array.index_usize m 2#usize = Result.ok (col m 2) := by
  have h : 2 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize,col,List.getElem?_eq_getElem h]

theorem col3 (m : Matrix4) : Array.index_usize m 3#usize = Result.ok (col m 3) := by
  have h : 3 < m.val.length := by rw [m.property]; simp
  simp [Array.index_usize,col,List.getElem?_eq_getElem h]

theorem matrix_apply (x : Quintic) (m : Matrix4) (hx : CanonF x) (hm : good m) :
    let j := algebraMap M F
    ∃ z, frob_apply x m = Result.ok z ∧ CanonF z ∧
      absF z = j (absM31 (limb x 0)) +
        j (absM31 (limb x 1)) * val t (vec (col m 0)) +
        j (absM31 (limb x 2)) * val t (vec (col m 1)) +
        j (absM31 (limb x 3)) * val t (vec (col m 2)) +
        j (absM31 (limb x 4)) * val t (vec (col m 3)) := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨⟨a0,a1,a2,a3,a4⟩,⟨b0,b1,b2,b3,b4⟩,⟨c0,c1,c2,c3,c4⟩,⟨d0,d1,d2,d3,d4⟩⟩ := hm
  have s0 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a0) (dot_product x2 b0)
    (by decide)) (dot_product x3 c0) (by decide)) (dot_product x4 d0) (by decide))
  have s1 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a1) (dot_product x2 b1)
    (by decide)) (dot_product x3 c1) (by decide)) (dot_product x4 d1) (by decide))
  have s2 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a2) (dot_product x2 b2)
    (by decide)) (dot_product x3 c2) (by decide)) (dot_product x4 d2) (by decide))
  have s3 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a3) (dot_product x2 b3)
    (by decide)) (dot_product x3 c3) (by decide)) (dot_product x4 d3) (by decide))
  have s4 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a4) (dot_product x2 b4)
    (by decide)) (dot_product x3 c4) (by decide)) (dot_product x4 d4) (by decide))
  obtain ⟨z0,e0,k0,r0⟩ := reduce_fit (sum_fit (constant_fit x0) s0 (by decide)) (by decide)
  obtain ⟨z1,e1,k1,r1⟩ := reduce_fit s1 (by decide)
  obtain ⟨z2,e2,k2,r2⟩ := reduce_fit s2 (by decide)
  obtain ⟨z3,e3,k3,r3⟩ := reduce_fit s3 (by decide)
  obtain ⟨z4,e4,k4,r4⟩ := reduce_fit s4 (by decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨k0,k1,k2,k3,k4⟩, ?_⟩
  · simp only [frob_apply,idx0,idx1,idx2,idx3,idx4,col0,col1,col2,col3,bind_lift,bind_ok,
      fold_eq,e0,e1,e2,e3,e4,five]
  · rw [abs_five,r0,r1,r2,r3,r4]
    exact mat_value (absM31 (limb x 0)) (absM31 (limb x 1)) (absM31 (limb x 2))
      (absM31 (limb x 3)) (absM31 (limb x 4)) m

theorem frob_power (x : Quintic) (m : Matrix4) (k : ℕ)
    (hx : CanonF x) (hm : good m) (ht : PowersOf m (p^k)) :
    ∃ z, frob_apply x m = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ (p^k) := by
  obtain ⟨z,e,c,r⟩ := matrix_apply x m hx hm
  obtain ⟨a,b,d,f⟩ := ht
  refine ⟨z,e,c,?_⟩
  rw [r,a,b,d,f,absF,eval5]
  have fixed (u : M) : (algebraMap M F u)^(p^k) = algebraMap M F u := by
    rw [← map_pow]
    have h := FiniteField.pow_card_pow k u
    rw [ZMod.card] at h
    rw [h]
  simp only [add_pow_char_pow,mul_pow,fixed,t]
  rw [pow_right_comm _ 2, pow_right_comm _ 3,pow_right_comm _ 4]

#print axioms dot_product
#print axioms constant_fit
#print axioms mat_value
#print axioms col0
#print axioms col1
#print axioms col2
#print axioms col3
#print axioms matrix_apply
#print axioms frob_power
end
end V2.Refine
