import AspisSemanticPointSelectors
import R0P.SemDeg
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open R0P.SemDegree

/-- Splitting at the last bit gives the source's descending binary split. -/
theorem selector_bitWeight_succ (n : Nat) (v : Fin (n+1) → QM31Exact) (r : Nat) :
    bitWeight (n+1) v r = bitWeight n (fun c => v c.castSucc) (r/2)*
      bitFactor (r.testBit 0) (v (Fin.last n)) := by
  unfold bitWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro c _
    rw [Nat.testBit_div_two]
    congr 2
    simp only [Fin.val_castSucc]
    omega
  · simp only [Fin.val_last,Nat.add_sub_cancel,Nat.sub_self]

/-- Pure bit-product view of an ordered native coordinate list. -/
def selectorBitValue (xs : List aspis_core.field.QM31) (r : Nat) : QM31Exact :=
  bitWeight xs.length (fun c => absQM31 ((xs[c.val]?).getD aspis_core.field.QM31.ZERO)) r

theorem selector_bitValue_append (xs : List aspis_core.field.QM31)
    (x : aspis_core.field.QM31) (r : Nat) :
    selectorBitValue (xs++[x]) r=selectorBitValue xs (r/2)*bitFactor (r.testBit 0) (absQM31 x) := by
  unfold selectorBitValue
  rw [List.length_append,List.length_singleton,selector_bitWeight_succ]
  congr 1
  · congr 1
    funext c
    simp only [Fin.val_castSucc,List.getElem?_append,c.isLt,ite_true]
  · simp [List.getElem?_append,Fin.val_last]

/-- The low bit is exactly parity, including both branches. -/
theorem selector_bitFactor_zero (r : Nat) (x : QM31Exact) :
    bitFactor (r.testBit 0) x=(if r%2=0 then 1-x else x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_zero,Nat.div_one,bitFactor,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

/-- The symbolic iterator composes in source order. -/
theorem selector_expand_append {n : Nat} (xs ys : List aspis_core.field.QM31)
    (count : Nat) (f : Fin n → QM31Exact) :
    selectorExpandValue (xs++ys) count f =
      selectorExpandValue ys (2^xs.length*count) (selectorExpandValue xs count f) := by
  induction xs generalizing count f with
  | nil => simp only [List.nil_append,selectorExpandValue,List.length_nil,pow_zero,one_mul]
  | cons x xs ih =>
    simp only [List.cons_append,selectorExpandValue,ih,List.length_cons,pow_succ]
    congr 1
    ring

/-- Full source expansion equals the existing MSB-first model bit product on
its active prefix and is zero outside it. -/
theorem selector_expand_bits {n : Nat} (xs : List aspis_core.field.QM31) (j : Fin n) :
    selectorExpandValue xs 1 (fun j => if j.val=0 then 1 else 0) j =
      if j.val<2^xs.length then selectorBitValue xs j.val else 0 := by
  induction xs using List.reverseRecOn generalizing j with
  | nil =>
    simp only [selectorExpandValue,selectorBitValue,List.length_nil,pow_zero,bitWeight,Fin.prod_univ_zero]
    by_cases h : j.val=0
    · simp [h]
    · simp only [if_neg (by omega : ¬j.val<1),if_neg h]
  | append_singleton xs x ih =>
    rw [selector_expand_append]
    simp only [selectorExpandValue,one_mul]
    unfold selectorSplit
    simp only [List.length_append,List.length_singleton,pow_succ,mul_one]
    by_cases h : j.val<2^xs.length*2
    · rw [if_pos (by omega : j.val<2*(2^xs.length)),if_pos h,ih]
      rw [if_pos (by omega : j.val/2<2^xs.length),selector_bitValue_append,selector_bitFactor_zero]
    · rw [if_neg (by omega : ¬j.val<2*(2^xs.length)),if_neg h,ih,
        if_neg (by have := Nat.one_le_pow xs.length 2 (by omega); omega : ¬j.val<2^xs.length)]

#print axioms selector_bitWeight_succ
#print axioms selectorBitValue
#print axioms selector_bitValue_append
#print axioms selector_bitFactor_zero
#print axioms selector_expand_append
#print axioms selector_expand_bits
end AspisRefine.Semantic
