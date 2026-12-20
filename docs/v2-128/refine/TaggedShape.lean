import Header
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe.f5w24_format
noncomputable section

/-- Layout for the tagged part, including the separately sampled last row. -/
def tagged (r : U8) : U8 × Usize :=
  if r.val ≤ 3 ∨ 5 ≤ r.val ∧ r.val ≤ 15 then (0#u8,0#usize)
  else if r.val = 4 then (1#u8,32#usize)
  else if r.val = 16 then (2#u8,20#usize)
  else if r.val ≤ 26 then (2#u8,540#usize)
  else (3#u8,2400#usize)

theorem shape_tagged (r : U8) (hr : r.val ≤ 27) :
    shape r.val = some ([byte (tagged r).1],(tagged r).2.val) := by
  unfold shape tagged
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rw [ite_eq_left (by omega : r.val ≤ 26)]
    rfl
  rw [ite_eq_right (by omega : ¬ r.val ≤ 26),ite_eq_left (by omega : r.val = 27)]
  rfl

theorem tagged_limits (r : U8) : (tagged r).2.val ≤ 2400 := by
  unfold tagged
  split_ifs <;> decide

theorem wrapping_product (a b c : Usize) (h : a.val * b.val = c.val) :
    Usize.wrapping_mul a b = c := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_mul_val_eq,h]
  exact Nat.mod_eq_of_lt (UScalar.hSize c)

theorem emitted_shape (r : U8) (hr : r.val ≤ 27) :
    row_shape_f5 r = Result.ok (some (tagged r)) := by
  have zero : 0#u8 ≤ r := Nat.zero_le _
  delta row_shape_f5
  rw [ite_eq_left zero]
  by_cases a : r ≤ 3#u8
  · rw [ite_eq_left a,tagged,ite_eq_left (Or.inl (show r.val ≤ 3 from a))]
  rw [ite_eq_right a]
  change ¬ r.val ≤ 3 at a
  by_cases b : 5#u8 ≤ r
  · rw [ite_eq_left b]
    by_cases c : r ≤ 15#u8
    · rw [ite_eq_left c,tagged,ite_eq_left (Or.inr ⟨b,c⟩)]
    rw [ite_eq_right c]
    change ¬ r.val ≤ 15 at c
    by_cases d : r.val = 16
    · have e : r = 16#u8 := UScalar.val_eq_imp _ _ d
      subst r
      rw [F_BYTES]
      rfl
    by_cases e : r.val = 27
    · have f : r = 27#u8 := UScalar.val_eq_imp _ _ e
      subst r
      simp only [COLS,F_BYTES,bind_lift,wrapping_product 4#usize 30#usize 120#usize rfl,
        wrapping_product 120#usize 20#usize 2400#usize rfl]
      rfl
    have lo : 17#u8 ≤ r := show 17 ≤ r.val by omega
    have hi : r ≤ 26#u8 := show r.val ≤ 26 by omega
    split
    · contradiction
    · contradiction
    · contradiction
    · rw [ite_eq_left lo,ite_eq_left hi,SEM_ROUND_COEFFS,F_BYTES,bind_lift,wrapping_product _ _ 540#usize rfl,tagged,
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right d,ite_eq_left (by omega)]
  · change ¬ 5 ≤ r.val at b
    have e : r = 4#u8 := UScalar.val_eq_imp _ _ (show r.val = 4 by omega)
    subst r
    rfl

#print axioms shape_tagged
#print axioms tagged_limits
#print axioms wrapping_product
#print axioms emitted_shape
end
end V2.Refine
