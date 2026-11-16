import AspisScalarNoWrap
import AspisAbsField

/-! Width-generic scalar obligations for the pinned query-geometry code.
The unchecked accessor is described on its entire emitted domain. -/
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

 theorem usize_sub_no_wrap (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have hx := x.hBounds
  have hy := y.hBounds
  have he : x.val + (2 ^ UScalarTy.Usize.numBits - y.val) =
      (x.val - y.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [he, Nat.add_mod]
  have hb : x.val - y.val < 2 ^ UScalarTy.Usize.numBits := by omega
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hb]

 theorem usize_sub_underflow (x y : Usize) (h : x.val < y.val) :
    (Usize.wrapping_sub x y).val = 2 ^ UScalarTy.Usize.numBits + x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have hx := x.hBounds
  have hy := y.hBounds
  have he : x.val + (2 ^ UScalarTy.Usize.numBits - y.val) =
      2 ^ UScalarTy.Usize.numBits + x.val - y.val := by omega
  rw [he, Nat.mod_eq_of_lt (by omega)]

/-- Exact behavior, including underflow and bounds failure. No claim is made
that arbitrary manually constructed geometry has the model's entries. -/
theorem query_geometry_for_query_cases
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (i : Usize) :
    aspis_r1_cost_probe.verifier.QueryGeometry.for_query g i =
      match g.inverses.val[if g.start.val ≤ i.val then i.val - g.start.val
        else 2 ^ UScalarTy.Usize.numBits + i.val - g.start.val]? with
      | some a => Result.ok a
      | none => Result.fail .arrayOutOfBounds := by
  simp only [aspis_r1_cost_probe.verifier.QueryGeometry.for_query,
    bind_lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  split_ifs with h
  · rw [usize_sub_no_wrap i g.start h]
    simp only [alloc.vec.Vec.getElem?_Nat_eq]
    cases g.inverses.val[i.val - g.start.val]? <;> rfl
  · rw [usize_sub_underflow i g.start (by omega)]
    simp only [alloc.vec.Vec.getElem?_Nat_eq]
    cases g.inverses.val[2 ^ UScalarTy.Usize.numBits + i.val - g.start.val]? <;> rfl

/-- S1 :11363/:11373/:11374, sharper than the row: a successful
FibreIndex.new has u < 2^18, so all three operations fit even 32-bit usize. -/
theorem geometry_group_indices_bound (u : Nat) (hu : u < 262144) :
    u / 4 * 4 ≤ u ∧ u / 4 * 4 + 3 < 262144 := by omega

/-- S1 :11148--:11165. Count is at most the checked query array length. -/
theorem geometry_inverse_group_bound (i count : Nat) (hi : i < count)
    (hc : count ≤ 22) : 5 * i + 4 ≤ 109 ∧ i + 1 ≤ 22 := by omega

/-- S1 :11496/:11498/:11499; both subtractions and capacity multiplication. -/
theorem geometry_range_capacity_bound (s e : Nat) (hs : s ≤ e) (he : e ≤ 22) :
    e - s ≤ 22 ∧ (e - s) * 5 ≤ 110 := by omega

#print axioms usize_sub_no_wrap
#print axioms usize_sub_underflow
#print axioms query_geometry_for_query_cases
#print axioms geometry_group_indices_bound
#print axioms geometry_inverse_group_bound
#print axioms geometry_range_capacity_bound
end AspisRefine
