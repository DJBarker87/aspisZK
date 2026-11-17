import AspisPinnedInput

/-! Slice concatenation is proved on arbitrary bytes. Concrete consumers read
only one existing (at most 1024-byte) literal segment at a time. -/
set_option autoImplicit false
namespace AspisRefine.PinnedCertificates
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1.OraclePortCompactDraft

theorem slice_join (b : Bytes) (off n m : Nat) :
    slice b off (n+m) = slice b off n ++ slice b (off+n) m := by
  simp only [slice, List.take_add, List.drop_drop, Nat.add_comm off n]

/-- Equality from a bounded number of fixed-width reads; no large byte list
is normalized. The width is a caller-selected certificate chunk size. -/
theorem eq_from_slices (n width : Nat) (a b : Bytes)
    (ha : a.length ≤ n*width) (hb : b.length ≤ n*width)
    (pieces : ∀ i < n, slice a (width*i) width = slice b (width*i) width) : a = b := by
  induction n generalizing a b with
  | zero =>
    have za : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have zb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact za.trans zb.symm
  | succ n ih =>
    have head : a.take width = b.take width := by
      simpa only [Nat.mul_zero, slice, List.drop_zero] using pieces 0 (by omega)
    have ta : (a.drop width).length ≤ n*width := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at ha
      omega
    have tb : (b.drop width).length ≤ n*width := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at hb
      omega
    have tail : a.drop width = b.drop width := ih _ _ ta tb (by
      intro i hi
      have p := pieces (i+1) (by omega)
      simpa only [slice, List.drop_drop, Nat.mul_add, Nat.mul_one, Nat.add_comm] using p)
    calc
      a = a.take width ++ a.drop width := (List.take_append_drop width a).symm
      _ = b.take width ++ b.drop width := by rw [head, tail]
      _ = b := List.take_append_drop width b

/-- Move reads through the byte map before reducing the at-most-128-element
Nat literal. Dropped chunks never elaborate individual Fin byte proofs. -/
theorem take_octets (ns : List Nat) (n : Nat) :
    (Pinned.octets ns).take n = Pinned.octets (ns.take n) := by
  simp only [Pinned.octets, List.map_take]

theorem drop_octets (ns : List Nat) (n : Nat) :
    (Pinned.octets ns).drop n = Pinned.octets (ns.drop n) := by
  simp only [Pinned.octets, List.map_drop]

theorem nil_octets : Pinned.octets [] = [] := rfl

#print axioms slice_join
#print axioms eq_from_slices
#print axioms take_octets
#print axioms drop_octets
#print axioms nil_octets
end AspisRefine.PinnedCertificates
