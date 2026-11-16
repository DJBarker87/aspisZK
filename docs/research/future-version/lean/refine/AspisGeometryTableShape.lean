import AspisGeometryPowers

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase AspisCircleGroupOrder AspisV5FriBitReverse

def geometryRawCM (v : U32 × U32) : aspis_core.field.CM31 := ⟨v.1,v.2⟩

/-- Pure list-shape lookup: no field computation or table evaluation. -/
theorem geometry_block_lookup {α : Type} (pre block post : List α)
    (j : Nat) (hj : j < block.length) :
    (pre ++ block ++ post)[pre.length + j]? = some block[j] := by
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

/-- Concatenating two bit blocks reverses their order. -/
theorem geometry_reverse_append (m n hi lo : Nat) (hlo : lo < 2^m) :
    reverseBits (m+n) (2^m*hi+lo) =
      2^n * reverseBits m lo + reverseBits n hi := by
  induction m generalizing lo with
  | zero =>
    have hl : lo = 0 := by simpa using hlo
    subst lo
    simp [reverseBits]
  | succ m ih =>
    have he : 2^(m+1)*hi = 2*(2^m*hi) := by rw [pow_succ]; ring
    have hmod : (2^(m+1)*hi+lo) % 2 = lo % 2 := by rw [he]; omega
    have hdiv : (2^(m+1)*hi+lo) / 2 = 2^m*hi+lo/2 := by rw [he]; omega
    have hl : lo/2 < 2^m := by rw [pow_succ] at hlo; omega
    rw [show m+1+n = (m+n)+1 by omega, reverseBits, hmod, hdiv, ih (lo/2) hl,
      reverseBits, pow_add]
    ring

/-- The exact 9+9 table-index split. -/
theorem geometry_reverse_split (u : Nat) :
    reverseBits 18 u = 512 * reverseBits 9 (u % 512) +
      reverseBits 9 (u / 512) := by
  have h := geometry_reverse_append 9 9 (u/512) (u%512) (by omega)
  have he : 2^9*(u/512)+u%512 = u := by omega
  rw [he] at h
  exact h

#print axioms geometry_block_lookup
#print axioms geometry_reverse_append
#print axioms geometry_reverse_split
end AspisRefine
