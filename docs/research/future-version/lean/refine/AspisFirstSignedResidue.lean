import AspisFirstSigned
import AspisFirstLazyBounds

namespace AspisRefine
open AspisV8R15.ExactTowerBase

/-- The nonnegative integer sums used by the tight kernel represent exactly
the source's four field signed combinations. All subtraction domains are
proved from the canonical input bounds. -/
theorem first_signed_residue (a b c d : Nat)
    (ha : a < P) (hb : b < P) (hc : c < P) (hd : d < P) (k : Fin 4) :
    (firstSignedNat a b c d k : M31Exact) =
      firstSigned (a : M31Exact) (b : M31Exact) (c : M31Exact) (d : M31Exact) k := by
  obtain ⟨hx,hy,hw,hxy,_⟩ := first_signed_bounds a b c d ha hb hc hd
  have hp : ((2147483647 : Nat) : M31Exact) = 0 := ZMod.natCast_self P
  rcases k with ⟨k,hk⟩
  interval_cases k <;>
    simp only [firstSignedNat,firstSigned,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub hx,Nat.cast_sub hy,Nat.cast_sub hw,Nat.cast_sub hxy,hp] <;> ring

theorem first_signed_fold_residue (a b c d : Nat)
    (ha : a < P) (hb : b < P) (hc : c < P) (hd : d < P) (k : Fin 4) :
    (mersenneFold (firstSignedNat a b c d k) : M31Exact) =
      firstSigned (a : M31Exact) (b : M31Exact) (c : M31Exact) (d : M31Exact) k := by
  rw [mersenneFold_residue]
  exact first_signed_residue a b c d ha hb hc hd k

#print axioms first_signed_residue
#print axioms first_signed_fold_residue
end AspisRefine
