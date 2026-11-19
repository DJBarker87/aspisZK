import AspisPoolHashCarryInvariant3

/-! The carry's preserved prefix and suffix imply the next frontier shape. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem frontier_shape_iff3 (n : U64) (f : Frontier12) (empty : EmptyRoots12) :
    FrontierShape12 n f empty ↔ ∀ j : Fin 20, bitNat3 n.val j.val = 0 → f[j.val]! = empty[j.val]! := by
  have fb (j : Fin 20) : j.val < f.val.length := by simpa using j.isLt
  have eb (j : Fin 20) : j.val < empty.val.length := by simp; omega
  constructor
  · intro shape j zero
    have eq := shape j zero
    simpa only [Array.getElem!_Nat_eq,getElem!_pos,fb j,eb j,
      List.getElem?_eq_getElem (fb j),List.getElem?_eq_getElem (eb j),Option.some.injEq] using eq
  · intro shape j zero
    have eq := shape j zero
    simpa only [Array.getElem!_Nat_eq,getElem!_pos,fb j,eb j,
      List.getElem?_eq_getElem (fb j),List.getElem?_eq_getElem (eb j),Option.some.injEq] using eq

theorem frontier_after_stop3 (n next : U64) (empty : EmptyRoots12) (original f : Frontier12)
    (c : Digest12) (l : Usize) (shape : FrontierShape12 n original empty)
    (inv : CarryShape3 n empty original f c l) (small : l.val < 20)
    (stop : bitNat3 n.val l.val = 0) (nv : next.val = n.val+1) :
    FrontierShape12 next (Aeneas.Std.Array.set f l c) empty := by
  apply (frontier_shape_iff3 _ _ _).mpr
  intro j zero
  have bits := trailing_increment3 l.val n.val inv.2.2.2.1 stop j.val
  rw [←nv] at bits
  have ne : l.val ≠ j.val := by
    intro eq
    have b := bits
    simp only [←eq,Nat.lt_irrefl,ite_false,ite_true] at b
    rw [←eq,b] at zero
    contradiction
  rw [Array.getElem!_Nat_set_ne _ _ _ _ ne,inv.2.2.2.2 j]
  by_cases lower : j.val < l.val
  · simp only [lower,ite_true]
  · simp only [lower,ite_false,show j.val ≠ l.val from Ne.symm ne] at bits ⊢
    exact (frontier_shape_iff3 _ _ _).mp shape j (by rw [←bits]; exact zero)

theorem nonfull_after_stop3 (n : U64) (l : Usize) (bound : n.val < 2^20)
    (small : l.val < 20) (ones : ∀ i < l.val, bitNat3 n.val i = 1)
    (stop : bitNat3 n.val l.val = 0) : n.val+1 < 2^20 := by
  have bit := trailing_increment3 l.val n.val ones stop l.val
  simp only [Nat.lt_irrefl,ite_false,ite_true] at bit
  have zero := bit_below_pow3 20 l.val small
  by_contra h
  have full : n.val+1 = 2^20 := by omega
  rw [full] at bit
  omega

theorem full_after_carry3 (n : U64) (l : Usize) (bound : n.val < 2^20)
    (endLevel : l.val = 20) (ones : ∀ i < l.val, bitNat3 n.val i = 1) : n.val+1 = 2^20 := by
  have low := low_ones_mod3 n.val l.val ones
  rw [endLevel,Nat.mod_eq_of_lt bound] at low
  omega

theorem frontier_after_full3 (n next : U64) (empty : EmptyRoots12) (original f : Frontier12)
    (c : Digest12) (l : Usize) (inv : CarryShape3 n empty original f c l) (endLevel : l.val = 20) :
    FrontierShape12 next f empty := by
  apply (frontier_shape_iff3 _ _ _).mpr
  intro j _
  have frame := inv.2.2.2.2 j
  rw [if_pos (by omega : j.val < l.val)] at frame
  exact frame

#print axioms frontier_shape_iff3
#print axioms frontier_after_stop3
#print axioms nonfull_after_stop3
#print axioms full_after_carry3
#print axioms frontier_after_full3
end AspisRefine.PoolHash3
end
