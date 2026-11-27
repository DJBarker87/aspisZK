import AspisPoolHashRootJoin3
import AspisPoolHashValidate3

/-! A carry invariant retains both the reset prefix and the untouched suffix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem canonical_at3 {N : Usize} (nodes : Array Digest12 N) (i : Usize)
    (canon : CanonicalNodes12 nodes) (bound : i.val < N.val) :
    CanonicalWords11 (nodes[i.val]!) := by
  apply canon
  simp only [Array.getElem!_Nat_eq,getElem!_pos,show i.val < nodes.val.length from by simpa using bound]
  exact List.getElem_mem _

theorem canonical_set3 {N : Usize} (nodes : Array Digest12 N) (i : Usize) (node : Digest12)
    (canon : CanonicalNodes12 nodes) (nc : CanonicalWords11 node) :
    CanonicalNodes12 (Aeneas.Std.Array.set nodes i node) := by
  intro x hx
  simp only [Array.set_val_eq] at hx
  rcases List.mem_or_eq_of_mem_set hx with hm | rfl
  · exact canon x hm
  · exact nc

def CarryShape3 (n : U64) (empty : EmptyRoots12) (original : Frontier12)
    (f : Frontier12) (c : Digest12) (l : Usize) : Prop :=
  CanonicalNodes12 f ∧ CanonicalWords11 c ∧ l.val ≤ 20 ∧
  (∀ i < l.val, bitNat3 n.val i = 1) ∧
  ∀ j : Fin 20, f[j.val]! = if j.val < l.val then empty[j.val]! else original[j.val]!

def carryBody3 (n : U64) (empty : EmptyRoots12) (s : Frontier12 × Digest12 × Usize) :=
  append_one_core_v1_loop.body n empty s.1 s.2.1 s.2.2

theorem carry_loop_frame3 (n : U64) (empty : EmptyRoots12) (f : Frontier12) (c : Digest12) (l : Usize) :
    append_one_core_v1_loop n empty f c l = loop (carryBody3 n empty) (f,c,l) := by
  unfold append_one_core_v1_loop carryBody3
  congr 1

theorem tree_bit_one3 (n : U64) (l : Usize) (bound : l.val < 20) :
    (U64.wrapping_shr n (UScalar.cast .U32 l) &&& (1#u64)) = 1#u64 ↔ bitNat3 n.val l.val = 1 := by
  constructor
  · intro h
    have v := congrArg UScalar.val h
    rw [tree_bit3 n l bound] at v
    exact v
  · intro h
    apply UScalar.eq_of_val_eq
    rw [tree_bit3 n l bound]
    exact h

theorem carry_one_body3 (n : U64) (empty : EmptyRoots12) (f : Frontier12) (c out : Digest12)
    (l : Usize) (bound : l.val < 20) (one : bitNat3 n.val l.val = 1)
    (parent : aspis_statement.pool_v1.format.pool_v1_tree_parent (f[l.val]!) c = .ok out) :
    carryBody3 n empty (f,c,l) = .ok (.cont
      (Aeneas.Std.Array.set f l (empty[l.val]!),out,Usize.wrapping_add l (1#usize))) := by
  obtain ⟨_,fr,rfl⟩ := spec_result (Array.index_usize_spec f l (by scalar_tac))
  obtain ⟨_,er,rfl⟩ := spec_result (Array.index_usize_spec empty l (by scalar_tac))
  obtain ⟨_,up,rfl⟩ := spec_result (Array.update_spec f l (empty[l.val]!) (by scalar_tac))
  have hfr : f[l.val]! = f.val[l.val]'(by simpa using bound) := by
    simp only [Array.getElem!_Nat_eq,getElem!_pos,show l.val < f.val.length from by simpa using bound]
  have her : empty[l.val]! = empty.val[l.val]'(by simp; omega) := by
    simp only [Array.getElem!_Nat_eq,getElem!_pos,show l.val < empty.val.length from by simp; omega]
  rw [her] at up
  rw [hfr] at parent
  unfold carryBody3 append_one_core_v1_loop.body aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  simp only [show l < 20#usize from by scalar_tac,ite_true,lift,bind_ok,
    (tree_bit_one3 n l bound).mpr one,fr,er,parent,up,her]

theorem carry_done_body3 (n : U64) (empty : EmptyRoots12) (f : Frontier12) (c : Digest12)
    (l : Usize) (stop : l.val = 20 ∨ bitNat3 n.val l.val = 0) (bound : l.val ≤ 20) :
    carryBody3 n empty (f,c,l) = .ok (.done (f,c,l)) := by
  unfold carryBody3 append_one_core_v1_loop.body aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  by_cases small : l.val < 20
  · have z : bitNat3 n.val l.val = 0 := stop.resolve_left (by omega)
    have notOne : (U64.wrapping_shr n (UScalar.cast .U32 l) &&& (1#u64)) ≠ 1#u64 := by
      intro h
      have := (tree_bit_one3 n l small).mp h
      omega
    simp only [show l < 20#usize from by scalar_tac,ite_true,lift,bind_ok,notOne,ite_false]
  · simp only [show ¬l < 20#usize from by scalar_tac,ite_false]

#print axioms canonical_at3
#print axioms canonical_set3
#print axioms CarryShape3
#print axioms carry_loop_frame3
#print axioms tree_bit_one3
#print axioms carry_one_body3
#print axioms carry_done_body3
end AspisRefine.PoolHash3
end
