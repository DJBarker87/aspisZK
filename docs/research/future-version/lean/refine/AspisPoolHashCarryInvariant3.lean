import AspisPoolHashCarryShape3

/-! The strengthened carry loop keeps the information needed at validation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem carry_next_val3 (l : Usize) (bound : l.val < 20) :
    (Usize.wrapping_add l (1#usize)).val = l.val+1 := by
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt]
  · scalar_tac
  · have := (20#usize).hSize
    scalar_tac

theorem carry_shape_step3 (n : U64) (empty : EmptyRoots12) (original f : Frontier12)
    (c out : Digest12) (l : Usize) (inv : CarryShape3 n empty original f c l)
    (ec : CanonicalNodes12 empty) (bound : l.val < 20) (one : bitNat3 n.val l.val = 1)
    (oc : CanonicalWords11 out) :
    CarryShape3 n empty original (Aeneas.Std.Array.set f l (empty[l.val]!)) out
      (Usize.wrapping_add l (1#usize)) := by
  rcases inv with ⟨fc,cc,lb,ones,frame⟩
  refine ⟨canonical_set3 f l _ fc (canonical_at3 empty l ec (by scalar_tac)),oc,?_,?_,?_⟩
  · rw [carry_next_val3 l bound]
    omega
  · intro i hi
    rw [carry_next_val3 l bound] at hi
    by_cases lt : i < l.val
    · exact ones i lt
    · have eq : i = l.val := by omega
      simpa only [eq] using one
  · intro j
    rw [carry_next_val3 l bound]
    by_cases same : l.val = j.val
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨same,by change j.val < f.val.length; simpa using j.isLt⟩]
      simp only [same,show j.val < j.val+1 from by omega,ite_true]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ same,frame j]
      by_cases lower : j.val < l.val
      · simp only [lower,show j.val < l.val+1 from by omega,ite_true]
      · simp only [lower,show ¬j.val < l.val+1 from by omega,ite_false]

theorem carry_shape_loop3 (n : U64) (empty : EmptyRoots12) (original f : Frontier12)
    (c : Digest12) (l : Usize) (ec : CanonicalNodes12 empty)
    (inv : CarryShape3 n empty original f c l) :
    ∃ (outF : Frontier12) (outC : Digest12) (outL : Usize),
      append_one_core_v1_loop n empty f c l = .ok (outF,outC,outL) ∧
      CarryShape3 n empty original outF outC outL ∧
      (outL.val = 20 ∨ bitNat3 n.val outL.val = 0) := by
  by_cases small : l.val < 20
  · by_cases one : bitNat3 n.val l.val = 1
    · obtain ⟨out,parent,oc⟩ := tree_parent_success (f[l.val]!) c
        (canonical_at3 f l inv.1 (by scalar_tac)) inv.2.1
      have body := carry_one_body3 n empty f c out l small one parent
      have next := carry_shape_step3 n empty original f c out l inv ec small one oc
      obtain ⟨of,oc,ol,success,properties,stop⟩ := carry_shape_loop3 n empty original
        (Aeneas.Std.Array.set f l (empty[l.val]!)) out (Usize.wrapping_add l (1#usize)) ec next
      refine ⟨of,oc,ol,?_,properties,stop⟩
      rw [carry_loop_frame3,loop_cont3 _ _ _ body,←carry_loop_frame3,success]
    · have mod := Nat.mod_lt (n.val/2^l.val) (by decide : 0 < 2)
      have zero : bitNat3 n.val l.val = 0 := by unfold bitNat3 at *; omega
      refine ⟨f,c,l,?_,inv,Or.inr zero⟩
      rw [carry_loop_frame3]
      exact loop_done3 _ _ _ (carry_done_body3 n empty f c l (Or.inr zero) inv.2.2.1)
  · have endLevel : l.val = 20 := by have := inv.2.2.1; omega
    refine ⟨f,c,l,?_,inv,Or.inl endLevel⟩
    rw [carry_loop_frame3]
    exact loop_done3 _ _ _ (carry_done_body3 n empty f c l (Or.inl endLevel) inv.2.2.1)
termination_by 20-l.val
decreasing_by
  rw [carry_next_val3 l small]
  omega

theorem carry_from_zero3 (n : U64) (empty : EmptyRoots12) (f : Frontier12) (leaf : Digest12)
    (ec : CanonicalNodes12 empty) (fc : CanonicalNodes12 f) (lc : CanonicalWords11 leaf) :
    ∃ (outF : Frontier12) (outC : Digest12) (outL : Usize),
      append_one_core_v1_loop n empty f leaf (0#usize) = .ok (outF,outC,outL) ∧
      CarryShape3 n empty f outF outC outL ∧ (outL.val = 20 ∨ bitNat3 n.val outL.val = 0) := by
  apply carry_shape_loop3 n empty f f leaf (0#usize) ec
  refine ⟨fc,lc,by scalar_tac,?_,?_⟩
  · intro i hi
    scalar_tac
  · intro j
    simp only [UScalar.ofNatCore_val_eq,Nat.not_lt_zero,ite_false]

#print axioms carry_next_val3
#print axioms carry_shape_step3
#print axioms carry_shape_loop3
#print axioms carry_from_zero3
end AspisRefine.PoolHash3
end
