import AspisPoolHashTraceSteps3
import AspisPoolHashCarryResult3

/-! The proposed unrestricted-append input uses a deliberately incoherent
empty-root array. The counterexample is closed only by the checked cells. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

def badAt3 (h : Nat → Digest12) (i : Nat) := if i < 19 then h i else h 0
def badFrontier3 (h : Nat → Digest12) : Frontier12 := Array.make 20#usize
  (List.ofFn (fun i : Fin 20 => badAt3 h i.val)) (by simp)
def badEmpty3 (h : Nat → Digest12) : EmptyRoots12 := Array.make 21#usize
  (List.ofFn (fun i : Fin 21 => badAt3 h i.val)) (by simp)
def nextFrontier3 (h : Nat → Digest12) : Frontier12 :=
  Aeneas.Std.Array.set (badFrontier3 h) (19#usize) (h 19)

theorem bad_frontier_at3 (h : Nat → Digest12) (i : Nat) (bound : i < 20) :
    (badFrontier3 h)[i]! = badAt3 h i := by
  simp only [badFrontier3,Array.getElem!_Nat_eq,Array.make_val,getElem!_pos,
    List.length_ofFn,bound,List.getElem_ofFn]

theorem bad_empty_at3 (h : Nat → Digest12) (i : Nat) (bound : i < 21) :
    (badEmpty3 h)[i]! = badAt3 h i := by
  simp only [badEmpty3,Array.getElem!_Nat_eq,Array.make_val,getElem!_pos,
    List.length_ofFn,bound,List.getElem_ofFn]

theorem bad_empty_read3 (h : Nat → Digest12) (i : Nat) (bound : i < 21) :
    emptyAt3 (badEmpty3 h) i = badAt3 h i := by
  rw [empty_at_eq3 _ _ bound]
  simp only [badEmpty3,Array.make_val,List.getElem_ofFn]

theorem next_frontier_at3 (h : Nat → Digest12) (i : Nat) (bound : i < 20) :
    (nextFrontier3 h)[i]! = h i := by
  unfold nextFrontier3
  by_cases same : 19 = i
  · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨by simpa using same,by change i < (badFrontier3 h).val.length; simpa using bound⟩]
    rw [same]
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by simpa using same),bad_frontier_at3 h i bound]
    simp only [badAt3,show i < 19 from by omega,ite_true]

theorem bad_frontier_canonical3 (h : Nat → Digest12) (hc : ∀ i < 20, CanonicalWords11 (h i)) :
    CanonicalNodes12 (badFrontier3 h) := by
  intro x hx
  change x ∈ List.ofFn (fun i : Fin 20 => badAt3 h i.val) at hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  unfold badAt3
  split
  · exact hc i.val i.isLt
  · exact hc 0 (by decide)

theorem bad_empty_canonical3 (h : Nat → Digest12) (hc : ∀ i < 20, CanonicalWords11 (h i)) :
    CanonicalNodes12 (badEmpty3 h) := by
  intro x hx
  change x ∈ List.ofFn (fun i : Fin 21 => badAt3 h i.val) at hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  unfold badAt3
  split
  · exact hc i.val (by omega)
  · exact hc 0 (by decide)

theorem bad_initial_shape3 (h : Nat → Digest12) :
    FrontierShape12 (524287#u64) (badFrontier3 h) (badEmpty3 h) := by
  apply (frontier_shape_iff3 _ _ _).mpr
  intro j _
  rw [bad_frontier_at3 h j.val j.isLt,bad_empty_at3 h j.val (by omega)]

theorem bad_next_shape3 (h : Nat → Digest12) :
    FrontierShape12 (524288#u64) (nextFrontier3 h) (badEmpty3 h) := by
  apply (frontier_shape_iff3 _ _ _).mpr
  intro j zero
  have less : j.val < 19 := by
    by_contra h
    have last : j.val = 19 := by omega
    rw [last] at zero
    norm_num [bitNat3,UScalar.ofNatCore_val_eq] at zero
  rw [next_frontier_at3 h j.val j.isLt,bad_empty_at3 h j.val (by omega)]
  simp only [badAt3,less,ite_true]

#print axioms bad_frontier_at3
#print axioms bad_empty_at3
#print axioms bad_empty_read3
#print axioms next_frontier_at3
#print axioms bad_frontier_canonical3
#print axioms bad_empty_canonical3
#print axioms bad_initial_shape3
#print axioms bad_next_shape3
end AspisRefine.PoolHash3
end
