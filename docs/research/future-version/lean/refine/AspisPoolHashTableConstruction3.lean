import AspisPoolHashAppendCoherent3

/-! Success of an empty-root construction is proved by induction. The
induction steps consume checked parent cells, never recurrence reduction. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

def rootComputation3 (seed : Digest12) : Nat → Result Digest12
  | 0 => .ok seed
  | n+1 => do
    let previous ← rootComputation3 seed n
    aspis_statement.pool_v1.format.pool_v1_tree_parent previous previous

def rootPrefix3 (h : Nat → Digest12) (n : Nat) : List Digest12 :=
  (List.range n).map (fun i => h (i+1))

def rootTableConstruction3 (seed : Digest12) : Nat → Result (List Digest12)
  | 0 => .ok []
  | n+1 => do
    let previous ← rootTableConstruction3 seed n
    let next ← rootComputation3 seed (n+1)
    .ok (previous ++ [next])

theorem root_constructs3 (h : Nat → Digest12)
    (cells : ∀ i < 21, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1)))
    (n : Nat) (bound : n ≤ 21) : rootComputation3 (h 0) n = .ok (h n) := by
  induction n with
  | zero => exact Eq.refl _
  | succ n ih =>
    rw [rootComputation3,ih (by omega),bind_ok,cells n (by omega)]

theorem table_constructs3 (h : Nat → Digest12)
    (cells : ∀ i < 21, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1)))
    (n : Nat) (bound : n ≤ 21) : rootTableConstruction3 (h 0) n = .ok (rootPrefix3 h n) := by
  induction n with
  | zero => exact Eq.refl _
  | succ n ih =>
    rw [rootTableConstruction3,ih (by omega),bind_ok,root_constructs3 h cells (n+1) bound,bind_ok]
    congr 1
    simp only [rootPrefix3,List.range_succ,List.map_append,List.map_singleton]

theorem root_prefix_zero3 (h : Nat → Digest12) : ([] : List Digest12) = rootPrefix3 h 0 := by
  simp only [rootPrefix3,List.range_zero,List.map_nil]

theorem root_prefix_extend3 (h : Nat → Digest12) (n : Nat) (xs : List Digest12)
    (previous : xs = rootPrefix3 h n) : xs ++ [h (n+1)] = rootPrefix3 h (n+1) := by
  rw [previous]
  simp only [rootPrefix3,List.range_succ,List.map_append,List.map_singleton]


def constructedEmpty3 (h : Nat → Digest12) : EmptyRoots12 :=
  Array.make 21#usize (rootPrefix3 h 21) (by simp only [rootPrefix3,List.length_map,List.length_range,UScalar.ofNatCore_val_eq])

theorem constructed_empty_at3 (h : Nat → Digest12) (i : Nat) (bound : i < 21) :
    emptyAt3 (constructedEmpty3 h) i = h (i+1) := by
  rw [empty_at_eq3 _ _ bound]
  simp only [constructedEmpty3,Array.make_val,rootPrefix3,List.getElem_map,List.getElem_range]

theorem constructed_empty_canonical3 (h : Nat → Digest12)
    (canonical : ∀ i < 22, CanonicalWords11 (h i)) : CanonicalNodes12 (constructedEmpty3 h) := by
  intro x hx
  change x ∈ (List.range 21).map (fun i => h (i+1)) at hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have less : i < 21 := List.mem_range.mp hi
  exact canonical (i+1) (by omega)

theorem constructed_empty_chain3 (h : Nat → Digest12)
    (cells : ∀ i < 21, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1))) :
    EmptyChain3 (constructedEmpty3 h) := by
  intro i
  rw [constructed_empty_at3 h i.val (by omega),constructed_empty_at3 h (i.val+1) (by omega)]
  exact cells (i.val+1) (by omega)

#print axioms root_prefix_zero3
#print axioms root_prefix_extend3
#print axioms root_constructs3
#print axioms table_constructs3
#print axioms constructed_empty_at3
#print axioms constructed_empty_canonical3
#print axioms constructed_empty_chain3
end AspisRefine.PoolHash3
end
