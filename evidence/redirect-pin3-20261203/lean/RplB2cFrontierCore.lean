import RplB2cPathCore
set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.Rpl.B2c
open AspisRR.BlitzB2cW2
variable {D : Type}

def occupied (xs : List Nat) (n k : Nat) : Bool := decide (∃ j ∈ xs, j / 2^n = k)

def sibling (k : Nat) : Nat := if k % 2 = 0 then k+1 else k-1

def siblingTargets (xs : List Nat) (labels : Nat → Nat → D) (height : Nat) : List D :=
  xs.flatMap fun j => (List.range height).map fun n => labels n (sibling (j / 2^n))

theorem siblingTargets_length (xs : List Nat) (labels : Nat → Nat → D) (height : Nat) :
    (siblingTargets xs labels height).length = xs.length * height := by
  induction xs with
  | nil => simp [siblingTargets]
  | cons x xs ih => simp [siblingTargets, List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm] at *

/-- Every sealed frontier coordinate has an expanded immediate parent. -/
theorem partial_frontier_edge (labels : Nat → Nat → D) (occ : Nat → Nat → Bool)
    (n k : Nat) (parent : occ (n+1) (k/2) = true) :
    ∀ d ∈ (buildPartial labels occ n k).frontier,
    ∃ level index, level ≤ n ∧ occ level index = false ∧
      occ (level+1) (index/2) = true ∧ d = labels level index := by
  induction n generalizing k with
  | zero =>
    intro d hd
    by_cases h : occ 0 k = true
    · simp [buildPartial, h, PartialTree.frontier] at hd
    · have hf : occ 0 k = false := Bool.eq_false_iff.mpr h
      simp only [buildPartial, hf, Bool.false_eq_true, if_false, PartialTree.frontier,
        List.mem_singleton] at hd
      exact ⟨0,k,le_refl _,hf,parent,hd⟩
  | succ n ih =>
    intro d hd
    by_cases h : occ (n+1) k = true
    · simp only [buildPartial, h, if_true, PartialTree.frontier, List.mem_append] at hd
      rcases hd with hl | hr
      · obtain ⟨l,i,hle,ho,hp,he⟩ := ih (2*k) (by simpa using h) d hl
        exact ⟨l,i,Nat.le_succ_of_le hle,ho,hp,he⟩
      · obtain ⟨l,i,hle,ho,hp,he⟩ := ih (2*k+1) (by rw [show (2*k+1)/2 = k by omega]; exact h) d hr
        exact ⟨l,i,Nat.le_succ_of_le hle,ho,hp,he⟩
    · have hf : occ (n+1) k = false := Bool.eq_false_iff.mpr h
      simp only [buildPartial, hf, Bool.false_eq_true, if_false, PartialTree.frontier,
        List.mem_singleton] at hd
      exact ⟨n+1,k,le_refl _,hf,parent,hd⟩

/-- A vacant child of an occupied parent is the sibling of an opened path. -/
theorem vacant_is_sibling (xs : List Nat) (n k : Nat)
    (empty : occupied xs n k = false) (parent : occupied xs (n+1) (k/2) = true) :
    ∃ j ∈ xs, k = sibling (j / 2^n) := by
  obtain ⟨j,hj,hp⟩ : ∃ j ∈ xs, j / 2^(n+1) = k/2 := by simpa [occupied] using parent
  have ne : j / 2^n ≠ k := by
    intro eq
    have yes : occupied xs n k = true := by simp only [occupied, decide_eq_true_eq]; exact ⟨j,hj,eq⟩
    rw [empty] at yes
    cases yes
  have halves : (j / 2^n) / 2 = k/2 := by
    simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ] using hp
  refine ⟨j,hj,?_⟩
  unfold sibling
  split <;> omega

theorem frontier_in_siblingTargets (xs : List Nat) (labels : Nat → Nat → D)
    (n k height : Nat) (depth : n < height)
    (parent : occupied xs (n+1) (k/2) = true) :
    ∀ d ∈ (buildPartial labels (occupied xs) n k).frontier,
      d ∈ siblingTargets xs labels height := by
  intro d hd
  obtain ⟨level,index,hle,empty,hparent,rfl⟩ := partial_frontier_edge labels (occupied xs) n k parent d hd
  obtain ⟨j,hj,hindex⟩ := vacant_is_sibling xs level index empty hparent
  exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr
    ⟨level,List.mem_range.mpr (Nat.lt_of_le_of_lt hle depth),by rw [hindex]⟩⟩

#print axioms siblingTargets_length
#print axioms partial_frontier_edge
#print axioms vacant_is_sibling
#print axioms frontier_in_siblingTargets
end ManySpend.Rpl.B2c
