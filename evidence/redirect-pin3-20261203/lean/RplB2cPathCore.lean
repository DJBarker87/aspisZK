import Mathlib.Data.Finset.Card
import RplB2cTree
set_option autoImplicit false
namespace ManySpend.Rpl.B2c
open AspisRR.BlitzB2cW2
variable {A D : Type}

def path (a : A) (siblings : Nat → D) : (n : Nat) → Nat → Opening A D n
  | 0, _ => .leaf a
  | n+1, pos => if pos < 2^n then .left (path a siblings n pos) (siblings n)
    else .right (siblings n) (path a siblings n (pos-2^n))

theorem path_position (a : A) (siblings : Nat → D) (n pos : Nat) (bound : pos < 2^n) :
    (path a siblings n pos).position = pos := by
  induction n generalizing pos with
  | zero =>
    have h : pos = 0 := by simpa using bound
    subst pos
    rfl
  | succ n ih =>
    by_cases h : pos < 2^n
    · simpa only [path, if_pos h, Opening.position] using ih pos h
    · have b : pos-2^n < 2^n := by rw [Nat.pow_succ] at bound; omega
      simp only [path, if_neg h, Opening.position, ih _ b]
      omega

/-- Number of distinct positions is bounded by occurrences, duplicates allowed. -/
theorem positions_card {n : Nat} (own : List (Opening A D n)) (h : own.length ≤ 22) :
    (own.map Opening.position).toFinset.card ≤ 22 := by
  exact (List.toFinset_card_le _).trans (by simpa only [List.length_map] using h)

/-- Both paths and subtrees use the same absolute coordinate at each height. -/
def buildPartial (labels : Nat → Nat → D) (occupied : Nat → Nat → Bool) :
    (n : Nat) → Nat → PartialTree D n
  | 0, k => if occupied 0 k then .leaf (labels 0 k) else .sealed (labels 0 k)
  | n+1, k => if occupied (n+1) k then
      .branch (labels (n+1) k) (buildPartial labels occupied n (2*k))
        (buildPartial labels occupied n (2*k+1))
    else .sealed (labels (n+1) k)

theorem partial_root (labels : Nat → Nat → D) (occupied : Nat → Nat → Bool)
    (n k : Nat) : (buildPartial labels occupied n k).root = labels n k := by
  cases n <;> simp only [buildPartial] <;> split <;> rfl

/-- A structural frontier witness is an unexpanded coordinate, at some height. -/
theorem partial_frontier (labels : Nat → Nat → D) (occupied : Nat → Nat → Bool)
    (n k : Nat) : ∀ d ∈ (buildPartial labels occupied n k).frontier,
    ∃ level index, level ≤ n ∧ occupied level index = false ∧ d = labels level index := by
  induction n generalizing k with
  | zero =>
    intro d hd
    by_cases h : occupied 0 k = true
    · simp [buildPartial, h, PartialTree.frontier] at hd
    · have hf : occupied 0 k = false := Bool.eq_false_iff.mpr h
      simp only [buildPartial, hf, Bool.false_eq_true, if_false, PartialTree.frontier,
        List.mem_singleton] at hd
      exact ⟨0,k,le_refl _,hf,hd⟩
  | succ n ih =>
    intro d hd
    by_cases h : occupied (n+1) k = true
    · simp only [buildPartial, h, if_true, PartialTree.frontier, List.mem_append] at hd
      rcases hd with hl | hr
      · obtain ⟨l,i,hle,ho,he⟩ := ih _ d hl
        exact ⟨l,i,Nat.le_step hle,ho,he⟩
      · obtain ⟨l,i,hle,ho,he⟩ := ih _ d hr
        exact ⟨l,i,Nat.le_step hle,ho,he⟩
    · have hf : occupied (n+1) k = false := Bool.eq_false_iff.mpr h
      simp only [buildPartial, hf, Bool.false_eq_true, if_false, PartialTree.frontier,
        List.mem_singleton] at hd
      exact ⟨n+1,k,le_refl _,hf,hd⟩

/-- Only sealed labels affect the frontier; expanded oracle answers are irrelevant. -/
theorem partial_frontier_congr (before after : Nat → Nat → D)
    (occupied : Nat → Nat → Bool)
    (unchanged : ∀ n k, occupied n k = false → after n k = before n k) (n k : Nat) :
    (buildPartial after occupied n k).frontier = (buildPartial before occupied n k).frontier := by
  induction n generalizing k with
  | zero =>
    by_cases h : occupied 0 k = true
    · simp [buildPartial, h, PartialTree.frontier]
    · have hf : occupied 0 k = false := Bool.eq_false_iff.mpr h
      simp [buildPartial, hf, PartialTree.frontier, unchanged _ _ hf]
  | succ n ih =>
    by_cases h : occupied (n+1) k = true
    · simp [buildPartial, h, PartialTree.frontier, ih]
    · have hf : occupied (n+1) k = false := Bool.eq_false_iff.mpr h
      simp [buildPartial, hf, PartialTree.frontier, unchanged _ _ hf]

/-- Local receipts suffice for the structural Recorded obligation. -/
theorem partial_recorded (node : D → D → A) (log : List (A × D))
    (labels : Nat → Nat → D) (occupied : Nat → Nat → Bool)
    (receipts : ∀ n k, occupied (n+1) k = true →
      (node (labels n (2*k)) (labels n (2*k+1)), labels (n+1) k) ∈ log)
    (n k : Nat) : (buildPartial labels occupied n k).Recorded node log := by
  induction n generalizing k with
  | zero => simp only [buildPartial]; split <;> trivial
  | succ n ih =>
    by_cases h : occupied (n+1) k = true
    · simp only [buildPartial, h, if_true, PartialTree.Recorded, partial_root]
      exact ⟨receipts _ _ h, ih _, ih _⟩
    · simp only [buildPartial, h, if_false, PartialTree.Recorded]
      trivial

#print axioms partial_frontier_congr
#print axioms partial_recorded
#print axioms path_position
#print axioms positions_card
#print axioms partial_root
#print axioms partial_frontier
end ManySpend.Rpl.B2c
