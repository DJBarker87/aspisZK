import RegistryForestSchedule10

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std ProverAspis

/-!
# Frozen `pin3` Forest Active-Row Set (`214` distinct active rows, `0 ∉`, all `< 1024`)

Computes the deduplicated sorted set of producer/consumer row endpoints of `I2.forestModelRows10`
in an isolated module (only importing `RegistryForestSchedule10`) so `decide` stays well below 4 GiB.
-/

/-- Pure structurally-recursive sorted-dedup insertion on `List Nat`. -/
def insertSortedDedup (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: tl =>
    if x < a then x :: a :: tl
    else if x == a then a :: tl
    else a :: insertSortedDedup x tl

def forestActiveNatSet : List Nat :=
  (I2.forestModelRows10.flatMap (fun x => [x.producer_row.val, x.consumer_row.val])).foldr
    insertSortedDedup []

theorem forestActiveNatSet_length : forestActiveNatSet.length = 214 := by decide
theorem forestActiveNatSet_no0 : 0 ∉ forestActiveNatSet := by decide
theorem forestActiveNatSet_lt : ∀ r ∈ forestActiveNatSet, r < 1024 := by decide

theorem mem_insertSortedDedup (x y : Nat) (l : List Nat) :
    y ∈ insertSortedDedup x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSortedDedup]
  | cons a tl ih =>
    simp only [insertSortedDedup]
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · have hxa : x = a := beq_iff_eq.mp h2
      subst hxa; simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

theorem mem_foldr_insertSortedDedup (l : List Nat) (y : Nat) :
    y ∈ l.foldr insertSortedDedup [] ↔ y ∈ l := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons, mem_insertSortedDedup, ih, List.mem_cons]

private theorem insertSortedDedup_sorted (x : Nat) (l : List Nat)
    (hs : l.Pairwise (· < ·)) :
    (insertSortedDedup x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSortedDedup]
  | cons a tl ih =>
    rw [List.pairwise_cons] at hs
    rcases hs with ⟨ha_lt, htl⟩
    simp only [insertSortedDedup]
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨ha_lt, htl⟩⟩
      rcases List.mem_cons.mp hb with rfl | hbtl
      · exact h1
      · exact Nat.lt_trans h1 (ha_lt b hbtl)
    · exact List.pairwise_cons.mpr ⟨ha_lt, htl⟩
    · have hne : x ≠ a := fun h => h2 (beq_iff_eq.mpr h)
      have ha_lt_x : a < x := by omega
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih htl⟩
      rw [mem_insertSortedDedup] at hb
      rcases hb with rfl | hbtl
      · exact ha_lt_x
      · exact ha_lt b hbtl

private theorem foldr_insertSortedDedup_sorted (l : List Nat) :
    (l.foldr insertSortedDedup []).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    exact insertSortedDedup_sorted a _ ih

theorem forestActiveNatSet_nodup : forestActiveNatSet.Nodup :=
  (foldr_insertSortedDedup_sorted _).imp (fun h => Nat.ne_of_lt h)

/-- Exact frozen-`pin3` M31 mask sample count:
`3773` (cells) `+ 10 * 1024` (10 mask-only columns) `+ 1024 * 4` (`g`) `+ 809 * 4` (`h1_padding`)
`= 21345`, matching `HonestPrelude.stream ... 21345` at `pin3`. -/
theorem pin3_mask_sample_count_eq_21345 :
    3773 + 10 * 1024 + 1024 * 4 + 809 * 4 = 21345 := by
  norm_num

#print axioms forestActiveNatSet_length
#print axioms forestActiveNatSet_no0
#print axioms forestActiveNatSet_lt
#print axioms forestActiveNatSet_nodup
#print axioms pin3_mask_sample_count_eq_21345

end PTOP.R2L.Glue
