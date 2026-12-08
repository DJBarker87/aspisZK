import R2LAttemptCGuardCapacity
import R2LAttemptCGuardLaneMatrix

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Number of source-eligible rows strictly before the cursor. -/
def guardPrefixCount (lane stop : Nat) : Nat :=
  ((Finset.range stop).filter (fun row => PTOP.TraceLinkP.eligible row lane)).card

theorem guard_prefix_zero (lane : Nat) : guardPrefixCount lane 0=0 := by
  simp only [guardPrefixCount,Finset.range_zero,Finset.filter_empty,Finset.card_empty]

theorem guard_prefix_succ (lane row : Nat) :
    guardPrefixCount lane (row+1)=guardPrefixCount lane row+
      if PTOP.TraceLinkP.eligible row lane then 1 else 0 := by
  unfold guardPrefixCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases eligible : PTOP.TraceLinkP.eligible row lane
  · rw [if_pos eligible,Finset.card_insert_of_notMem]
    simp only [eligible,ite_true]
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  · simp only [eligible,ite_false,Nat.add_zero]

/-- Capacity is strict before a reached insertion: the current eligible row
also belongs to the next prefix, whose size is at most 258. -/
theorem guard_prefix_insert_bound (lane row : Nat) (bound : row<1023)
    (eligible : PTOP.TraceLinkP.eligible row lane) : guardPrefixCount lane row<258 := by
  have cap := guard_eligible_prefix_capacity lane (row+1) (by omega)
  change guardPrefixCount lane (row+1)≤258 at cap
  rw [guard_prefix_succ,if_pos eligible] at cap
  omega

theorem guard_prefix_monotone (lane : Nat) : Monotone (guardPrefixCount lane) := by
  apply monotone_nat_of_le_succ
  intro row
  rw [guard_prefix_succ]
  omega

/-- Count wrapping is excluded by the prefix bound before the source adds one. -/
theorem guard_prefix_increment (platform : I1.PlatformWord64) (lane row : Nat)
    (count : Usize) (bound : row<1023) (eligible : PTOP.TraceLinkP.eligible row lane)
    (countEq : count.val=guardPrefixCount lane row) :
    (Usize.wrapping_add count 1#usize).val=guardPrefixCount lane (row+1) := by
  have small := guard_prefix_insert_bound lane row bound eligible
  have progress := indexed_usize_progress platform 258 (by decide) count (by
    change count.val<258;omega)
  rw [progress,countEq,guard_prefix_succ,if_pos eligible]

#print axioms guard_prefix_zero
#print axioms guard_prefix_succ
#print axioms guard_prefix_insert_bound
#print axioms guard_prefix_monotone
#print axioms guard_prefix_increment
end PTOP.R2L.C
end
