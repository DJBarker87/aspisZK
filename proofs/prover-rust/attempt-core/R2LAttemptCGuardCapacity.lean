import R2LAttemptCGuardEligible
import Mathlib.Data.Fintype.Card

noncomputable section
namespace PTOP.R2L.C
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Pure shape, without a finite-set carrier or lane-dependent tail exclusions. -/
theorem guard_eligible_digits (row lane : Nat)
    (eligible : PTOP.TraceLinkP.eligible row lane) :
    (row < 912 → 13 ≤ row%16) ∧
    (912 ≤ row → row < 1008 → row%4≠2) := by
  unfold PTOP.TraceLinkP.eligible at eligible
  have hif := eligible.2.2.2
  constructor
  · intro h
    rw [if_pos h] at hif
    exact hif
  · intro lo hi
    rw [if_neg (by omega),if_pos hi] at hif
    rcases hif with h | h | ⟨h,_⟩ <;> omega

/-- Three digits per sixteen-row block, three per four-row block, and a
fifteen-row suffix. The index is arithmetic, not a 1023-row computation. -/
def guardEligibleCode (row : Nat) : Nat :=
  if row < 912 then 3*(row/16)+(row%16-13)
  else if row < 1008 then 171+3*((row-912)/4)+(if row%4=3 then 2 else row%4)
  else 243+(row-1008)

theorem guard_eligible_code_bound (row lane : Nat) (bound : row < 1023)
    (eligible : PTOP.TraceLinkP.eligible row lane) : guardEligibleCode row < 258 := by
  have digits := guard_eligible_digits row lane eligible
  unfold guardEligibleCode
  split_ifs <;> omega

/-- Arithmetic injection core. Disjoint region tags prevent cross-region
aliasing; quotient/remainder bounds prevent aliasing within each region. -/
theorem guard_eligible_code_injective (row other lane : Nat)
    (rowBound : row < 1023) (otherBound : other < 1023)
    (hr : PTOP.TraceLinkP.eligible row lane) (hs : PTOP.TraceLinkP.eligible other lane)
    (eq : guardEligibleCode row=guardEligibleCode other) : row=other := by
  have rd := guard_eligible_digits row lane hr
  have sd := guard_eligible_digits other lane hs
  unfold guardEligibleCode at eq
  split_ifs at eq <;> omega

/-- A prefix's actual eligible subtype injects into Fin 258. No concrete
union/range is normalized, and the native builder count still needs binding. -/
theorem guard_eligible_prefix_capacity (lane stop : Nat) (bound : stop ≤ 1023) :
    ((Finset.range stop).filter (fun row => PTOP.TraceLinkP.eligible row lane)).card ≤ 258 := by
  let rows := (Finset.range stop).filter (fun row => PTOP.TraceLinkP.eligible row lane)
  have facts (r : rows) : r.val < 1023 ∧ PTOP.TraceLinkP.eligible r.val lane := by
    have member := r.property
    change r.val∈(Finset.range stop).filter (fun row => PTOP.TraceLinkP.eligible row lane) at member
    rw [Finset.mem_filter,Finset.mem_range] at member
    exact ⟨by omega,member.2⟩
  let index : rows → Fin 258 := fun r =>
    ⟨guardEligibleCode r.val,guard_eligible_code_bound r.val lane (facts r).1 (facts r).2⟩
  have injection : Function.Injective index := by
    intro r s eq
    apply Subtype.ext
    exact guard_eligible_code_injective r.val s.val lane (facts r).1 (facts s).1
      (facts r).2 (facts s).2 (congrArg (fun i : Fin 258 => i.val) eq)
  have cardinal := Fintype.card_le_of_injective index injection
  simpa only [Fintype.card_coe,Fintype.card_fin] using cardinal

#print axioms guard_eligible_digits
#print axioms guard_eligible_code_bound
#print axioms guard_eligible_code_injective
#print axioms guard_eligible_prefix_capacity
end PTOP.R2L.C
end
