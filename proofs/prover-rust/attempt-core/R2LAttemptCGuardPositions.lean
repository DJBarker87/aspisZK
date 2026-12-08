import R2LAttemptCGuardPrefix

noncomputable section
namespace PTOP.R2L.C
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Every populated column position has exactly an eligible source row;
existence is symbolic induction on the prefix, not a concrete enumeration. -/
theorem guard_prefix_position (lane stop index : Nat) (bound : index<guardPrefixCount lane stop) :
    ∃ row,row<stop ∧ PTOP.TraceLinkP.eligible row lane ∧ guardPrefixCount lane row=index := by
  induction stop with
  | zero => rw [guard_prefix_zero] at bound;omega
  | succ stop ih =>
    by_cases earlier : index<guardPrefixCount lane stop
    · obtain ⟨row,hr,eligible,eq⟩ := ih earlier
      exact ⟨row,by omega,eligible,eq⟩
    · have step := guard_prefix_succ lane stop
      by_cases eligible : PTOP.TraceLinkP.eligible stop lane
      · rw [if_pos eligible] at step
        exact ⟨stop,by omega,eligible,by omega⟩
      · rw [if_neg eligible,Nat.add_zero] at step
        omega

/-- Prefix positions preserve order strictly on eligible rows. -/
theorem guard_prefix_order (lane r s : Nat)
    (hr : PTOP.TraceLinkP.eligible r lane) (hs : PTOP.TraceLinkP.eligible s lane) :
    guardPrefixCount lane r<guardPrefixCount lane s ↔ r<s := by
  have strict (a b : Nat) (ha : PTOP.TraceLinkP.eligible a lane) (ab : a<b) :
      guardPrefixCount lane a<guardPrefixCount lane b := by
    have h := guard_prefix_monotone lane (show a+1 ≤ b by omega)
    rw [guard_prefix_succ,if_pos ha] at h
    omega
  constructor
  · intro h
    by_contra hn
    by_cases same : r=s
    · subst r;omega
    · have h1 := strict s r hs (by omega)
      omega
  · exact strict r s hr

theorem guard_prefix_position_unique (lane r s : Nat)
    (hr : PTOP.TraceLinkP.eligible r lane) (hs : PTOP.TraceLinkP.eligible s lane)
    (eq : guardPrefixCount lane r=guardPrefixCount lane s) : r=s := by
  by_contra different
  rcases lt_or_gt_of_ne different with h | h
  · have := (guard_prefix_order lane r s hr hs).2 h;omega
  · have := (guard_prefix_order lane s r hs hr).2 h;omega

#print axioms guard_prefix_position
#print axioms guard_prefix_order
#print axioms guard_prefix_position_unique
end PTOP.R2L.C
end
