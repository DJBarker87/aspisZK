import AspisRRSalt146Family

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt155
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundSalt46 AspisRR.RoundSalt146
open AspisRR.Round89 (cellCount)

theorem tree_log_length (node : NodeAddress) (addr : Nat → Bytes) (H : Bytes → State)
    (n base : Nat) : (eval H (program node addr n base)).1.length = cellCount n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [program, eval_bind, eval, List.length_append, List.length_cons,
      List.length_nil, ih, cellCount]
    omega

theorem opening_slot_bound (n i : Nat) (bound : i < 2^n) :
    (openingSlots n i).1 < cellCount n := by
  induction n generalizing i with
  | zero => simp only [openingSlots, cellCount]; omega
  | succ n ih =>
    by_cases left : i < 2^n
    · simpa only [openingSlots, ite_eq_left left, cellCount] using
        (show (openingSlots n i).1 < cellCount n + cellCount n + 1 from by
          have h := ih i left; omega)
    · have right : i - 2^n < 2^n := by rw [pow_succ] at bound; omega
      simp only [openingSlots, ite_eq_right left, cellCount]
      have h := ih (i-2^n) right
      omega

/-- The retained opening slot is the actual leaf read, at every height.
Only the symbolic height recursion is unfolded. -/
theorem opening_slot_read (node : NodeAddress) (addr : Nat → Bytes)
    (H : Bytes → State) (n base i : Nat) (bound : i < 2^n) :
    (eval H (program node addr n base)).1[(openingSlots n i).1]? =
      some (addr (2^n*base+i), H (addr (2^n*base+i))) := by
  induction n generalizing base i with
  | zero =>
    have iz : i = 0 := by simpa using bound
    subst i
    simp [program, eval, openingSlots]
  | succ n ih =>
    by_cases left : i < 2^n
    · have slot := opening_slot_bound n i left
      have index : 2^n*(2*base)+i = 2^(n+1)*base+i := by rw [pow_succ]; ring
      simp only [program, eval_bind, eval, openingSlots, ite_eq_left left,
        List.getElem?_append, tree_log_length, ite_eq_left slot]
      simpa only [index] using ih (2*base) i left
    · have right : i - 2^n < 2^n := by rw [pow_succ] at bound; omega
      have slot := opening_slot_bound n (i-2^n) right
      have index : 2^n*(2*base+1)+(i-2^n) = 2^(n+1)*base+i := by
        have le : 2^n ≤ i := by omega
        rw [pow_succ]
        nlinarith [Nat.sub_add_cancel le]
      simp only [program, eval_bind, eval, openingSlots, ite_eq_right left,
        List.getElem?_append, tree_log_length]
      rw [ite_eq_right (by omega : ¬ cellCount n + (openingSlots n (i-2^n)).1 < cellCount n)]
      simp only [Nat.add_sub_cancel_left, ite_eq_left slot]
      simpa only [index] using ih (2*base+1) (i-2^n) right

/-- A returned family with its exact retained tree log has the same label in
the selected public opening and in the indexed leaf. -/
theorem opening_label_from_tree (f : Fin 3) (t : FamilyTrace) (H : Bytes → State)
    (tree : t.tree = eval H (program nodeC
      (AspisRR.RoundSalt8.famAddr f.val t.payload (fun j => t.salts[j]?.getD 0)) 18 0))
    (i : Fin 262144) :
    (opening f t i).label =
      H (AspisRR.RoundSalt8.famAddr f.val t.payload (fun j => t.salts[j]?.getD 0) i.val) := by
  have read := opening_slot_read nodeC
    (AspisRR.RoundSalt8.famAddr f.val t.payload (fun j => t.salts[j]?.getD 0))
    H 18 0 i.val i.isLt
  simp only [Nat.mul_zero, Nat.zero_add] at read
  simp only [opening, tree, List.getElem?_map, read, Option.map_some, Option.getD_some]

#print axioms tree_log_length
#print axioms opening_slot_bound
#print axioms opening_slot_read
#print axioms opening_label_from_tree
end AspisRR.RoundSalt155
end
