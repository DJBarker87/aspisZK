import AspisPrivacyCertificate63_69at

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Receipt indices are literal chronological indices, independently of
read counts or native address values. The ADDED fact is the receipt slot. -/
theorem receipt_slot_index69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) (i : Nat) (r : AttemptReceipt21)
    (slot_added : (callAnswers21 H s fuel start store).2.attempts[i]? = some r) :
    r.index = start+i := by
  induction fuel generalizing start store i with
  | zero => simp [callAnswers21] at slot_added
  | succ n ih =>
    cases outcome_added : (attemptAnswers21 H s start store).2.outcome with
    | refused why =>
      simp only [callAnswers21,outcome_added,prependAttempt21] at slot_added
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at slot_added
        subst r
        rfl
      | succ i =>
        simp only [List.getElem?_cons_succ] at slot_added
        have index_added := ih (start+1) (attemptAnswers21 H s start store).2.store i slot_added
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1] using index_added
    | terminal tag =>
      simp only [callAnswers21,outcome_added,terminalCall21] at slot_added
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at slot_added
        subst r
        rfl
      | succ i => simp at slot_added
    | published pub =>
      simp only [callAnswers21,outcome_added,terminalCall21] at slot_added
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at slot_added
        subst r
        rfl
      | succ i => simp at slot_added

#print axioms receipt_slot_index69
end PTOP.AspisPrivacyCertificate62
