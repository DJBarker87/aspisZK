import AspisPrivacyCertificate63_68bc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- The chronological log of the actual direct memo reader fits its tape.
This includes cached occurrences, which discard that slot's fresh draw. -/
theorem direct_log_fits68 {O : Type} (S : Bytes → Prop) (H : Hash) (U : Nat → State)
    (p : Program Bytes State O) (own : Bytes → Option State) (i : Nat) :
    memoFits64 S H U own i
      (AspisRR.Round146.run false S H (fun _ => none) U (toCode58 p) own i).1 := by
  induction p generalizing own i with
  | done o => trivial
  | ask a k ih =>
    cases cached_added : own a with
    | none =>
      simp only [toCode58,AspisRR.Round146.run,cached_added,Bool.false_eq_true,ite_false,memoFits64,Option.getD_none]
      exact ⟨trivial,ih _ _ _⟩
    | some b =>
      have same_added : put own a b = own := by
        funext z
        by_cases equal_added : z = a
        · subst z; simp [put,cached_added]
        · simp [put,equal_added]
      simp only [toCode58,AspisRR.Round146.run,cached_added,memoFits64,Option.getD_some]
      exact ⟨trivial,by rw [same_added]; exact ih _ _ _⟩

/-- Extract the exact value at one chronological slot from a fitting log.
The prefix cache is explicit, so rereads are compared through their producer. -/
theorem fitting_slot_value68 (S : Bytes → Prop) (H : Hash) (U : Nat → State)
    (log : List (Bytes × State)) (own : Bytes → Option State) (i j : Nat) (a : Bytes) (b : State)
    (fits_added : memoFits64 S H U own i log) (slot_added : log[j]? = some (a,b)) :
    (cacheAfter67 own (log.take j) a).getD (if S a then H a else U (i+j)) = b := by
  induction log generalizing own i j with
  | nil => simp at slot_added
  | cons e es ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at slot_added
      subst e
      simpa only [cacheAfter67,List.take_zero,Nat.add_zero] using fits_added.1
    | succ j =>
      simp only [List.getElem?_cons_succ] at slot_added
      have tail_added := ih (put own e.1 e.2) (i+1) j fits_added.2 slot_added
      simpa only [List.take_succ_cons,cacheAfter67,put_update67,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail_added

#print axioms direct_log_fits68
#print axioms fitting_slot_value68
end PTOP.AspisPrivacyCertificate62
