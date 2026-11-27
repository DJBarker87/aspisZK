import AspisPrivacyCertificate63_64w1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate58dP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- A finite chronological log fits one physical tape and the shared oracle.
Cache hits retain their physical positions and discard the corresponding draw. -/
def memoFits64 (S : Bytes → Prop) (H : Hash) (tape : Nat → State) :
    (Bytes → Option State) → Nat → List (Bytes × State) → Prop
  | _,_,[] => True
  | own,j,(a,b)::tail =>
    (own a).getD (if S a then H a else tape j) = b ∧
      memoFits64 S H tape (put own a b) (j+1) tail

/-- Any finite native trace satisfying memoFits64 is the actual memo
execution at that tape. ADDED fits_added is a deterministic log equation,
not a randomness or no-collision assumption. -/
theorem memo_eval_fit64 {O : Type} (S : Bytes → Prop) (H native : Hash)
    (tape : Nat → State) (p : Program Bytes State O)
    (own : Bytes → Option State) (j : Nat)
    (fits_added : memoFits64 S H tape own j (eval native p).1) :
    AspisRR.Round146.run false S H (fun _ => none) tape (toCode58 p) own j =
      ((eval native p).1,some (eval native p).2) := by
  induction p generalizing own j with
  | done o => rfl
  | ask a k ih =>
    change (own a).getD (if S a then H a else tape j) = native a ∧
      memoFits64 S H tape (put own a (native a)) (j+1) (eval native (k (native a))).1 at fits_added
    have step := ih (native a) (put own a (native a)) (j+1) fits_added.2
    cases cache_added : own a with
    | none =>
      have answer : (if S a then H a else tape j) = native a := by
        simpa only [cache_added,Option.getD_none] using fits_added.1
      simp only [toCode58,AspisRR.Round146.run,cache_added,Bool.false_eq_true,ite_false,answer,step,eval]
    | some b =>
      have answer : b = native a := by
        simpa only [cache_added,Option.getD_some] using fits_added.1
      have same : put own a (native a) = own := by
        funext z
        by_cases equal_added : z = a
        · subst z; simp only [put,ite_true,cache_added,answer]
        · simp only [put,if_neg equal_added]
      rw [same] at step
      simp only [toCode58,AspisRR.Round146.run,cache_added,answer,step,eval]

#print axioms memo_eval_fit64
end PTOP.AspisPrivacyCertificate62
