import AspisPrivacyCertificate63t1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The direct memo execution needs only the tape positions it actually
consumes. ADDED same_added names equality on those positions; discarded and
out-of-run positions have no restriction. No collision exclusion is used. -/
theorem memo_consumed_congr64 {O : Type} (S : Bytes → Prop) (H : Hash)
    (U V : Nat → State) (p : Program Bytes State O) :
    ∀ (own : Table Bytes State) (j : Nat),
      (∀ k, ((AspisRR.Round147.trace S H U (toCode58 p) own j)[k]?).map Prod.snd = some true →
        V (j+k) = U (j+k)) →
      AspisRR.Round146.run false S H (fun _ => none) U (toCode58 p) own j =
        AspisRR.Round146.run false S H (fun _ => none) V (toCode58 p) own j := by
  induction p with
  | done o => intro own j same_added; rfl
  | ask a next ih =>
    intro own j same_added
    cases cached : own a with
    | some b =>
      have tail_same : ∀ k,
          ((AspisRR.Round147.trace S H U (toCode58 (next b)) own (j+1))[k]?).map Prod.snd = some true →
          V ((j+1)+k) = U ((j+1)+k) := by
        intro k consumed
        have eq := same_added (k+1) (by
          simpa only [toCode58,AspisRR.Round147.trace,cached,List.getElem?_cons_succ] using consumed)
        simpa only [Nat.add_assoc,Nat.add_comm 1 k] using eq
      have tail := ih b own (j+1) tail_same
      simpa only [toCode58,AspisRR.Round146.run,cached] using
        congrArg (fun r : List (Bytes × State) × Option O => ((a,b)::r.1,r.2)) tail
    | none =>
      let b := if S a then H a else U j
      have answer : (if S a then H a else V j) = b := by
        by_cases shared : S a
        · simp [b, shared]
        · have eq := same_added 0 (by
            simp [toCode58,AspisRR.Round147.trace,cached,shared])
          simpa only [Nat.add_zero,if_neg shared,b] using eq
      have tail_same : ∀ k,
          ((AspisRR.Round147.trace S H U (toCode58 (next b)) (put own a b) (j+1))[k]?).map Prod.snd = some true →
          V ((j+1)+k) = U ((j+1)+k) := by
        intro k consumed
        have eq := same_added (k+1) (by
          simpa only [toCode58,AspisRR.Round147.trace,cached,List.getElem?_cons_succ,b] using consumed)
        simpa only [Nat.add_assoc,Nat.add_comm 1 k] using eq
      have tail := ih b (put own a b) (j+1) tail_same
      simpa only [toCode58,AspisRR.Round146.run,cached,Bool.false_eq_true,ite_false,answer,b] using
        congrArg (fun r : List (Bytes × State) × Option O => ((a,b)::r.1,r.2)) tail

#print axioms memo_consumed_congr64
end PTOP.AspisPrivacyCertificate62
