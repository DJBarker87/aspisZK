import AspisPrivacyCertificate63_66i

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Consumption reconstructed from a literal log. No probabilistic premise. -/
def logConsumed66 (S : Bytes → Prop) : Table Bytes State → List (Bytes × State) → List Bool
  | _,[] => []
  | own,(a,b)::tail => decide (own a = none ∧ ¬S a) :: logConsumed66 S (put own a b) tail

/-- A fitting native log determines the direct reader's actual consumption.
The sole ADDED antecedent is the deterministic fit relation. -/
theorem trace_fits66 {O : Type} (S : Bytes → Prop) (H native : Hash)
    (U : Nat → State) (p : Program Bytes State O) :
    ∀ (own : Table Bytes State) (j : Nat),
      memoFits64 S H U own j (eval native p).1 →
      (AspisRR.Round147.trace S H U (toCode58 p) own j).map Prod.snd =
        logConsumed66 S own (eval native p).1 := by
  induction p with
  | done o => intro own j fits_added; rfl
  | ask a k ih =>
    intro own j fits_added
    change (own a).getD (if S a then H a else U j) = native a ∧
      memoFits64 S H U (put own a (native a)) (j+1) (eval native (k (native a))).1 at fits_added
    have step := ih (native a) (put own a (native a)) (j+1) fits_added.2
    cases cached : own a with
    | none =>
      have answer : (if S a then H a else U j) = native a := by
        simpa only [cached,Option.getD_none] using fits_added.1
      simpa only [toCode58,AspisRR.Round147.trace,cached,answer,eval,logConsumed66,
        List.map_cons,step,decide_true,true_and] using congrArg (List.cons (decide (¬S a))) step
    | some b =>
      have answer : b = native a := by simpa only [cached,Option.getD_some] using fits_added.1
      have same : put own a (native a) = own := by
        funext z
        by_cases equal_added : z = a
        · subst z; simp only [put,ite_true,cached,answer]
        · simp only [put,if_neg equal_added]
      rw [same] at step
      simp only [toCode58,AspisRR.Round147.trace,cached,answer,eval,logConsumed66,
        List.map_cons,same,step,Option.some_ne_none,and_false,false_and,decide_false]

/-- Pure trace extension: changing only the terminal emission retains every
mode and consumption flag of the native original call. -/
theorem trace_outputProgram66 {O P : Type} (S : Bytes → Prop) (H : Hash) (U : Nat → State)
    (p : Code33 O) : ∀ (emit : Trace62 × O → P) (own : Table Bytes State) (j : Nat),
    AspisRR.Round147.trace S H U (toCode58 (erase33 (outputProgram62 p emit))) own j =
      AspisRR.Round147.trace S H U (toCode58 (erase33 p)) own j := by
  induction p with
  | done o => intro emit own j; rw [outputProgram_done62]; rfl
  | ask ra k ih =>
    intro emit own j
    rw [outputProgram_ask62]
    simp only [erase33,toCode58,AspisRR.Round147.trace]
    cases cached : own ra.2 <;> simp only [cached,ih]

#print axioms trace_fits66
#print axioms trace_outputProgram66
end PTOP.AspisPrivacyCertificate62
