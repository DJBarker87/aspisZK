import CausalAttempt7

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

structure CallInputs7 (C D : Type) where
  data : Nat → AttemptData
  publicInput : Public
  history : History
  helper : Semantic.Helper
  padding : Semantic.Padding
  encodeC2 : Semantic.EncodeC2
  maskSum : Semantic.MaskSum
  arith4 : Arith4 C
  arith5 : Arith5 D
  pass : PublicChallenges7 → Bool

def runAttempt7 {C D : Type} (s : CallInputs7 C D) (k : Nat) (store : Store) :
    Program Bytes State AttemptResult7 :=
  attemptCode s.data k store s.publicInput s.history s.helper s.padding
    s.encodeC2 s.maskSum s.arith4 s.arith5 s.pass

inductive CallOutcome7 where
  | exhausted
  | invalidPublic
  | published (attempt : Nat) (publication : Publication)
  | privateCheckFailed (why : PrivateFailure7)
  | environment (why : Environment7)

structure AttemptReceipt7 where
  index : Nat
  reads : List (Bytes × State)
  result : AttemptResult7

structure CallResult7 where
  store : Store
  outcome : CallOutcome7
  attempts : List AttemptReceipt7

def terminalCall7 (k : Nat) (rs : List (Bytes × State)) (r : AttemptResult7) : CallResult7 :=
  ⟨r.store,match r.outcome with
    | .refused _ => .exhausted
    | .published p => .published k p
    | .privateCheckFailed why => .privateCheckFailed why
    | .environment why => .environment why,
   [⟨k,rs,r⟩]⟩

def prependAttempt7 (k : Nat) (rs : List (Bytes × State)) (r : AttemptResult7)
    (tail : CallResult7) : CallResult7 :=
  {tail with attempts := ⟨k,rs,r⟩ :: tail.attempts}

/-- Recursion is on fuel. The only value fed from a refused attempt into the
next attempt's program is the updated nonce store. No previous oracle, transcript,
mask, salt or derived secret is an input of runAttempt7. -/
def callCode {C D : Type} (s : CallInputs7 C D) :
    Nat → Nat → Store → Program Bytes State CallResult7
  | 0,_,store => .done ⟨store,.exhausted,[]⟩
  | n+1,k,store => bind (record (runAttempt7 s k store)) fun r =>
      match r.2.outcome with
      | .refused _ => bind (callCode s n (k+1) r.2.store) fun tail =>
          .done (prependAttempt7 k r.1 r.2 tail)
      | _ => .done (terminalCall7 k r.1 r.2)

def honestCall {C D : Type} (s : CallInputs7 C D) (store : Store) :
    Program Bytes State CallResult7 := callCode s 8 0 store

def honestCallGuarded {C D : Type} (s : CallInputs7 C D) (store : Store) :
    Program Bytes State CallResult7 :=
  if sourcePublicCheck s.publicInput then honestCall s store
  else .done ⟨store,.invalidPublic,[]⟩

/-- Answer-indexed attempt expression. honestCode6_full_closed expands its only
prefix evaluator into the slice3 equation, SumPath4, and closedOpening6. -/
def closedAttempt7 {C D : Type} (H : Hash) (s : CallInputs7 C D) (k : Nat) (store : Store) :
    List (Bytes × State) × AttemptResult7 :=
  let d := attemptData7 s.data k store
  let r := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)
  (r.1,finishAttempt7 s.pass d s.publicInput s.helper s.padding s.encodeC2 s.maskSum r.1 r.2)

theorem runAttempt7_eval {C D : Type} (H : Hash) (s : CallInputs7 C D) (k : Nat) (store : Store) :
    eval H (runAttempt7 s k store) = closedAttempt7 H s k store := attemptCode_eval ..

def closedCall7 {C D : Type} (H : Hash) (s : CallInputs7 C D) :
    Nat → Nat → Store → List (Bytes × State) × CallResult7
  | 0,_,store => ([],⟨store,.exhausted,[]⟩)
  | n+1,k,store =>
      let r := closedAttempt7 H s k store
      match r.2.outcome with
      | .refused _ =>
          let tail := closedCall7 H s n (k+1) r.2.store
          (r.1 ++ tail.1,prependAttempt7 k r.1 r.2 tail.2)
      | _ => (r.1,terminalCall7 k r.1 r.2)

/-- Every oracle/history, every refusal and every call-ending failure. -/
theorem callCode_eval {C D : Type} (H : Hash) (s : CallInputs7 C D) (fuel k : Nat) (store : Store) :
    eval H (callCode s fuel k store) = closedCall7 H s fuel k store := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih =>
      simp only [callCode,eval_bind,record_eval,runAttempt7_eval,closedCall7]
      split <;> simp [eval,eval_bind,ih]

theorem closedCall7_trace {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel k : Nat) (store : Store) :
    (closedCall7 H s fuel k store).1 =
      (closedCall7 H s fuel k store).2.attempts.flatMap AttemptReceipt7.reads := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih =>
      simp only [closedCall7]
      split
      · simpa only [prependAttempt7,List.flatMap_cons] using
          congrArg (fun t => (closedAttempt7 H s k store).1 ++ t)
            (ih (k+1) (closedAttempt7 H s k store).2.store)
      · simp [terminalCall7]

theorem honestCall_trace {C D : Type} (H : Hash) (s : CallInputs7 C D) (store : Store) :
    (eval H (honestCall s store)).1 =
      (eval H (honestCall s store)).2.attempts.flatMap AttemptReceipt7.reads := by
  simp only [honestCall,callCode_eval,closedCall7_trace]

theorem honestCallGuarded_eval {C D : Type} (H : Hash) (s : CallInputs7 C D) (store : Store) :
    eval H (honestCallGuarded s store) =
      if sourcePublicCheck s.publicInput then closedCall7 H s 8 0 store
      else ([],⟨store,.invalidPublic,[]⟩) := by
  unfold honestCallGuarded honestCall
  split <;> simp [callCode_eval,eval]

/-- The final attempt is the first non-refusal: earlier entries, if any,
are exactly the refusals admitted by the recursive branch. -/
inductive AttemptSequence7 : Nat → List AttemptReceipt7 → Prop where
  | nil (k : Nat) : AttemptSequence7 k []
  | last (k : Nat) (rs : List (Bytes × State)) (r : AttemptResult7)
      (h : ∀ why, r.outcome ≠ .refused why) : AttemptSequence7 k [⟨k,rs,r⟩]
  | refusal (k : Nat) (rs : List (Bytes × State)) (r : AttemptResult7) (why : Refusal7)
      (h : r.outcome = .refused why) (tail : List AttemptReceipt7)
      (next : AttemptSequence7 (k+1) tail) : AttemptSequence7 k (⟨k,rs,r⟩::tail)

theorem closedCall7_sequence {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel k : Nat) (store : Store) :
    AttemptSequence7 k (closedCall7 H s fuel k store).2.attempts := by
  induction fuel generalizing k store with
  | zero => exact .nil k
  | succ n ih =>
      simp only [closedCall7]
      split
      · rename_i why he
        exact .refusal k _ _ why he _ (ih _ _)
      · rename_i he
        exact .last k _ _ (by intro why h; exact he why h)

#print axioms runAttempt7_eval
#print axioms callCode_eval
#print axioms honestCall_trace
#print axioms honestCallGuarded_eval
#print axioms closedCall7_sequence
end PVSim.Causal
end
