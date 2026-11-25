import CausalClosedCall8

/-! Per-attempt padding repair. Only the prelude continuation is rebound.
All arithmetic suffixes, their read order, cuts and publication assembly are
reused. `s.padding` is used only on a rejected prelude, where it is unobserved.
No arithmetic instance or specification records equation is constructed here.
-/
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

abbrev Padding14m := Ready → Semantic.Padding

def preludeProgram14m (d : AttemptData) (x : Public) : Program Bytes State Prelude.Result :=
  preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store

def selectPadding14m (fallback : Semantic.Padding) (padding : Padding14m)
    (p : Prelude.Result) : Semantic.Padding :=
  match p.outcome with
  | .Rejected _ => fallback
  | .Accepted r => padding (restrictReady r)

/-- The literal old honestCode3 continuation, now named so its padding can be
bound after the prelude. In particular C1 still precedes lambda and chi. -/
def afterPrelude314m (d : AttemptData) (x : Public) (h : History)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) : Program Bytes State (JointCall SRun) :=
  let p := r.2
  match p.outcome with
  | .Rejected why => .done (call3 x h (received r.1) p.trace.length
      ⟨d.coins,p.store,p.trace.map EEvent.read,.stopped (.prelude why)⟩)
  | .Accepted ready =>
    bind (treeCode x (input (nonceId d.coins.1) ready) 18) fun tree =>
    let prior := p.trace.map EEvent.read ++ tree.events.map
      (fun e => .structured (relocate p.trace.length e))
    bind (semanticCode x (nonceId d.coins.1) d.coins p.store ready (lastState3 tree)
      prior helper (Semantic.applyPadding padding) enc mask) fun v =>
    .done (call3 x h (received r.1) p.trace.length v)

/-- Restore each full prefix receipt at the two unchanged suffix boundaries.
record only collects answers; no program is replayed to perform oracle reads. -/
def afterPrelude614m {C D : Type} (d : AttemptData) (x : Public) (h : History)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × Prelude.Result) : Program Bytes State Result6 :=
  bind (record (afterPrelude314m d x h helper padding enc mask r)) fun q3 =>
  let p3 := (r.1 ++ q3.1,q3.2)
  bind (record (afterPrefix4 a4 d x helper padding enc mask p3)) fun q4 =>
  let p4 := (p3.1 ++ q4.1,q4.2)
  afterPrefix6 a5 d x helper padding enc mask p4

def honestCode614m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m)
    (d : AttemptData) : Program Bytes State Result6 :=
  bind (record (preludeProgram14m d s.publicInput)) fun r =>
    afterPrelude614m d s.publicInput s.history s.helper
      (selectPadding14m s.padding padding r.2) s.encodeC2 s.maskSum s.arith4 s.arith5 r

def afterPreludeAttempt14m {C D : Type} (s : CallInputs7 C D) (d : AttemptData)
    (padding : Semantic.Padding) (r : List (Bytes × State) × Prelude.Result) :
    Program Bytes State AttemptResult7 :=
  bind (record (afterPrelude614m d s.publicInput s.history s.helper padding
    s.encodeC2 s.maskSum s.arith4 s.arith5 r)) fun q =>
    .done (finishAttempt7 s.pass d s.publicInput s.helper padding s.encodeC2 s.maskSum
      (r.1 ++ q.1) q.2)

def attemptCode14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m)
    (k : Nat) (store : Store) : Program Bytes State AttemptResult7 :=
  let d := attemptData7 s.data k store
  bind (record (preludeProgram14m d s.publicInput)) fun r =>
    afterPreludeAttempt14m s d (selectPadding14m s.padding padding r.2) r

/-- Pointwise value of the repaired parameter. H appears in this evaluation
expression only; the program above obtains the value by receiving the prelude. -/
def paddingAt14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (d : AttemptData) : Semantic.Padding :=
  selectPadding14m s.padding padding (eval H (preludeProgram14m d s.publicInput)).2

/-- Evaluator-free answer expression for the selected arithmetic operand. -/
def paddingClosed14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (d : AttemptData) : Semantic.Padding :=
  selectPadding14m s.padding padding
    (prelude ⟨s.publicInput,d.variant⟩ d.witness d.coins H (eraseEncoder d.encoder)
      d.available d.store)

theorem selectPadding_finite14m (fallback : Semantic.Padding) (padding : Padding14m)
    (p : Prelude.Result) :
    selectPadding14m fallback padding (finiteResult p) = selectPadding14m fallback padding p := by
  unfold selectPadding14m finiteResult finiteOutcome
  cases p.outcome <;> simp only [restrict_finite]

theorem paddingAt_closed14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (d : AttemptData) :
    paddingAt14m H s padding d = paddingClosed14m H s padding d := by
  unfold paddingAt14m preludeProgram14m paddingClosed14m
  rw [preludeCode_eval]
  exact selectPadding_finite14m ..

/-- Fixed-parameter factorization of the old code, before changing any interface. -/
theorem honestCode6_factor14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (p : Semantic.Padding) :
    eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper p
      s.encodeC2 s.maskSum s.arith4 s.arith5) =
    eval H (bind (record (preludeProgram14m d s.publicInput)) fun r =>
      afterPrelude614m d s.publicInput s.history s.helper p s.encodeC2 s.maskSum
        s.arith4 s.arith5 r) := by
  have eq3 : honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper p
      s.encodeC2 s.maskSum =
      bind (record (preludeProgram14m d s.publicInput))
        (afterPrelude314m d s.publicInput s.history s.helper p s.encodeC2 s.maskSum) := rfl
  simp only [honestCode6,honestCode4,eq3,afterPrelude614m,eval_bind,record_eval]
  simp only [List.append_assoc]

theorem honestCode6_pointwise14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (d : AttemptData) :
    eval H (honestCode614m s padding d) =
    eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper
      (paddingAt14m H s padding d) s.encodeC2 s.maskSum s.arith4 s.arith5) := by
  rw [honestCode6_factor14m]
  simp only [honestCode614m,paddingAt14m,eval_bind,record_eval]

/-- The old attempt at the same received prelude, with one instantiated padding.
The equality includes the ordered reads and every terminal/refusal outcome. -/
theorem attemptCode_pointwise14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    eval H (attemptCode14m s padding k store) =
    eval H (attemptCode s.data k store s.publicInput s.history s.helper
      (paddingAt14m H s padding (attemptData7 s.data k store)) s.encodeC2 s.maskSum
      s.arith4 s.arith5 s.pass) := by
  rw [attemptCode_eval,honestCode6_factor14m]
  simp only [attemptCode14m,afterPreludeAttempt14m,paddingAt14m,
    eval_bind,record_eval,eval,List.append_nil,List.append_assoc]

/-- Transfer once, pointwise along the run. P can inspect the ENTIRE ordered
read/answer trace and result, not just a successful publication. Hypotheses on
inputs or outcomes belong inside P or before `allPadding`; no all-run arithmetic
correctness assumption is added. This is not a fixed-call-parameter theorem. -/
theorem attempt_transfer14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store)
    (P : List (Bytes × State) × AttemptResult7 → Prop)
    (allPadding : ∀ p : Semantic.Padding,
      P (eval H (attemptCode s.data k store s.publicInput s.history s.helper p
        s.encodeC2 s.maskSum s.arith4 s.arith5 s.pass))) :
    P (eval H (attemptCode14m s padding k store)) := by
  rw [attemptCode_pointwise14m]
  exact allPadding _

/-- Fully closed slice-6 expression reused at the current prelude's parameter. -/
theorem honestCode6_full_closed14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (d : AttemptData) :
    eval H (honestCode614m s padding d) =
      sixAnswers8 H {s with padding := paddingClosed14m H s padding d} d := by
  rw [honestCode6_pointwise14m,paddingAt_closed14m]
  exact sixAnswers8_eval H {s with padding := paddingClosed14m H s padding d} d

def attemptAnswers14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    List (Bytes × State) × AttemptResult7 :=
  attemptAnswers8 H {s with padding := (paddingClosed14m H s padding
      (attemptData7 s.data k store))} k store

theorem attemptCode_eval14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    eval H (attemptCode14m s padding k store) = attemptAnswers14m H s padding k store := by
  rw [attemptCode_pointwise14m,attemptCode_eval,paddingAt_closed14m]
  exact attemptAnswers8_eq H {s with padding := (paddingClosed14m H s padding
      (attemptData7 s.data k store))} k store

def callCode14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m) :
    Nat → Nat → Store → Program Bytes State CallResult7
  | 0,_,store => .done ⟨store,.exhausted,[]⟩
  | n+1,k,store => bind (record (attemptCode14m s padding k store)) fun r =>
      match r.2.outcome with
      | .refused _ => bind (callCode14m s padding n (k+1) r.2.store) fun tail =>
          .done (prependAttempt7 k r.1 r.2 tail)
      | _ => .done (terminalCall7 k r.1 r.2)

def honestCall14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m) (store : Store) :
    Program Bytes State CallResult7 := callCode14m s padding 8 0 store

def honestCallGuarded14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m)
    (store : Store) : Program Bytes State CallResult7 :=
  if sourcePublicCheck s.publicInput then honestCall14m s padding store
  else .done ⟨store,.invalidPublic,[]⟩

def callAnswers14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m) :
    Nat → Nat → Store → List (Bytes × State) × CallResult7
  | 0,_,store => ([],⟨store,.exhausted,[]⟩)
  | n+1,k,store =>
      let r := attemptAnswers14m H s padding k store
      match r.2.outcome with
      | .refused _ =>
          let tail := callAnswers14m H s padding n (k+1) r.2.store
          (r.1 ++ tail.1,prependAttempt7 k r.1 r.2 tail.2)
      | _ => (r.1,terminalCall7 k r.1 r.2)

theorem callCode_eval14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (fuel k : Nat) (store : Store) :
    eval H (callCode14m s padding fuel k store) = callAnswers14m H s padding fuel k store := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih =>
      simp only [callCode14m,eval_bind,record_eval,attemptCode_eval14m,callAnswers14m]
      split <;> simp [eval,eval_bind,ih]

theorem honestCall_full_closed14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (store : Store) :
    eval H (honestCall14m s padding store) = callAnswers14m H s padding 8 0 store :=
  callCode_eval14m ..

theorem callAnswers_trace14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (fuel k : Nat) (store : Store) :
    (callAnswers14m H s padding fuel k store).1 =
      (callAnswers14m H s padding fuel k store).2.attempts.flatMap AttemptReceipt7.reads := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih =>
      simp only [callAnswers14m]
      split
      · simpa only [prependAttempt7,List.flatMap_cons] using
          congrArg (fun t => (attemptAnswers14m H s padding k store).1 ++ t)
            (ih (k+1) (attemptAnswers14m H s padding k store).2.store)
      · simp [terminalCall7]

theorem honestCall_trace14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (store : Store) :
    (eval H (honestCall14m s padding store)).1 =
      (eval H (honestCall14m s padding store)).2.attempts.flatMap AttemptReceipt7.reads := by
  rw [honestCall_full_closed14m,callAnswers_trace14m]

theorem honestCallGuarded_eval14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (store : Store) :
    eval H (honestCallGuarded14m s padding store) =
      if sourcePublicCheck s.publicInput then callAnswers14m H s padding 8 0 store
      else ([],⟨store,.invalidPublic,[]⟩) := by
  unfold honestCallGuarded14m
  split <;> simp [honestCall_full_closed14m,eval]

#print axioms selectPadding_finite14m
#print axioms paddingAt_closed14m
#print axioms honestCode6_factor14m
#print axioms honestCode6_pointwise14m
#print axioms attemptCode_pointwise14m
#print axioms attempt_transfer14m
#print axioms honestCode6_full_closed14m
#print axioms attemptCode_eval14m
#print axioms callCode_eval14m
#print axioms honestCall_full_closed14m
#print axioms callAnswers_trace14m
#print axioms honestCall_trace14m
#print axioms honestCallGuarded_eval14m
end PVSim.Causal
end
