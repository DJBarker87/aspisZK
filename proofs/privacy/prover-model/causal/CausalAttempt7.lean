import CausalPublication8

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

/-- Guard input has public challenges only: no witness, seeds, salts, helper
values, transcript states or oracle. rho is included after its final receipt. -/
structure PublicChallenges7 where
  lambda : Q4
  chi : Q4
  later : List Q4
  alpha : List Q4
  z0 : Circle4
  z1 : Circle4
  gamma : E5
  kappa : E5
  alpha0 : E5
  alpha1 : E5
  queries : List Nat
  rho : Q4

inductive Refusal7 where
  | preludeSampler (why : Rejection)
  | helperPole | helperPublic | extraMask (round : Nat)
  | equalCirclePoints | variant | queryExhausted | publicGuard

inductive PrivateFailure7 where
  | padding | helperLength | helperSum | boundary (round : Nat) | terminal
  | missingData

inductive Environment7 where
  | entropyOS | entropyZero | reservation | weightsAllocation | evaluationAllocation

inductive AttemptOutcome7 where
  | refused (why : Refusal7)
  | privateCheckFailed (why : PrivateFailure7)
  | environment (why : Environment7)
  | published (publication : Publication)

structure AttemptResult7 where
  store : Store
  outcome : AttemptOutcome7

/-- The store in the Seed map is ignored. Each invocation receives the store
returned by its predecessor; coins and all other inputs come from index k. -/
def attemptData7 (data : Nat → AttemptData) (k : Nat) (store : Store) : AttemptData :=
  {data k with store := store}

/-- Recover erased prefix outcomes using only received answers. This is the
same finite-map/restricted-prefix pattern used by prefixMaterial4. -/
def prefixRun7 (d : AttemptData) (x : Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) : Prelude.Result × Option Semantic.Run :=
  let H := received rs
  let p := (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2
  (p,match p.outcome with
    | .Rejected _ => none
    | .Accepted r =>
      let tree := (eval H (treeCode x (input (nonceId d.coins.1) r) 18)).2
      let prior := p.trace.map EEvent.read ++ tree.events.map
        (fun e => .structured (relocate p.trace.length e))
      some (eval H (semanticCode x (nonceId d.coins.1) d.coins p.store r (lastState3 tree)
        prior helper (Semantic.applyPadding padding) enc mask)).2)

def preludeFailure7 : Rejection → AttemptOutcome7
  | .entropyOS => .environment .entropyOS
  | .entropyZero => .environment .entropyZero
  | .reservation => .environment .reservation
  | .maskExhausted => .refused (.preludeSampler .maskExhausted)
  | .dExhausted => .refused (.preludeSampler .dExhausted)

def semanticFailure7 : Semantic.Stop → AttemptOutcome7
  | .prelude why => preludeFailure7 why
  | .helper .activePole => .refused .helperPole
  | .helper .publicError => .refused .helperPublic
  | .padding => .privateCheckFailed .padding
  | .helperLength => .privateCheckFailed .helperLength
  | .helperSum => .privateCheckFailed .helperSum

def challenges7 (s : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
    (op : OpeningResult6) : Option PublicChallenges7 := do
  let g ← op.first[0]?
  let k ← op.first[1]?
  let a0 ← op.first[2]?
  let a1 ← op.second
  let q ← op.queries
  let rho ← op.rho
  pure ⟨s.lambda,s.chi,s.later,sc.cursor.alpha,circ.z0,circ.z1,
    gammaSample5 g.squeezed,ordinarySample5 k.squeezed,ordinarySample5 a0.squeezed,
    ordinarySample5 a1.squeezed,q.outcome.positions,Semantic.sample rho.squeezed⟩

/-- All decisions are after the reached slice-6 trace. Existing cuts keep
precisely their earlier positions in honestCode6; guard/assembly add no asks. -/
def finishAttempt7 (pass : PublicChallenges7 → Bool) (d : AttemptData) (x : Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (rs : List (Bytes × State)) (o : Result6) : AttemptResult7 :=
  let p := prefixRun7 d x rs helper padding enc mask
  let result := match p.1.outcome,p.2 with
    | .Rejected why,_ => preludeFailure7 why
    | .Accepted _,none => .privateCheckFailed .missingData
    | .Accepted _,some s => match s.outcome with
      | .stopped why => semanticFailure7 why
      | .success sem => match o.priorResult.cut with
        | .prefix => .privateCheckFailed .missingData
        | .sumcheck (.boundary r) => .privateCheckFailed (.boundary r)
        | .sumcheck .terminal => .privateCheckFailed .terminal
        | .sumcheck (.extraMask r) => .refused (.extraMask r)
        | .equalCirclePoints => .refused .equalCirclePoints
        | .success => match o.opening with
          | none => .privateCheckFailed .missingData
          | some op => match op.cut with
            | .variant => .refused .variant
            | .weightsAllocation => .environment .weightsAllocation
            | .evaluationAllocation => .environment .evaluationAllocation
            | .queryExhausted => .refused .queryExhausted
            | .success => match o.priorResult.sumcheck,o.priorResult.circle with
              | some sc,some circ => match challenges7 sem sc circ op with
                | none => .privateCheckFailed .missingData
                | some c => if pass c then .published (assemble8 o op c.queries)
                    else .refused .publicGuard
              | _,_ => .privateCheckFailed .missingData
  ⟨p.1.store,result⟩

def attemptCode {C D : Type} (data : Nat → AttemptData) (k : Nat) (store : Store)
    (x : Public) (h : History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (pass : PublicChallenges7 → Bool) : Program Bytes State AttemptResult7 :=
  let d := attemptData7 data k store
  bind (record (honestCode6 (fun _ : Unit => d) () x h helper padding enc mask a4 a5))
    fun r => .done (finishAttempt7 pass d x helper padding enc mask r.1 r.2)

theorem attemptCode_eval {C D : Type} (data : Nat → AttemptData) (k : Nat) (store : Store)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (pass : PublicChallenges7 → Bool) :
    let d := attemptData7 data k store
    let r := eval H (honestCode6 (fun _ : Unit => d) () x h helper padding enc mask a4 a5)
    eval H (attemptCode data k store x h helper padding enc mask a4 a5 pass) =
      (r.1,finishAttempt7 pass d x helper padding enc mask r.1 r.2) := by
  simp [attemptCode,eval_bind,record_eval,eval]

theorem attemptCode_slots {C D : Type} (data : Nat → AttemptData) (k : Nat) (store : Store)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (pass : PublicChallenges7 → Bool) :
    (eval H (attemptCode data k store x h helper padding enc mask a4 a5 pass)).1.length ≤ N6 := by
  rw [attemptCode_eval]
  exact honestCode6_slots ..

#print axioms attemptCode_eval
#print axioms attemptCode_slots
end PVSim.Causal
end
