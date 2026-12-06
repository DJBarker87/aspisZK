import CausalInterface14mP
/- Pass 36 pivot port of lean/ComposeInterface21.lean (sha256 b3368b0ff8e68718): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof exit interface for the one-transaction publication client at
 aee17fea8c4c1a015fe04de70cef1a283be2519e. This is a specification program,
 not a Rust refinement or a security bound. D5 exclusions are NOT assumed.
 The old causal code is reused with restricted callbacks and a round-9-only
 extra-mask predicate; only its zero-read outcome continuation is replaced. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- No salt function, label, digest, transcript chaining state or oracle. -/
structure Ready21 where
  payload : Nat → Bytes
  maskWords : List Nat
  dWords : List Nat

def restrictReady21 (r : Ready) : Ready21 := ⟨r.payload,r.maskWords,r.dWords⟩

/-- These are received challenges and computed helper cells, not roots/states. -/
structure Semantic21 where
  lambda : Q4
  chi : Q4
  later : List Q4
  helper : List Q4
  nextRow : Nat

def restrictSemantic21 (s : Semantic.Success) : Semantic21 :=
  ⟨s.lambda,s.chi,s.later,s.helper,s.nextRow⟩

structure Material21 where
  publicInput : Public
  variant : Fin 256
  witness : Witness
  ready : Ready21
  semantic : Semantic21

def restrictMaterial21 (m : Material4) : Material21 :=
  ⟨m.publicInput,m.variant,m.witness,restrictReady21 m.ready,restrictSemantic21 m.semantic⟩

structure OpeningMaterial21 where
  material : Material21
  alpha : List Q4
  z0 : Circle4
  z1 : Circle4

def restrictOpening21 (m : Material5) : OpeningMaterial21 :=
  ⟨restrictMaterial21 m.material,m.alpha,m.z0,m.z1⟩

abbrev Padding21 := Ready21 → Semantic.Padding
abbrev EncodeC221 := Ready21 → List Semantic.Q → Nat → Bytes
abbrev MaskSum21 := Ready21 → List Semantic.Q → Semantic.Q
structure Arith421 (Columns : Type) where
  columns : Material21 → Columns
  initial : Columns → Semantic21 → Q4
  roundValues : Columns → List Q4 → Nat → Values4 28
  interpolate : Values4 28 → Values4 28
  boundaryOk : Values4 28 → Q4 → Bool
  evalPolynomial : Values4 28 → Q4 → Q4
  terminalOk : Columns → Semantic21 → List Q4 → Q4 → Bool
  extraMaskOk : List Q4 → Bool
  claimsRecord : Columns → List Q4 → Values4 116
  endpointRecord : Columns → Circle4 → Values4 29
  encodeRound : Values4 28 → FixedBytes4 896
  encodeClaims : Values4 116 → FixedBytes4 3712
  encodeEndpoint : Values4 29 → FixedBytes4 928


structure Arith521 (Columns : Type) where
  columns : OpeningMaterial21 → Columns
  y1 : Columns → Circle4 → Vector5 29
  batch : Columns → E5 → Vector5 1024
  inactive : Vector5 1024 → OpeningMaterial21 → E5
  weights : OpeningMaterial21 → E5 → Option (Vector5 1024)
  round : {n : Nat} → Vector5 n → Vector5 n → Vector5 7
  fold : {n : Nat} → Vector5 (4*n) → E5 → Bool → Vector5 n
  evaluate : Vector5 256 → Option (Vector5 (2^18))
  encode : {n : Nat} → Vector5 n → FixedBytes4 (32*n)


def liftArith421 {C : Type} (a : Arith421 C) : Arith4 C where
  columns m := a.columns (restrictMaterial21 m)
  initial c s := a.initial c (restrictSemantic21 s)
  roundValues := a.roundValues
  interpolate := a.interpolate
  boundaryOk := a.boundaryOk
  evalPolynomial := a.evalPolynomial
  terminalOk c s := a.terminalOk c (restrictSemantic21 s)
  extraMaskOk r alpha := if r = 9 then a.extraMaskOk alpha else true
  claimsRecord := a.claimsRecord
  endpointRecord := a.endpointRecord
  encodeRound := a.encodeRound
  encodeClaims := a.encodeClaims
  encodeEndpoint := a.encodeEndpoint

def liftArith521 {D : Type} (a : Arith521 D) : Arith5 D where
  columns m := a.columns (restrictOpening21 m)
  y1 := a.y1
  batch := a.batch
  inactive q m := a.inactive q (restrictOpening21 m)
  weights m := a.weights (restrictOpening21 m)
  round := a.round
  fold := a.fold
  evaluate := a.evaluate
  encode := a.encode

structure CallInputs21 (C D : Type) where
  data : Nat → AttemptData
  publicInput : Public
  history : History
  variant : Fin 256
  helper : Semantic.Helper
  padding : Padding21
  fallbackPadding : Semantic.Padding
  encodeC2 : EncodeC221
  maskSum : MaskSum21
  arith4 : Arith421 C
  arith5 : Arith521 D
  traceGuard : PublicChallenges7 → Bool
  guard4 : PublicChallenges7 → Bool
  publicCheck : PublicChallenges7 → Bool

/-- One public variant for the call. Publication instantiation is variant=2
(Pub:59-61); P:925 tests it before entering the retry core. -/
def backbone21 {C D : Type} (s : CallInputs21 C D) : CallInputs7 C D where
  data k := {s.data k with variant := s.variant}
  publicInput := s.publicInput
  history := s.history
  helper := s.helper
  padding := s.fallbackPadding
  encodeC2 r := s.encodeC2 (restrictReady21 r)
  maskSum r := s.maskSum (restrictReady21 r)
  arith4 := liftArith421 s.arith4
  arith5 := liftArith521 s.arith5
  pass := s.publicCheck

def padding21 {C D : Type} (s : CallInputs21 C D) : Padding14m :=
  fun r => s.padding (restrictReady21 r)

inductive Refusal21 where
  | maskExhausted | dExhausted | helperPole | extraMask9 | equalCirclePoints
  | queryExhausted | traceGuard | guard4 | publicCheck
  deriving DecidableEq

def refusalEquiv21 : _root_.Equiv Refusal21 (Fin 9) where
  toFun r := match r with
    | .maskExhausted => 0 | .dExhausted => 1 | .helperPole => 2 | .extraMask9 => 3
    | .equalCirclePoints => 4 | .queryExhausted => 5 | .traceGuard => 6
    | .guard4 => 7 | .publicCheck => 8
  invFun n := match n.val with
    | 0 => .maskExhausted | 1 => .dExhausted | 2 => .helperPole | 3 => .extraMask9
    | 4 => .equalCirclePoints | 5 => .queryExhausted | 6 => .traceGuard
    | 7 => .guard4 | _ => .publicCheck
  left_inv r := by cases r <;> rfl
  right_inv n := by fin_cases n <;> rfl

instance : Fintype Refusal21 := Fintype.ofEquiv (Fin 9) refusalEquiv21.symm

/-- Twenty terminal TAGS, not twenty reachable paths. No missingData tag:
`defensive_sources_absent21` excludes old defensive matches and the variant
match on every actual S2 body. Pure continuation defaults use helperPublic
only to be total on malformed, unexecuted slice data; no Rust-only D5 cut is
identified with that default. -/
inductive Terminal21 where
  | entropyOS | entropyZero | reservation | helperPublic
  | padding | helperLength | helperSum | boundary (round : Fin 10) | terminal
  | weightsAllocation | evaluationAllocation
  deriving DecidableEq

def terminalEquiv21 : _root_.Equiv Terminal21 (Fin 7 ⊕ (Fin 10 ⊕ Fin 3)) where
  toFun t := match t with
    | .entropyOS => .inl 0 | .entropyZero => .inl 1 | .reservation => .inl 2
    | .helperPublic => .inl 3 | .padding => .inl 4 | .helperLength => .inl 5 | .helperSum => .inl 6
    | .boundary r => .inr (.inl r)
    | .terminal => .inr (.inr 0) | .weightsAllocation => .inr (.inr 1)
    | .evaluationAllocation => .inr (.inr 2)
  invFun t := match t with
    | .inl n => match n.val with
      | 0 => .entropyOS | 1 => .entropyZero | 2 => .reservation | 3 => .helperPublic
      | 4 => .padding | 5 => .helperLength | _ => .helperSum
    | .inr (.inl r) => .boundary r
    | .inr (.inr n) => match n.val with
      | 0 => .terminal | 1 => .weightsAllocation | _ => .evaluationAllocation
  left_inv t := by cases t <;> rfl
  right_inv t := by
    rcases t with n | r | n
    · fin_cases n <;> rfl
    · rfl
    · fin_cases n <;> rfl

instance : Fintype Terminal21 := Fintype.ofEquiv (Fin 7 ⊕ (Fin 10 ⊕ Fin 3)) terminalEquiv21.symm

inductive AttemptOutcome21 where
  | refused (why : Refusal21)
  | terminal (why : Terminal21)
  | published (publication : Publication)

structure AttemptResult21 where
  store : Store
  outcome : AttemptOutcome21

def preludeFailure21 : Rejection → AttemptOutcome21
  | .entropyOS => .terminal .entropyOS
  | .entropyZero => .terminal .entropyZero
  | .reservation => .terminal .reservation
  | .maskExhausted => .refused .maskExhausted
  | .dExhausted => .refused .dExhausted

def semanticFailure21 : Semantic.Stop → AttemptOutcome21
  | .prelude why => preludeFailure21 why
  | .helper .activePole => .refused .helperPole
  | .helper .publicError => .terminal .helperPublic
  | .padding => .terminal .padding
  | .helperLength => .terminal .helperLength
  | .helperSum => .terminal .helperSum

/-- P:465,466,468-471, in that order. Every input is a public challenge. -/
def postQuery21 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (p : Publication) : AttemptOutcome21 :=
  if !s.traceGuard c then .refused .traceGuard else
  if !s.guard4 c then .refused .guard4 else
  if s.publicCheck c then .published p else .refused .publicCheck

/-- The 14m continuation with only exit classification changed. No oracle ask
or new published value is introduced. Boundary indices arise in ten rounds;
modulo only makes the defensive continuation total on arbitrary malformed data. -/
def finishAttempt21 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (padding : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) : AttemptResult21 :=
  let b := backbone21 s
  let p := prefixRun7 d s.publicInput rs s.helper padding b.encodeC2 b.maskSum
  let result := match p.1.outcome,p.2 with
    | .Rejected why,_ => preludeFailure21 why
    | .Accepted _,none => .terminal .helperPublic
    | .Accepted _,some run => match run.outcome with
      | .stopped why => semanticFailure21 why
      | .success sem => match o.priorResult.cut with
        | .prefix => .terminal .helperPublic
        | .sumcheck (.boundary r) => .terminal (.boundary ⟨r % 10,Nat.mod_lt _ (by omega)⟩)
        | .sumcheck .terminal => .terminal .terminal
        | .sumcheck (.extraMask _) => .refused .extraMask9
        | .equalCirclePoints => .refused .equalCirclePoints
        | .success => match o.opening with
          | none => .terminal .helperPublic
          | some op => match op.cut with
            | .variant => .terminal .helperPublic
            | .weightsAllocation => .terminal .weightsAllocation
            | .evaluationAllocation => .terminal .evaluationAllocation
            | .queryExhausted => .refused .queryExhausted
            | .success => match o.priorResult.sumcheck,o.priorResult.circle with
              | some sc,some circ => match challenges7 sem sc circ op with
                | none => .terminal .helperPublic
                | some c => postQuery21 s c (assemble8 o op c.queries)
              | _,_ => .terminal .helperPublic
  ⟨p.1.store,result⟩

def attemptCode21 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    Program Bytes State AttemptResult21 :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  bind (record (preludeProgram14m d s.publicInput)) fun r =>
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  bind (record (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r)) fun q =>
  .done (finishAttempt21 s d pad (r.1 ++ q.1) q.2)

/-- Exact equality of chronological reads for ALL exits, including corrected
terminal helper errors. The old attempt here uses the explicit restricted,
round-9 backbone, not arbitrary old callbacks. -/
theorem attempt_reads21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) :
    (eval H (attemptCode21 s k store)).1 =
      (eval H (attemptCode14m (backbone21 s) (padding21 s) k store)).1 := by
  simp only [attemptCode21,attemptCode14m,afterPreludeAttempt14m,backbone21,
    eval_bind,record_eval,eval,List.append_nil]

theorem attempt_slots21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) :
    (eval H (attemptCode21 s k store)).1.length ≤ 3553382 := by
  rw [attempt_reads21]
  simpa only [← call_capacity_numbers.1] using attemptCode_slots14m H (backbone21 s) (padding21 s) k store

/-- Literal common-outcome embedding. New early post-query refusals have no
old site, and helperPublic remains terminal under this map. -/
def legacyOutcome21 : AttemptOutcome21 → AttemptOutcome7
  | .refused .maskExhausted => .refused (.preludeSampler .maskExhausted)
  | .refused .dExhausted => .refused (.preludeSampler .dExhausted)
  | .refused .helperPole => .refused .helperPole
  | .refused .extraMask9 => .refused (.extraMask 9)
  | .refused .equalCirclePoints => .refused .equalCirclePoints
  | .refused .queryExhausted => .refused .queryExhausted
  | .refused _ => .refused .publicGuard
  | .terminal .entropyOS => .environment .entropyOS
  | .terminal .entropyZero => .environment .entropyZero
  | .terminal .reservation => .environment .reservation
  | .terminal .padding => .privateCheckFailed .padding
  | .terminal .helperLength => .privateCheckFailed .helperLength
  | .terminal .helperSum => .privateCheckFailed .helperSum
  | .terminal (.boundary r) => .privateCheckFailed (.boundary r.val)
  | .terminal .terminal => .privateCheckFailed .terminal
  | .terminal .weightsAllocation => .environment .weightsAllocation
  | .terminal .evaluationAllocation => .environment .evaluationAllocation
  | .terminal _ => .privateCheckFailed .missingData
  | .published p => .published p

def legacyResult21 (r : AttemptResult21) : AttemptResult7 := ⟨r.store,legacyOutcome21 r.outcome⟩

/-- Conditions only at the reached continuation: no helper construction error,
no malformed/unmodelled variant cut, ordinary ten-round indices, and the two
new post-query guards pass when their arguments are available. These are not
an all-oracles arithmetic assumption. The round-9 restriction is already in
backbone21; transfer to an arbitrary old extraMaskOk needs an additional
pointwise agreement on reached rounds outside 9. -/
def Unchanged21 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) : Prop :=
  (∀ run, (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2
    (backbone21 s).maskSum).2 = some run → run.outcome ≠ .stopped (.helper .publicError)) ∧
  (∀ op, o.opening = some op → op.cut ≠ .variant) ∧
  (∀ r, o.priorResult.cut = .sumcheck (.boundary r) → r < 10) ∧
  (∀ r, o.priorResult.cut = .sumcheck (.extraMask r) → r = 9) ∧
  (∀ run sem sc circ op c,
    (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2
      (backbone21 s).maskSum).2 = some run → run.outcome = .success sem →
    o.priorResult.sumcheck = some sc → o.priorResult.circle = some circ →
    o.opening = some op → challenges7 sem sc circ op = some c →
    s.traceGuard c = true ∧ s.guard4 c = true)

theorem finish_transfer21 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (h : Unchanged21 s d pad rs o) :
    legacyResult21 (finishAttempt21 s d pad rs o) =
      finishAttempt7 s.publicCheck d s.publicInput s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum rs o := by
  rcases h with ⟨hh,hv,hb,he,hg⟩
  unfold legacyResult21 finishAttempt21 finishAttempt7
  dsimp only
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases hpo : p.1.outcome with
  | Rejected why => cases why <;> rfl
  | Accepted ready =>
    cases hr : p.2 with
    | none => rfl
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        simp only [hs]
        cases why with
        | prelude why => cases why <;> rfl
        | helper why =>
          cases why with
          | activePole => rfl
          | publicError => exact False.elim (hh run hr hs)
        | padding => rfl
        | helperLength => rfl
        | helperSum => rfl
      | success sem =>
        simp only [hs]
        cases hc : o.priorResult.cut with
        | «prefix» => rfl
        | sumcheck why =>
          cases why with
          | boundary r => simp [legacyOutcome21,Nat.mod_eq_of_lt (hb r hc)]
          | terminal => rfl
          | extraMask r => simp [legacyOutcome21,he r hc]
        | equalCirclePoints => rfl
        | success =>
          cases ho : o.opening with
          | none => rfl
          | some op =>
            cases hoc : op.cut with
            | variant => exact False.elim (hv op ho hoc)
            | weightsAllocation => simp only [hoc]; rfl
            | evaluationAllocation => simp only [hoc]; rfl
            | queryExhausted => simp only [hoc]; rfl
            | success =>
              simp only [hoc]
              cases hsc : o.priorResult.sumcheck <;> cases hcir : o.priorResult.circle <;> try rfl
              rename_i sc circ
              dsimp only
              cases hch : challenges7 sem sc circ op with
              | none => simp only [hch]; rfl
              | some c =>
                simp only [hch]
                obtain ⟨ht,h4⟩ := hg run sem sc circ op c hr hs hsc hcir ho hch
                simp only [postQuery21,ht,h4,Bool.not_true,Bool.false_eq_true,ite_false]
                split <;> rfl

/-- On a run where the changed exits do not fire, the complete evaluated
receipt (ordered reads, store and outcome/publication) equals 14m at the
restricted round-9 backbone. Published values are the SAME assemble8 value. -/
theorem transfer21 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (h : let b := backbone21 s
      let d := attemptData7 b.data k store
      let r := eval H (record (preludeProgram14m d s.publicInput))
      let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2.2
      let q := eval H (record (afterPrelude614m d s.publicInput s.history s.helper pad
        b.encodeC2 b.maskSum b.arith4 b.arith5 r.2))
      Unchanged21 s d pad (r.2.1 ++ q.2.1) q.2.2) :
    ((eval H (attemptCode21 s k store)).1,
      legacyResult21 (eval H (attemptCode21 s k store)).2) =
        eval H (attemptCode14m (backbone21 s) (padding21 s) k store) := by
  simp only [attemptCode21,attemptCode14m,afterPreludeAttempt14m,
    eval_bind,eval,List.append_nil]
  congr 1
  exact finish_transfer21 _ _ _ _ _ h

inductive CallOutcome21 where
  | exhausted | invalidPublic | invalidVariant
  | terminal (why : Terminal21)
  | published (attempt : Nat) (publication : Publication)

structure AttemptReceipt21 where
  index : Nat
  reads : List (Bytes × State)
  result : AttemptResult21

structure CallResult21 where
  store : Store
  outcome : CallOutcome21
  attempts : List AttemptReceipt21

def terminalOutcome21 (k : Nat) : AttemptOutcome21 → CallOutcome21
  | .refused _ => .exhausted
  | .terminal why => .terminal why
  | .published p => .published k p

def terminalCall21 (k : Nat) (rs : List (Bytes × State)) (r : AttemptResult21) : CallResult21 :=
  ⟨r.store,terminalOutcome21 k r.outcome,[⟨k,rs,r⟩]⟩

def prependAttempt21 (k : Nat) (rs : List (Bytes × State)) (r : AttemptResult21)
    (tail : CallResult21) : CallResult21 :=
  {tail with attempts := ⟨k,rs,r⟩ :: tail.attempts}

def callCode21 {C D : Type} (s : CallInputs21 C D) :
    Nat → Nat → Store → Program Bytes State CallResult21
  | 0,_,store => .done ⟨store,.exhausted,[]⟩
  | n+1,k,store => bind (record (attemptCode21 s k store)) fun r =>
      match r.2.outcome with
      | .refused _ => bind (callCode21 s n (k+1) r.2.store) fun tail =>
          .done (prependAttempt21 k r.1 r.2 tail)
      | _ => .done (terminalCall21 k r.1 r.2)

def honestCall21 {C D : Type} (s : CallInputs21 C D) (store : Store) := callCode21 s 8 0 store

def publicPrecheck21 {C D : Type} (s : CallInputs21 C D) : Bool :=
  decide (s.variant = 2) && sourcePublicCheck s.publicInput

def precheckFailure21 {C D : Type} (s : CallInputs21 C D) : CallOutcome21 :=
  if s.variant = 2 then .invalidPublic else .invalidVariant

def honestCallGuarded21 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    Program Bytes State CallResult21 :=
  if publicPrecheck21 s then honestCall21 s store
  else .done ⟨store,precheckFailure21 s,[]⟩

theorem variant_precheck21 {C D : Type} (s : CallInputs21 C D) (store : Store) (h : s.variant ≠ 2) :
    honestCallGuarded21 s store = .done ⟨store,.invalidVariant,[]⟩ := by
  simp [honestCallGuarded21,publicPrecheck21,precheckFailure21,h]

def attemptAnswers21 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :=
  eval H (attemptCode21 s k store)

def callAnswers21 {C D : Type} (H : Hash) (s : CallInputs21 C D) :
    Nat → Nat → Store → List (Bytes × State) × CallResult21
  | 0,_,store => ([],⟨store,.exhausted,[]⟩)
  | n+1,k,store =>
      let r := attemptAnswers21 H s k store
      match r.2.outcome with
      | .refused _ =>
          let tail := callAnswers21 H s n (k+1) r.2.store
          (r.1 ++ tail.1,prependAttempt21 k r.1 r.2 tail.2)
      | _ => (r.1,terminalCall21 k r.1 r.2)

theorem callCode_eval21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel k : Nat) (store : Store) :
    eval H (callCode21 s fuel k store) = callAnswers21 H s fuel k store := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih =>
      simp only [callCode21,eval_bind,record_eval,callAnswers21,attemptAnswers21]
      split <;> simp [eval,eval_bind,ih]

theorem honestCallGuarded_eval21 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    eval H (honestCallGuarded21 s store) =
      if publicPrecheck21 s then callAnswers21 H s 8 0 store
      else ([],⟨store,precheckFailure21 s,[]⟩) := by
  unfold honestCallGuarded21 honestCall21
  split <;> simp [callCode_eval21,eval]

theorem call_slots21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel k : Nat) (store : Store) :
    (callAnswers21 H s fuel k store).1.length ≤ fuel*3553382 := by
  induction fuel generalizing k store with
  | zero => simp [callAnswers21]
  | succ n ih =>
      have ha := attempt_slots21 H s k store
      have ht := ih (k+1) (attemptAnswers21 H s k store).2.store
      simp only [callAnswers21]
      split
      · simp only [List.length_append]
        change (attemptAnswers21 H s k store).1.length + _ ≤ _
        change (attemptAnswers21 H s k store).1.length ≤ 3553382 at ha
        omega
      · have h : 3553382 ≤ (n+1)*3553382 := by omega
        exact Nat.le_trans ha h

theorem honestCallGuarded_slots21 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    (eval H (honestCallGuarded21 s store)).1.length ≤ 28427056 := by
  rw [honestCallGuarded_eval21]
  split
  · exact call_slots21 H s 8 0 store
  · simp

def refusal21 (o : AttemptOutcome21) : Prop := ∃ why, o = .refused why
def threadedStore21 {C D : Type} (H : Hash) (s : CallInputs21 C D) :
    Nat → Store → Nat → Store
  | _,store,0 => store
  | k,store,n+1 => threadedStore21 H s (k+1) (attemptAnswers21 H s k store).2.store n

def candidate21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (start : Nat) (store : Store) (j : Nat) :=
  attemptAnswers21 H s (start+j) (threadedStore21 H s start store j)

theorem candidate_zero21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) : candidate21 H s k store 0 = attemptAnswers21 H s k store := rfl

theorem candidate_succ21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k j : Nat) (store : Store) : candidate21 H s k store (j+1) =
      candidate21 H s (k+1) (attemptAnswers21 H s k store).2.store j := by
  simp only [candidate21,threadedStore21,Nat.add_assoc,Nat.add_comm 1 j]

def refusedPrefix21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (start : Nat) (store : Store) (n : Nat) : Prop :=
  ∀ j < n, refusal21 (candidate21 H s start store j).2.outcome

theorem prefix_succ21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k n : Nat) (store : Store) : refusedPrefix21 H s k store (n+1) ↔
      refusal21 (attemptAnswers21 H s k store).2.outcome ∧
      refusedPrefix21 H s (k+1) (attemptAnswers21 H s k store).2.store n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    simpa only [candidate_succ21] using h (j+1) (by omega)
  · rintro ⟨h0,ht⟩ j hj
    cases j with
    | zero => exact h0
    | succ j => simpa only [candidate_succ21] using ht j (by omega)

/-- Exhaustion or the first non-refusal, with its exact evaluator/store. -/
theorem loop_split21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) :
    ((callAnswers21 H s fuel start store).2.outcome = .exhausted ∧
      refusedPrefix21 H s start store fuel) ∨
    ∃ j, j < fuel ∧ refusedPrefix21 H s start store j ∧
      ¬ refusal21 (candidate21 H s start store j).2.outcome ∧
      (callAnswers21 H s fuel start store).2.outcome =
        terminalOutcome21 (start+j) (candidate21 H s start store j).2.outcome := by
  induction fuel generalizing start store with
  | zero => exact Or.inl ⟨rfl,by intro j hj; omega⟩
  | succ n ih =>
    cases ho : (attemptAnswers21 H s start store).2.outcome with
    | refused why =>
      have eq : (callAnswers21 H s (n+1) start store).2.outcome =
          (callAnswers21 H s n (start+1) (attemptAnswers21 H s start store).2.store).2.outcome := by
        simp only [callAnswers21,ho,prependAttempt21]
      rcases ih (start+1) (attemptAnswers21 H s start store).2.store with h | ⟨j,hj,hp,hn,he⟩
      · exact Or.inl ⟨eq.trans h.1,(prefix_succ21 ..).mpr ⟨⟨why,ho⟩,h.2⟩⟩
      · refine Or.inr ⟨j+1,by omega,(prefix_succ21 ..).mpr ⟨⟨why,ho⟩,hp⟩,?_,?_⟩
        · simpa only [candidate_succ21] using hn
        · simpa only [candidate_succ21,Nat.add_assoc,Nat.add_comm 1 j] using eq.trans he
    | terminal why =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate21,threadedStore21,refusal21,ho],by simp [callAnswers21,ho,terminalCall21,terminalOutcome21,candidate21,threadedStore21]⟩
    | published p =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate21,threadedStore21,refusal21,ho],by simp [callAnswers21,ho,terminalCall21,terminalOutcome21,candidate21,threadedStore21]⟩

/-- A non-refusal following only refusals has a unique position. -/
theorem first_unique21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (start : Nat) (store : Store) (i j : Nat)
    (hi : refusedPrefix21 H s start store i)
    (hj : refusedPrefix21 H s start store j)
    (ni : ¬ refusal21 (candidate21 H s start store i).2.outcome)
    (nj : ¬ refusal21 (candidate21 H s start store j).2.outcome) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (ni (hj i h))
  · exact h
  · exact False.elim (nj (hi j h))

theorem first_result21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) (j : Nat) (hj : j < fuel)
    (hp : refusedPrefix21 H s start store j)
    (hn : ¬ refusal21 (candidate21 H s start store j).2.outcome) :
    (callAnswers21 H s fuel start store).2.outcome =
      terminalOutcome21 (start+j) (candidate21 H s start store j).2.outcome := by
  rcases loop_split21 H s fuel start store with h | ⟨i,hi,hip,hin,he⟩
  · exact False.elim (hn (h.2 j hj))
  · have h := first_unique21 H s start store i j hip hp hin hn
    subst i
    exact he

theorem exhausted_iff21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) :
    (callAnswers21 H s fuel start store).2.outcome = .exhausted ↔
      refusedPrefix21 H s start store fuel := by
  constructor
  · intro he
    rcases loop_split21 H s fuel start store with h | ⟨j,hj,hp,hn,hr⟩
    · exact h.2
    · rw [he] at hr
      cases ho : (candidate21 H s start store j).2.outcome <;>
        simp [ho,refusal21] at hn <;> simp [ho,terminalOutcome21] at hr
  · intro hp
    rcases loop_split21 H s fuel start store with h | ⟨j,hj,_,hn,_⟩
    · exact h.1
    · exact False.elim (hn (hp j hj))


def callFailure21 {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) : Prop :=
  ¬ ∃ k p, (eval H (honestCallGuarded21 s store)).2.outcome = .published k p

def terminalFailure21 (o : AttemptOutcome21) : Prop := ∃ why, o = .terminal why

theorem precheck_not_published21 {C D : Type} (s : CallInputs21 C D) :
    ¬ ∃ k p, precheckFailure21 s = .published k p := by
  unfold precheckFailure21; split <;> simp

theorem callFailure_decomposition21 {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) :
    callFailure21 s H store ↔
    publicPrecheck21 s = false ∨ refusedPrefix21 H s 0 store 8 ∨
    ∃ k, k < 8 ∧ refusedPrefix21 H s 0 store k ∧
      terminalFailure21 (candidate21 H s 0 store k).2.outcome := by
  rw [callFailure21,honestCallGuarded_eval21]
  cases hg : publicPrecheck21 s with
  | false => simp [precheck_not_published21]
  | true =>
    simp only [ite_true,Bool.true_eq_false,false_or]
    constructor
    · intro hf
      rcases loop_split21 H s 8 0 store with h | ⟨k,hk,hp,hn,he⟩
      · exact Or.inl h.2
      · refine Or.inr ⟨k,hk,hp,?_⟩
        cases ho : (candidate21 H s 0 store k).2.outcome with
        | refused why => exact False.elim (hn ⟨why,ho⟩)
        | terminal why => exact ⟨why,rfl⟩
        | published p => exact False.elim (hf ⟨k,p,by simpa [ho,terminalOutcome21] using he⟩)
    · intro h
      rcases h with hp | ⟨k,hk,hp,why,ho⟩
      · rw [(exhausted_iff21 ..).mpr hp]; simp
      · have hn : ¬ refusal21 (candidate21 H s 0 store k).2.outcome := by simp [ho,refusal21]
        rw [first_result21 H s 8 0 store k hk hp hn]
        simp [ho,terminalOutcome21]
/-- Non-failure identifies a unique first publishing candidate. The returned
Publication is exactly that candidate's publication, not a reassembly. -/
theorem published_attempt21 {C D : Type} (s : CallInputs21 C D) (H : Hash)
    (store : Store) (hf : ¬ callFailure21 s H store) :
    ∃! k, k < 8 ∧ refusedPrefix21 H s 0 store k ∧
      ∃ pub, (candidate21 H s 0 store k).2.outcome = .published pub ∧
        (eval H (honestCallGuarded21 s store)).2.outcome = .published k pub := by
  have hex : ∃ k p, (eval H (honestCallGuarded21 s store)).2.outcome = .published k p :=
    Classical.not_not.mp hf
  obtain ⟨k,p,hpub⟩ := hex
  have hg : publicPrecheck21 s = true := by
    cases he : publicPrecheck21 s
    · have hbad : precheckFailure21 s = .published k p := by
        simpa [honestCallGuarded_eval21,he] using hpub
      exact False.elim (precheck_not_published21 s ⟨k,p,hbad⟩)
    · rfl
  have hclosed : (callAnswers21 H s 8 0 store).2.outcome = .published k p := by
    simpa [honestCallGuarded_eval21,hg] using hpub
  rcases loop_split21 H s 8 0 store with h | ⟨j,hj,hp,hn,he⟩
  · rw [h.1] at hclosed
    cases hclosed
  · have ho : (candidate21 H s 0 store j).2.outcome = .published p ∧ j = k := by
      rw [hclosed] at he
      cases hc : (candidate21 H s 0 store j).2.outcome <;>
        simp [hc,refusal21] at hn <;> simp [hc,terminalOutcome21] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    obtain ⟨hc,rfl⟩ := ho
    refine ⟨j,⟨hj,hp,p,hc,hpub⟩,?_⟩
    rintro i ⟨_,hip,pi,hpi,_⟩
    exact first_unique21 H s 0 store i j hip hp
      (by simp [hpi,refusal21]) (by simp [hc,refusal21])


/-- Finite TAG classes, only an upper bound on reachable paths at a fixed public
input. No security figure, source-refinement assertion or reachability equality. -/
abbrev PathClass21 := Refusal21 ⊕ (Terminal21 ⊕ Unit)

theorem class_count21 : Fintype.card Refusal21 = 9 ∧ Fintype.card Terminal21 = 20 ∧
    Fintype.card PathClass21 = 30 := by
  have hr : Fintype.card Refusal21 = 9 := by
    rw [Fintype.card_congr refusalEquiv21,Fintype.card_fin]
  have ht : Fintype.card Terminal21 = 20 := by
    rw [Fintype.card_congr terminalEquiv21]; simp
  exact ⟨hr,ht,by simp [PathClass21,Fintype.card_sum,hr,ht]⟩

/-- Tag patterns with stopping index hidden: either eight refusals, or a
prefix of j refusals and one terminal/publish tag. Public pre-checks are outside
this admitted-input attempt alphabet. Tags need not all be reachable. -/
abbrev CallPattern21 (n : Nat) :=
  (Fin n → Refusal21) ⊕ (Σ j : Fin n, (Fin j.val → Refusal21) × (Terminal21 ⊕ Unit))
abbrev PublishingPattern21 (n : Nat) := Σ j : Fin n, (Fin j.val → Refusal21)
abbrev IndexedPublishingPattern21 (k : Fin 8) := Fin k.val → Refusal21

theorem call_class_count21 :
    Fintype.card (CallPattern21 8) = 9^8 + (20+1)*((9^8-1)/8) ∧
    Fintype.card (PublishingPattern21 8) = (9^8-1)/8 ∧
    (∀ k : Fin 8, Fintype.card (IndexedPublishingPattern21 k) = 9^k.val) := by
  have hr := class_count21.1
  have ht := class_count21.2.1
  have hs : (∑ j : Fin 8, 9^j.val) = (9^8-1)/8 := by
    norm_num [Fin.sum_univ_succ]
  refine ⟨?_,?_,?_⟩
  · simp only [CallPattern21,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_sigma,Fintype.card_prod,Fintype.card_unit,hr,ht]
    rw [← Finset.sum_mul,hs]; omega
  · simpa only [PublishingPattern21,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,hr] using hs
  · intro k
    simp only [IndexedPublishingPattern21,Fintype.card_fun,Fintype.card_fin,hr]


/-- Values which may change while all allowed operands and already received
challenge answers remain fixed. Labels/digests are deliberately absent from
Ready21 and Material21, not merely subject to a locality hypothesis. -/
structure PrivateValues21 where
  c1Salt : Nat → State
  c2Salt : Nat → State
  leafLabel : Nat → Bytes
  leafDigest : Nat → State
  c2Root : State
  transcriptState : State

def changePrivate21 (v : PrivateValues21) (m : Material5) : Material5 :=
  {m with material := {m.material with
    ready := {m.material.ready with c1Salt := v.c1Salt,c2Salt := v.c2Salt}
    semantic := {m.material.semantic with c2 := v.c2Root,state := v.transcriptState}}}

theorem restrict_change_private21 (v : PrivateValues21) (m : Material5) :
    restrictOpening21 (changePrivate21 v m) = restrictOpening21 m := rfl

/-- Vector of the attempt's arithmetic/semantic exit decisions at a reached
stage. Earlier answers, round cursor, running claim and fold0 vector are fixed
operands. Option-presence cuts inspect shape alone. The entropy, reservation,
canonical sampler and query-scanner decisions are covered separately below. -/
structure GuardDecisions21 where
  helperPole : Bool
  helperPublic : Bool
  padding : Bool
  helperLength : Bool
  helperSum : Bool
  boundary : Bool
  extraMask : Bool
  terminal : Bool
  equalCirclePoints : Bool
  weightsAllocation : Bool
  evaluationAllocation : Bool
  traceGuard : Bool
  guard4 : Bool
  publicCheck : Bool

def guardDecisions21 {C D : Type} (s : CallInputs21 C D) (m : Material5)
    (round : Nat) (running : Q4) (kappa : E5) (q1 : Vector5 256)
    (c : PublicChallenges7) : GuardDecisions21 :=
  let r := restrictOpening21 m
  let a := s.arith4
  let columns := a.columns r.material
  let helper := s.helper r.material.semantic.lambda r.material.semantic.chi
  let raw := match helper with | .error _ => [] | .ok hs => hs
  let pad := Semantic.applyPadding (s.padding r.material.ready) raw
  let hs := r.material.semantic.helper
  ⟨(match helper with | .error .activePole => true | _ => false),
   (match helper with | .error .publicError => true | _ => false),
   (match pad with | .error _ => true | _ => false),
   decide (hs.length ≠ 1024),decide (Semantic.sum hs ≠ Semantic.zero),
   !a.boundaryOk (a.interpolate (a.roundValues columns r.alpha round)) running,
   !(if round = 9 then a.extraMaskOk r.alpha else true),
   !a.terminalOk columns r.material.semantic r.alpha running,
   decide (r.z0 = r.z1),
   (s.arith5.weights r kappa).isNone,(s.arith5.evaluate q1).isNone,
   !s.traceGuard c,!s.guard4 c,!s.publicCheck c⟩

/-- Branchwise invariance, with all nonprivate operands and received transcript
answers fixed. Every arithmetic exit test is unchanged by arbitrary salts,
leaf labels, leaf digest VALUES, roots and transcript chaining states. This
is deliberately not invariance under changing challenges induced by a root,
nor equality of oracle addresses or of memoized first-touch patterns. -/
theorem arithmetic_guard_invariance21 {C D : Type} (s : CallInputs21 C D) (m : Material5)
    (v v' : PrivateValues21) (round : Nat) (running : Q4) (kappa : E5)
    (q1 : Vector5 256) (c : PublicChallenges7) :
    guardDecisions21 s (changePrivate21 v m) round running kappa q1 c =
      guardDecisions21 s (changePrivate21 v' m) round running kappa q1 c := rfl

/-- The actual adapter operands factor through the very same restriction used
in no_guard_reads_salt21; the callback types cannot receive retained salts or
semantic root/state values. -/
theorem callback_restrictions21 {C D : Type} (s : CallInputs21 C D) (m : Material5)
    (v v' : PrivateValues21) (hs : List Q4) (q : Vector5 1024) (k : E5) :
    padding21 s (changePrivate21 v m).material.ready =
      padding21 s (changePrivate21 v' m).material.ready ∧
    (backbone21 s).encodeC2 (changePrivate21 v m).material.ready hs =
      (backbone21 s).encodeC2 (changePrivate21 v' m).material.ready hs ∧
    (backbone21 s).maskSum (changePrivate21 v m).material.ready hs =
      (backbone21 s).maskSum (changePrivate21 v' m).material.ready hs ∧
    (backbone21 s).arith4.columns (changePrivate21 v m).material =
      (backbone21 s).arith4.columns (changePrivate21 v' m).material ∧
    (backbone21 s).arith5.columns (changePrivate21 v m) =
      (backbone21 s).arith5.columns (changePrivate21 v' m) ∧
    (backbone21 s).arith5.inactive q (changePrivate21 v m) =
      (backbone21 s).arith5.inactive q (changePrivate21 v' m) ∧
    (backbone21 s).arith5.weights (changePrivate21 v m) k =
      (backbone21 s).arith5.weights (changePrivate21 v' m) k := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def queryDecision21 : QueryOutcome5 → Bool
  | .accepted _ _ => true
  | .exhausted _ => false

/-- The query decision ignores before/advance values; only squeezed answers
and the accepted-position prefix enter its duplicate scanner. -/
theorem query_decision_answers21 (ps : List Pair5) (qs : List Nat) (last : State) :
    queryDecision21 (scanPairs5 ps qs last) =
      queryDecision21 (scanPairs5 (ps.map fun p => Pair5.mk zero p.squeezed zero) qs zero) := by
  induction ps generalizing qs last with
  | nil => simp [scanPairs5]; split <;> rfl
  | cons p ps ih =>
    simp only [scanPairs5,List.map_cons]
    split
    · rfl
    · exact ih _ _

def entropyDecision21 : Except Bool Secrets → Option Bool
  | .error why => some why
  | .ok _ => none

theorem entropy_tests21 (nonce nonce' : State) (t t' : PrivateTape)
    (available : Fin 16 → Bool)
    (h : ∀ i, (nonzero (t i).1 ∧ nonzero (t i).2) ↔
      (nonzero (t' i).1 ∧ nonzero (t' i).2)) (is : List (Fin 16)) :
    entropyDecision21 (entropy nonce t available is) =
      entropyDecision21 (entropy nonce' t' available is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [entropy]
    split
    · rfl
    · simp only [h i]
      split
      · rfl
      · exact ih

/-- Prelude exit decisions use availability and non-zero tests only, even if
both private seed values change. Reservation uses the fixed public nonce,
statement digest and retained store, and candidate acceptance is x<modulus;
neither of those expressions has a salt/label/leaf-digest argument. -/
theorem getSecrets_tests21 (c c' : Coins) (available : Fin 16 → Bool)
    (hn : nonzero c.1 ↔ nonzero c'.1)
    (h : ∀ i, (nonzero (c.2 i).1 ∧ nonzero (c.2 i).2) ↔
      (nonzero (c'.2 i).1 ∧ nonzero (c'.2 i).2)) :
    entropyDecision21 (getSecrets c available) = entropyDecision21 (getSecrets c' available) := by
  simp only [getSecrets,hn]
  split
  · exact entropy_tests21 _ _ _ _ _ h _
  · rfl

/-- D5: the extra total-helper-balance audit at P:327-328 cannot fail after
successful model semantics. It repeats H:334-335 on the SAME helper cells.
This is a model-domain exclusion, not an attachment of the Rust column array. -/
theorem helper_total_balance21 (x : Public) (H : Hash) (a : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (sem : Semantic.Success)
    (success : (semanticFrom3 x H a coins store r state prior helper pad enc mask).outcome = .success sem) :
    Semantic.sum sem.helper = Semantic.zero := by
  unfold semanticFrom3 at success
  dsimp only at success
  split at success
  · cases success
  · split at success
    · cases success
    · split at success
      · cases success
      · split at success
        · cases success
        · rename_i hsum
          cases success
          exact Classical.not_not.mp hsum


/-- D3 is enforced by the adapter, not an obligation on the caller. -/
theorem extra_only_round9_21 {C : Type} (a : Arith421 C) (columns : C)
    (sem : Semantic.Success) (x : Public) (H : Hash) (n r : Nat) (c : Cursor4)
    (o : SumResult4) (path : SumPath4 (liftArith421 a) columns sem x H n r c o)
    (k : Nat) (cut : o.cut = some (.extraMask k)) : k = 9 := by
  induction path with
  | terminal r c =>
    dsimp only at cut
    split at cut <;> cases cut
  | boundary n r c hb => cases cut
  | extra n r c hb he =>
    have hr : r = 9 := by
      by_contra hn
      simp [liftArith421,hn] at he
    cases cut
    exact hr
  | next n r c o hb he tail ih => exact ih cut

/-- Boundary tags in an n-round path have their original (non-modular) index. -/
theorem boundary_range21 {C : Type} (a : Arith4 C) (columns : C)
    (sem : Semantic.Success) (x : Public) (H : Hash) (n r : Nat) (c : Cursor4)
    (o : SumResult4) (path : SumPath4 a columns sem x H n r c o)
    (k : Nat) (cut : o.cut = some (.boundary k)) : r ≤ k ∧ k < r+n := by
  induction path with
  | terminal r c => dsimp only at cut; split at cut <;> cases cut
  | boundary n r c hb => cases cut; omega
  | extra n r c hb he => cases cut
  | next n r c o hb he tail ih => have h := ih cut; omega

/-- Common-result translation preserves exit KIND. In particular the corrected
helperPublic terminal cannot be used to retry through this translation. -/
def legacyCallOutcome21 : CallOutcome21 → CallOutcome7
  | .exhausted => .exhausted
  | .invalidPublic => .invalidPublic
  | .invalidVariant => .invalidPublic
  | .terminal why => match legacyOutcome21 (.terminal why) with
    | .privateCheckFailed why => .privateCheckFailed why
    | .environment why => .environment why
    | _ => .exhausted
  | .published k p => .published k p

def legacyReceipt21 (r : AttemptReceipt21) : AttemptReceipt7 :=
  ⟨r.index,r.reads,legacyResult21 r.result⟩

def legacyCall21 (r : CallResult21) : CallResult7 :=
  ⟨r.store,legacyCallOutcome21 r.outcome,r.attempts.map legacyReceipt21⟩

/-- The actual reached operands in transfer21, named for retry induction. -/
def UnchangedAt21 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) : Prop :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let r := eval H (record (preludeProgram14m d s.publicInput))
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2.2
  let q := eval H (record (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r.2))
  Unchanged21 s d pad (r.2.1 ++ q.2.1) q.2.2

/-- Only reached candidates are constrained. No universal oracle/tape premise. -/
def UnchangedCall21 {C D : Type} (H : Hash) (s : CallInputs21 C D) : Nat → Nat → Store → Prop
  | 0,_,_ => True
  | n+1,k,store => UnchangedAt21 H s k store ∧
    match (attemptAnswers21 H s k store).2.outcome with
    | .refused _ => UnchangedCall21 H s n (k+1) (attemptAnswers21 H s k store).2.store
    | _ => True

theorem call_transfer21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel k : Nat) (store : Store) (h : UnchangedCall21 H s fuel k store) :
    ((callAnswers21 H s fuel k store).1,legacyCall21 (callAnswers21 H s fuel k store).2) =
      callAnswers14m H (backbone21 s) (padding21 s) fuel k store := by
  induction fuel generalizing k store with
  | zero => rfl
  | succ n ih =>
    have ha := transfer21 H s k store h.1
    rw [attemptCode_eval14m] at ha
    change ((attemptAnswers21 H s k store).1,legacyResult21 (attemptAnswers21 H s k store).2) = _ at ha
    simp only [callAnswers21,callAnswers14m]
    rw [← ha]
    cases ho : (attemptAnswers21 H s k store).2.outcome with
    | refused why =>
      have ht := ih (k+1) (attemptAnswers21 H s k store).2.store (by simpa [UnchangedCall21,ho] using h.2)
      cases why <;> simp only [legacyResult21,legacyOutcome21,ho]
      all_goals rw [← ht]
      all_goals simp [legacyCall21,prependAttempt21,prependAttempt7,legacyReceipt21,legacyResult21,legacyOutcome21,ho]
    | terminal why =>
      cases why <;> simp [legacyResult21,legacyOutcome21,ho,legacyCall21,terminalCall21,
        terminalCall7,terminalOutcome21,legacyCallOutcome21,legacyReceipt21]
    | published p =>
      simp [legacyResult21,legacyOutcome21,ho,legacyCall21,terminalCall21,
        terminalCall7,terminalOutcome21,legacyCallOutcome21,legacyReceipt21]

theorem guarded_call_transfer21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (variant : s.variant = 2) (h : UnchangedCall21 H s 8 0 store) :
    ((eval H (honestCallGuarded21 s store)).1,
      legacyCall21 (eval H (honestCallGuarded21 s store)).2) =
        eval H (honestCallGuarded14m (backbone21 s) (padding21 s) store) := by
  rw [honestCallGuarded_eval21,honestCallGuarded_eval14m]
  simp only [publicPrecheck21,variant,decide_true,Bool.true_and]
  change ((if sourcePublicCheck s.publicInput then callAnswers21 H s 8 0 store else _).1,
    legacyCall21 (if sourcePublicCheck s.publicInput then callAnswers21 H s 8 0 store else _).2) =
    if sourcePublicCheck s.publicInput then _ else _
  split
  · exact call_transfer21 H s 8 0 store h
  · simp [legacyCall21,legacyCallOutcome21,precheckFailure21,variant]

/-- Numeric read capacities, including early-exit runs. These are upper bounds
on chronological invocations, not exact per-run counts or first-touch counts. -/
theorem read_counts21 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    (∀ k, (eval H (attemptCode21 s k store)).1.length ≤ 3553382) ∧
    (eval H (honestCallGuarded21 s store)).1.length ≤ 28427056 :=
  ⟨fun k => attempt_slots21 H s k store,honestCallGuarded_slots21 H s store⟩


/-- Source weights.rs:206-221 has no Err return: fixed-size field arithmetic
followed by Box::new and Ok. Recoverable materialization failure is a DIFFERENT
site at weights.rs:350-354, already represented by weightsAllocation. This
model keeps the constructor context as total public data; allocator aborts
which do not return a Result are not modeled as a returned Error. -/
structure WeightContext21 where
  variant : Fin 256
  alpha : List Q4
  z0 : Circle4
  z1 : Circle4

def weightConstructor21 (m : OpeningMaterial21) : Except Unit WeightContext21 :=
  .ok ⟨m.material.variant,m.alpha,m.z0,m.z1⟩

theorem weight_constructor_total21 (m : OpeningMaterial21) :
    ∃ w, weightConstructor21 m = .ok w := ⟨_,rfl⟩

/-- Explicit finite tag projection of an actual attempt receipt. -/
def pathClass21 : AttemptOutcome21 → PathClass21
  | .refused why => .inl why
  | .terminal why => .inr (.inl why)
  | .published _ => .inr (.inr ())

/-- The pattern follows the SAME evaluated retry branch. It forgets stores,
read values and published values, retaining only refusal/terminal/publish tags. -/
def evaluatedPattern21 {C D : Type} (H : Hash) (s : CallInputs21 C D) :
    (fuel : Nat) → Nat → Store → CallPattern21 fuel
  | 0,_,_ => .inl Fin.elim0
  | n+1,k,store =>
    let r := attemptAnswers21 H s k store
    match r.2.outcome with
    | .refused why =>
      match evaluatedPattern21 H s n (k+1) r.2.store with
      | .inl priorTags => .inl (Fin.cons why priorTags)
      | .inr ⟨j,priorTags,last⟩ => .inr ⟨j.succ,Fin.cons why priorTags,last⟩
    | .terminal why => .inr ⟨0,Fin.elim0,.inl why⟩
    | .published _ => .inr ⟨0,Fin.elim0,.inr ()⟩

/-- Actual tag-pattern range is a subset of the finite alphabet. This gives
an upper bound on reachable classes, never an assertion of reachability.
Pre-check failures are separate public-only outcomes; fixed admitted public
input has the displayed bound. The two extra tags bound unrestricted prechecks. -/
theorem exit_patterns_bound21 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    Nat.card (Set.range (fun H : Hash => evaluatedPattern21 H s 8 0 store)) ≤
      9^8 + (20+1)*((9^8-1)/8) := by
  have h := Nat.card_le_card_of_injective
    (fun x : Set.range (fun H : Hash => evaluatedPattern21 H s 8 0 store) => x.val)
    Subtype.val_injective
  simpa only [Nat.card_eq_fintype_card,call_class_count21.1] using h

/-- All three closed tag counts, with no conversion into a security figure. -/
theorem closed_counts21 :
    Fintype.card (CallPattern21 8) = 156044361 ∧
    Fintype.card (PublishingPattern21 8) = 5380840 ∧
    (∀ k : Fin 8, Fintype.card (IndexedPublishingPattern21 k) = 9^k.val) := by
  have h := call_class_count21
  norm_num at h ⊢
  exact h


/-- Full vector of direct branch tests. Retry counters and data-presence are
shape, not hidden values. The two sampler candidate values are received-word
operands; the query scanner reads squeezed answers only. No address, root,
salt function or leaf label/digest VALUE survives these projections. -/
structure ExitDecisionVector21 where
  entropy : Option Bool
  reservation : Bool
  maskAccept : Bool
  dAccept : Bool
  samplerExhausted : Bool
  refill : Bool
  queryAccept : Bool
  arithmetic : GuardDecisions21
  publicPrecheck : Bool
  dataPresent : Bool

def exitDecisionVector21 {C D : Type} (s : CallInputs21 C D) (m : Material5)
    (coins : Coins) (available : Fin 16 → Bool) (digest nonce : State) (store : Store)
    (maskCandidate dCandidate retryRemaining cursorWord : Nat)
    (ps : List Pair5) (last : State) (round : Nat) (running : Q4) (kappa : E5)
    (q1 : Vector5 256) (c : PublicChallenges7) (present : Bool) : ExitDecisionVector21 :=
  ⟨entropyDecision21 (getSecrets coins available),(reserve digest nonce store).isSome,
   decide (maskCandidate < modulus),decide (dCandidate < modulus),
   decide (retryRemaining = 0),decide (cursorWord = 8),
   queryDecision21 (scanPairs5 ps [] last),guardDecisions21 s m round running kappa q1 c,
   publicPrecheck21 s,present⟩

/-- Every direct exit decision factors through witness, mask/D words, seed
non-zero tests, already-received transcript answers and fixed public/shape
data. This invariance allows arbitrary salt functions, label/digest VALUES,
roots and chaining-state VALUES to change while those operands stay fixed.
The callback restriction theorem connects the arithmetic tests to the exact
adapters used by attemptCode21; getSecrets_tests21 and query_decision_answers21
cover the value-dependent loops. Public nonce/store and environmental callback
implementations are fixed. This does not hold transcript answers fixed by
assuming that two different roots give the same oracle address. -/
theorem no_guard_reads_salt21 {C D : Type} (s : CallInputs21 C D) (m : Material5)
    (v v' : PrivateValues21) (coins coins' : Coins) (available : Fin 16 → Bool)
    (hn : nonzero coins.1 ↔ nonzero coins'.1)
    (hs : ∀ i, (nonzero (coins.2 i).1 ∧ nonzero (coins.2 i).2) ↔
      (nonzero (coins'.2 i).1 ∧ nonzero (coins'.2 i).2))
    (digest nonce : State) (store : Store) (mc dc remaining cursor : Nat)
    (ps : List Pair5) (last : State) (round : Nat) (running : Q4) (kappa : E5)
    (q1 : Vector5 256) (c : PublicChallenges7) (present : Bool) :
    exitDecisionVector21 s (changePrivate21 v m) coins available digest nonce store
      mc dc remaining cursor ps last round running kappa q1 c present =
    exitDecisionVector21 s (changePrivate21 v' m) coins' available digest nonce store
      mc dc remaining cursor (ps.map fun p => Pair5.mk zero p.squeezed zero) zero
      round running kappa q1 c present := by
  unfold exitDecisionVector21
  rw [getSecrets_tests21 coins coins' available hn hs,query_decision_answers21]
  rfl

/-- Assembly may change roots, salts, labels and digest bytes in the published
value; none can change the post-query exit tag with its challenges held fixed. -/
theorem post_query_decision21 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (p p' : Publication) : pathClass21 (postQuery21 s c p) = pathClass21 (postQuery21 s c p') := by
  unfold postQuery21
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

def patternTrace21 {n : Nat} : CallPattern21 n → List PathClass21
  | .inl f => List.ofFn (fun i => .inl (f i))
  | .inr ⟨j,f,last⟩ => List.ofFn (fun i => .inl (f i)) ++ [.inr last]

/-- Counted patterns are exactly the tag projection of the executed receipts,
not an unrelated finite type assigned the desired cardinality. -/
theorem pattern_receipts21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel k : Nat) (store : Store) :
    patternTrace21 (evaluatedPattern21 H s fuel k store) =
      (callAnswers21 H s fuel k store).2.attempts.map (fun r => pathClass21 r.result.outcome) := by
  induction fuel generalizing k store with
  | zero => simp [evaluatedPattern21,patternTrace21,callAnswers21]
  | succ n ih =>
    simp only [evaluatedPattern21,callAnswers21]
    cases ho : (attemptAnswers21 H s k store).2.outcome with
    | refused why =>
      have ht := ih (k+1) (attemptAnswers21 H s k store).2.store
      cases he : evaluatedPattern21 H s n (k+1) (attemptAnswers21 H s k store).2.store with
      | inl f =>
        simpa [he,patternTrace21,List.ofFn_succ,prependAttempt21,ho,pathClass21] using
          congrArg (fun xs => Sum.inl why :: xs) ht
      | inr rest =>
        obtain ⟨j,f,last⟩ := rest
        simpa [he,patternTrace21,List.ofFn_succ,prependAttempt21,ho,pathClass21] using
          congrArg (fun xs => Sum.inl why :: xs) ht
    | terminal why => simp [patternTrace21,terminalCall21,ho,pathClass21]
    | published p => simp [patternTrace21,terminalCall21,ho,pathClass21]


/-- Variant rejection is unreachable in every executed opening after the call's
public pre-check. This is independent of arithmetic and allocation outcomes. -/
theorem opening_variant_free21 {D : Type} (a : Arith5 D) (m : Material5) (x : Public)
    (H : Hash) (v : Fin 256) (state : State) (attempt : Nat) (ctx : Context) (seed : State)
    (variant : v = 2) :
    (closedOpening6 a m x H v state attempt ctx seed).cut ≠ .variant := by
  unfold closedOpening6
  simp only [variant,ne_eq,not_true_eq_false,ite_false]
  try dsimp only
  split
  · simp [emptyOpening6]
  · try dsimp only
    split
    · simp [emptyOpening6]
    · try dsimp only
      split <;> simp [emptyOpening6]

theorem afterPrefix_variant_free21 {D : Type} (a : Arith5 D) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) (variant : d.variant = 2) :
    ∀ op, (eval H (afterPrefix6 a d x helper pad enc mask p)).2.opening = some op →
      op.cut ≠ .variant := by
  rw [afterPrefix6_eval]
  unfold closedAfter6
  split
  · intro op h; cases h
  · intro op h
    dsimp only at h
    cases h
    exact opening_variant_free21 _ _ _ _ _ _ _ _ _ variant

theorem afterPrelude_variant_free21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (d : AttemptData) (pad : Semantic.Padding) (r : List (Bytes × State) × Prelude.Result)
    (variant : d.variant = 2) :
    ∀ op, (eval H (afterPrelude614m d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4
      (backbone21 s).arith5 r)).2.opening = some op → op.cut ≠ .variant := by
  simp only [afterPrelude614m,eval_bind,record_eval]
  exact afterPrefix_variant_free21 _ _ _ _ _ _ _ _ _ variant

/-- Both possible defensive sources: old missing-data matches and the old
variant match. This is stated on the actual body operands before finishAttempt21,
not as an assumption that the new program has no missing-data result. -/
theorem defensive_sources_absent21 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (variant : s.variant = 2) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5 (r.1,r.2))
    (finishAttempt7 s.publicCheck d s.publicInput s.helper pad b.encodeC2 b.maskSum
      (r.1 ++ q.1) q.2).outcome ≠ .privateCheckFailed .missingData ∧
    (∀ op, q.2.opening = some op → op.cut ≠ .variant) := by
  try dsimp only
  constructor
  · have h := actual_attempt_no_missingData14m H (backbone21 s) (padding21 s) k store
    simpa only [attemptCode14m,afterPreludeAttempt14m,eval_bind,record_eval,eval,
      backbone21,List.append_nil] using h
  · exact afterPrelude_variant_free21 _ _ _ _ _ (by exact variant)


/-- Per fixed public input, a failed public pre-check has one constant class.
On an admitted input the class type is the eight-attempt alphabet. -/
def GuardedClass21 {C D : Type} (s : CallInputs21 C D) : Type :=
  if publicPrecheck21 s then CallPattern21 8 else Unit

instance guardedClassFintype21 {C D : Type} (s : CallInputs21 C D) : Fintype (GuardedClass21 s) := by
  unfold GuardedClass21
  split <;> infer_instance

def guardedPattern21 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) : GuardedClass21 s := by
  unfold GuardedClass21
  split
  · exact evaluatedPattern21 H s 8 0 store
  · exact ()

/-- All outcomes of a fixed-public whole call, including public pre-check
failure, have at most this many tag patterns. Publishing counts and the public
index slice are call_class_count21. These remain upper bounds on reachable
classes; no entropy or security interpretation is attached. -/
theorem whole_call_patterns_bound21 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    Nat.card (Set.range (fun H : Hash => guardedPattern21 H s store)) ≤
      9^8 + (20+1)*((9^8-1)/8) := by
  have h := Nat.card_le_card_of_injective
    (fun x : Set.range (fun H : Hash => guardedPattern21 H s store) => x.val)
    Subtype.val_injective
  have hc : Fintype.card (GuardedClass21 s) ≤ 9^8 + (20+1)*((9^8-1)/8) := by
    unfold GuardedClass21
    split
    · exact Nat.le_of_eq call_class_count21.1
    · norm_num
  exact Nat.le_trans (by simpa only [Nat.card_eq_fintype_card] using h) hc

#print axioms transfer21
#print axioms class_count21
#print axioms call_class_count21
#print axioms callFailure_decomposition21
#print axioms published_attempt21
#print axioms read_counts21
#print axioms arithmetic_guard_invariance21
#print axioms no_guard_reads_salt21
#print axioms callback_restrictions21
#print axioms query_decision_answers21
#print axioms getSecrets_tests21
#print axioms helper_total_balance21
#print axioms extra_only_round9_21
#print axioms boundary_range21
#print axioms call_transfer21
#print axioms guarded_call_transfer21
#print axioms weight_constructor_total21
#print axioms exit_patterns_bound21
#print axioms closed_counts21
#print axioms post_query_decision21
#print axioms pattern_receipts21
#print axioms opening_variant_free21
#print axioms defensive_sources_absent21
#print axioms whole_call_patterns_bound21
end PVSim.Causal
end
