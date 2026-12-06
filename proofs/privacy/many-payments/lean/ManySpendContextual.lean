import HonestCallComposition

/-! The missing contextual extension, factored at ONE reached call.
Statements only unless a short generic implication is explicitly a theorem.
The oracle is Draw.oracle on the prefix, selected call and entire suffix.
No fresh oracle, conditional resampling or store exchange is performed. -/
set_option autoImplicit false
namespace ManySpend.Contextual
open HonestCall
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

inductive Cut (Public Witness Request Publication Q A Ctx Store SimStore : Type) where
  | finished : (Bool × Store × SimStore) → Cut Public Witness Request Publication Q A Ctx Store SimStore
  | selected (context : Ctx) (request : Request) (deliver : Bool)
      (continuation : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
      (store : Store) (simStore : SimStore) (ordinal submission own : Nat) :
      Cut Public Witness Request Publication Q A Ctx Store SimStore

abbrev CutT := Cut Public Witness Request Publication Q A Ctx Store SimStore
abbrev LogT := Log (Public := Public) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)

/-- Execute just the common prefix, stopping BEFORE selected ordinal k. In
particular the stored history contains every actual earlier ask and reservation.
Earlier calls can be honest OR simulated; own proofs and submissions execute. -/
def seek (earlier : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed) :
    Campaign Public Witness Request Publication Q A Ctx → Ctx → Store → SimStore → Nat → Nat → Nat →
      Trace Public Request Publication Q A Ctx (CutT (Public := Public) (Witness := Witness) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
  | .stop b, _, st, ss, _, _, _ => .done (.finished (b,st,ss))
  | .ask q next, c, st, ss, i, j, o => .read .requester q (fun a =>
      seek earlier k d (next a) c (P.observeRead q a st) (P.simObserveRead q a ss) i j o)
  | .call r deliver next, c, st, ss, i, j, o =>
      if i = k then .done (.selected c r deliver next st ss i j o) else
      (checkedCall P (earlier i) d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (seek earlier k d (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)
  | .prove x w next, c, st, ss, i, j, o =>
      (external P (.ownProver o) (if @decide (P.relation x w) (P.relationDecidable x w) then E.ownProve c x w (d.ownCoins o)
        else .done none) st ss).bind fun z => .mark (.ownReply x z.1)
          (seek earlier k d (next z.1) c z.2.1 z.2.2 i j (o+1))
  | .submit code next, c, st, ss, i, j, o =>
      (external P .requester code st ss).bind fun z =>
        (external P (.verifier j) (E.verify z.1) z.2.1 z.2.2).bind fun v =>
          .mark (.submitted j z.1 v.1) (seek earlier k d (next v.1) c v.2.1 v.2.2 i (j+1) o)
  | .advance proposed next, c, st, ss, i, j, o =>
      let c' := E.contextStep c proposed
      .mark (.contextChanged c') (seek earlier k d next c' st ss i j o)

/-- A one-call kernel followed by an arbitrary later continuation, including
further calls, own proofs and submissions. Nonselected later calls use the
simulator, exactly as required by OneCallObligation. Both stores persist. -/
def resume (world : World) (d : Draw Secrets Q A Seed) :
    CutT (Public := Public) (Witness := Witness) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore) →
    Trace Public Request Publication Q A Ctx (Bool × Store × SimStore)
  | .finished z => .done z
  | .selected c r deliver next st ss i j o =>
      (checkedCall P world d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (scheduled P E (fun _ => .simulated) d
            (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)

variable (c : Ctx) (law : Law (Draw Secrets Q A Seed))

abbrev Front := Draw Secrets Q A Seed →
  CutT (Public := Public) (Witness := Witness) (Request := Request) (Publication := Publication)
    (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore) ×
  LogT (Public := Public) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)

def frontOf (C : Campaign Public Witness Request Publication Q A Ctx) (earlier : Nat → World) (k : Nat) :
    Front (Secrets := Secrets) (Public := Public) (Witness := Witness) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore) (Seed := Seed) :=
  fun d => (seek P E earlier k d C c P.initial P.simInitial 0 0 0).run d.oracle

/-- This is a restriction on reachability, not an assumed independent law.
The front is coupled to the ORIGINAL draw. Conditioning on a future secret or
future oracle answer is not licensed by arbitrary quantification over front. -/
def ReachableFront (k : Nat)
    (front : Front (Secrets := Secrets) (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore) (Seed := Seed)) : Prop :=
  ∃ C earlier, front = frontOf P E c C earlier k

def spliced (front : Front (Secrets := Secrets) (Public := Public) (Witness := Witness) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore) (Seed := Seed))
    (world : World) (d : Draw Secrets Q A Seed) :=
  let f := front d
  let z := (resume P E world d f.1).run d.oracle
  (z.1, f.2 ++ z.2)

/-- Exact contextual ONE-SPEND statement needed from the lane: universal over
reachable joint prefix laws, prior history, the two persistent stores, selected
request and arbitrary later continuation, with joint visible prefix/suffix tests.
All these data are explicitly in Cut/Front; none of their correctness is assumed
in a structure. Histories/stores are the actual reachable ones, not all arbitrary
unreachable values. Loss and reuse are functions of the actual reached log.
This is the strongest required existing-game-shaped extension (all tests, no
conditioning away bottom). It is not asserted by privacy_final62. -/
noncomputable def ContextualOneSpend (loss : Request → Nat → ℚ) : Prop :=
  ∀ k front, ReachableFront P E c k front →
    ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    let r := fun d => spliced P E front .real d
    let s := fun d => spliced P E front .simulated d
    distributionDistance (law.mass (fun d => test (observation (r d))))
      (law.mass (fun d => test (observation (s d)))) ≤
    law.expect (fun d => reachedLoss loss k (s d).2) +
      law.mass (fun d => SharedOracleReuse k (r d).2 ∨ SharedOracleReuse k (s d).2) +
      law.mass (fun d => CrossCallOracleReuse k (r d).2 ∨ CrossCallOracleReuse k (s d).2)

/-- Pure execution factorization to establish by induction over Campaign and
Trace.bind. No cryptographic or randomness premise occurs. Still OWED here. -/
def SpliceJoin : Prop :=
  ∀ C earlier k world d,
    spliced P E (frontOf P E c C earlier k) world d =
      scheduledExecution P E (singleSwitch earlier k world) c C d

/-- The unconditional reduction is a compiled STATEMENT, not an axiom/theorem. -/
noncomputable def ContextualImpliesOneCall (loss : Request → Nat → ℚ) : Prop :=
  ContextualOneSpend P E c law loss → OneCallObligation P E c law loss

/-- Short reduction conditional on the separately listed structural join. -/
theorem contextual_to_oneCall_of_join (loss : Request → Nat → ℚ)
    (join : SpliceJoin P E c)
    (contextual : ContextualOneSpend P E c law loss) :
    OneCallObligation P E c law loss := by
  intro C earlier k test
  have h := contextual k (frontOf P E c C earlier k) ⟨C,earlier,rfl⟩ test
  unfold SpliceJoin at join
  dsimp only at h
  simpa only [join] using h

#print axioms ContextualOneSpend
#print axioms ContextualImpliesOneCall
#print axioms contextual_to_oneCall_of_join
end ManySpend.Contextual
