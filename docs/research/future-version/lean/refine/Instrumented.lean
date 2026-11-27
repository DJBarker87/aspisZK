import LeafInstance

/- Independent event replay for the stagewise commitment simulator.
   This is an authored MODEL interpreter, not emitted Lean or a Rust join.
   Event operands and received answers are DATA from the private execution;
   they are never recovered by relabelling the returned record's log.
   A source-fixed causal provider for these events remains an explicit boundary.
   Rejected prefixes are retained, including digest-only attempt prefixes. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Round23
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public Witness Reply History Law CallRecord IsLaw probability)
open AspisRR.Fixed (statementDigestAddress precommitAddress)
open AspisRR.ReadScope
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable

inductive Event where
  | prefix (attempt : AttemptPublic) (digestAnswer : State) (bindAnswer : State)
  | save (leaf : Leaf)
  | query (frame : AspisRR.Repaired.OwnFrame) (answer : State)
      (pole commit : Bool) (origin : State × List Bytes)
  | opening (leaf : Leaf)

/-- Complete consumed randomness is retained even when the run returns bottom.
   The event provider must additionally attach each draw to its tape/read origin. -/
structure Run where
  coins : Bytes
  events : List Event
  result : Reply

def eventReads (x : Public) : Event → List (Bytes × State)
  | .prefix a digest bind =>
      (statementDigestAddress x,digest) :: (match a.precommit with
       | none => []
       | some (variant,d,n) => [(precommitAddress x variant d n,bind)])
  | .save _ => []
  | .query frame answer _ _ _ => [(AspisRR.Repaired.frameAddress x frame,answer)]
  | .opening l => [(l.address,l.label)]

def attempts : List Event → List AttemptPublic := List.filterMap fun e =>
  match e with | .prefix a _ _ => some a | _ => none

def frames : List Event → List AspisRR.Repaired.OwnFrame := List.filterMap fun e =>
  match e with
  | .query f _ _ _ _ => some f
  | .opening l => some (.leaf l.tag l.payload l.salt)
  | _ => none

def allReads (x : Public) (events : List Event) := events.flatMap (eventReads x)

structure Acc where
  table : (Bytes → Option State)
  log : List (Bytes × State)
  tr : CompletionTrace
  programmed : List (Bytes × State)
  conflict : Bool

def readOne (s : Acc) (av : Bytes × State) : Acc :=
  let v := (s.table av.1).getD av.2
  { s with table := completeEntry s.table av.1 v
           log := s.log ++ [(av.1,v)]
           tr := s.tr ++ [.read av.1 v] }

def step (x : Public) (s : Acc) : Event → Acc
  | .save l => { s with tr := s.tr ++ [l.saved] }
  | .opening l =>
      match s.table l.address with
      | some v => readOne { s with conflict := s.conflict || decide (v ≠ l.label) }
          (l.address,v)
      | none =>
          readOne { s with table := completeEntry s.table l.address l.label
                           tr := s.tr ++ [l.install]
                           programmed := s.programmed ++ [(l.address,l.label)] }
            (l.address,l.label)
  | e => (eventReads x e).foldl readOne s

def execute (x : Public) (h : History) (run : Run) : Acc :=
  run.events.foldl (step x) ⟨h.table,[],[],[],false⟩

/-- Private commitment values are collected at saves, not invented from log
   addresses. Tape-to-save provenance is owed by the causal provider. -/
def privateValues : List Event → List Bytes := List.flatMap fun e =>
  match e with | .save l => [bytes l.label, bytes l.salt] | _ => []

/-- Received derivation words, including cached answers, in source event order.
   Public digest/precommit answers belong to public metadata, not private draws. -/
def receivedRoots (x : Public) : Acc → List Event → List State
  | _, [] => []
  | s, e :: es =>
      let rest := receivedRoots x (step x s e) es
      match e with
      | .query frame answer _ _ _ =>
          (s.table (AspisRR.Repaired.frameAddress x frame)).getD answer :: rest
      | _ => rest

def publicData (events : List Event) : CallPublic :=
  { nonces := events.filterMap fun e => match e with
      | .prefix a _ _ => a.precommit.map (fun operands => bytes operands.2.2)
      | _ => none
    digests := events.filterMap fun e => match e with
      | .prefix _ digest _ => some digest
      | _ => none }

def drawData (x : Public) (h : History) (run : Run) : Draws :=
  ⟨privateValues run.events,
    receivedRoots x ⟨h.table,[],[],[],false⟩ run.events, publicData run.events⟩

def opened : List Event → Finset Bytes := fun es =>
  (es.filterMap fun e => match e with | .opening l => some l.address | _ => none).toFinset

/- Chronological indices count every prior prefix/query/opening read. -/
/-- Independent grammar classification of state-prefixed transcript reads.
   In particular inventory does not inspect whether an annotation was supplied. -/
def sourceFrame : AspisRR.Repaired.OwnFrame → Bool
  | .semantic _ _ _ _ | .opening _ _ _ | .challenge _ | .advance _ => true
  | _ => false

def marked (x : Public) (choose : Bool → Bool → Bool) : Nat → List Event → Finset Nat
  | _, [] => ∅
  | offset, e :: es =>
      let rest := marked x choose (offset + (eventReads x e).length) es
      match e with
      | .query _ _ pole commit _ => if choose pole commit then insert offset rest else rest
      | _ => rest

def annotations (x : Public) : Nat → List Event → PathAnnotation
  | _, [] => fun _ => none
  | offset, e :: es =>
      let rest := annotations x (offset + (eventReads x e).length) es
      match e with
      | .query f _ _ _ origin => fun i =>
          if i = offset then (if sourceFrame f then some origin else none) else rest i
      | _ => rest

def sites (x : Public) : Nat → List Event → Finset Nat
  | _, [] => ∅
  | offset, e :: es =>
      let rest := sites x (offset + (eventReads x e).length) es
      match e with
      | .query f _ _ _ _ => if sourceFrame f then insert offset rest else rest
      | _ => rest

/-- Independent source instrumentation: folds private-run events, not CallRecord.
   SourceCall declaration: AspisRR23Observers.lean:63, hash in INPUTS.json. -/
def source : SourceObserver Run := fun x h r =>
  { attempts := attempts r.privateRun.events
    draws := drawData x h r.privateRun
    coins := r.privateRun.coins
    answers := (execute x h r.privateRun).log
    frames := frames r.privateRun.events
    completion := (execute x h r.privateRun).tr
    opened := opened r.privateRun.events
    poleReads := marked x (fun pole _ => pole) 0 r.privateRun.events
    commitReads := marked x (fun _ commit => commit) 0 r.privateRun.events
    publication := r.privateRun.result
    sourceSites := sites x 0 r.privateRun.events
    paths := annotations x 0 r.privateRun.events }

-- Exact requested observer types (AspisRR23Observers.lean:77-82).
def drawn : DrawsObserver Run := fun x h r => drawData x h r.privateRun
def scope : ScopeObserver Run := fun x _ r =>
  (attempts r.privateRun.events).flatMap (attemptPrefix x) ++
    (frames r.privateRun.events).map (AspisRR.Repaired.frameAddress x)
def trace : CompletionObserver Run := fun x h r => (execute x h r.privateRun).tr
def openedObserver : OpenedObserver Run := fun _ _ r => opened r.privateRun.events
def pole : ChronologyObserver Run := fun x _ r =>
  marked x (fun pole _ => pole) 0 r.privateRun.events
def commit : ChronologyObserver Run := fun x _ r =>
  marked x (fun _ commit => commit) 0 r.privateRun.events
def publication : PublicationObserver Run := fun _ _ r => r.privateRun.result
def path : PathsObserver Run := fun x _ r => annotations x 0 r.privateRun.events

theorem draws_admissible : DrawsAdmissible source drawn := rfl
theorem scope_admissible : ScopeAdmissible source scope := rfl
theorem completion_admissible : CompletionAdmissible source trace openedObserver := ⟨rfl,rfl⟩
theorem chronology_admissible : ChronologyAdmissible source pole commit := ⟨rfl,rfl⟩
theorem publication_admissible : PublicationAdmissible source publication := rfl

/-- First-fresh leaf definitions only; cached answers survive both reads
   and conflicting attempted openings. All reached effects survive bottom. -/
def replay (x : Public) (h : History) (run : Run) : JointCall Run :=
  let s := execute x h run
  { reply := run.result
    table := s.table
    log := s.log
    programmed := s.programmed
    conflict := s.conflict
    privateRun := run }

/-- DATA law supplied by the missing causal provider, followed by the fixed
   interpreter above. No target Prop is stored in Run or assumed by definition. -/
def simulator (runs : Public → History → Law Run) : AspisRR.Repaired.Simulator Run :=
  fun x h => (runs x h).map (fun rw => (replay x h rw.1,rw.2))

#print axioms draws_admissible
#print axioms scope_admissible
#print axioms completion_admissible
#print axioms chronology_admissible
#print axioms publication_admissible
end PVSim.Round23
end
