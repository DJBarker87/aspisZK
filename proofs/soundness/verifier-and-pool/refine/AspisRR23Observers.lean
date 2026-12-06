import AspisRR23Completion

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
open AspisRR.Fixed

/-- transcript.rs:8-12 at ea976ef67b6, private-leaf-salts cfg selected.
The selected domain is fixed bytes, never an address-builder parameter. -/
def openingStartAddress (variant : Fin 256) (semanticState : State) : Bytes :=
  [85,78,80,82,79,86,69,68,58,82,49,58,80,82,73,86,65,84,69,45,83,65,76,84,69,68,58,80,51] ++
    [variant] ++ bytes semanticState

/-- Reached prefix operand bundle. None means the statement digest was read
but the precommit call was not reached. [] means no public-prefix read.
Attempt identities and public operands are fixed by independent instrumentation;
failures and retries remain in this list, without a fabricated nonce. -/
structure AttemptPublic where
  attempt : Nat
  precommit : Option (Fin 256 × State × State)

def attemptPrefix (x : Public) (a : AttemptPublic) : List Bytes :=
  statementDigestAddress x :: (match a.precommit with
    | none => []
    | some (variant,digest,nonce) => [precommitAddress x variant digest nonce])

abbrev FinalObservation := AspisRR.Fixed.FinalObservation
/-- Fixed grammar DATA, interpreted only by the round-18 byte constructors.
The source join must attach operands to reached local values, including
rejected attempts; this list is not a list of arbitrary byte addresses. -/
inductive OwnFrame where
  | leaf (tag : Fin 256) (payload : Bytes) (salt : State)
  | node (left right : State)
  | openingStart (variant : Fin 256) (semanticState : State)
  | start (root : State)
  | semantic (state : State) (row : Nat) (tag : Fin 256) (payload : Bytes)
  | opening (state : State) (row : Nat) (payload : Bytes)
  | challenge (state : State)
  | advance (state : State)

def frameAddress (x : Public) : OwnFrame → Bytes
  | .leaf tag payload salt => saltedLeafAddress tag payload salt
  | .node l r => nodeAddress l r
  | .openingStart variant state => openingStartAddress variant state
  | .start root => semanticStartAddress x root
  | .semantic s row tag payload => semanticAbsorbAddress s row tag payload
  | .opening s row payload => openingAbsorbAddress s row payload
  | .challenge s => challengeInput s
  | .advance s => advanceInput s

abbrev PathAnnotation := Nat → Option (State × List Bytes)

/-- Independent source instrumentation, NOT reconstructed from CallRecord.log.
coins and answers are this call's entire private randomness / received oracle
answers, in order. poleReads and commitReads are chronological log indices.
publication is the entry's actual returned public response, including bottom.
sourceSites contains ALL reached transcript-state source sites. -/
structure SourceCall where
  attempts : List AttemptPublic
  draws : Draws
  coins : Bytes
  answers : List (Bytes × State)
  frames : List OwnFrame
  completion : CompletionTrace
  opened : Finset Bytes
  poleReads : Finset Nat
  commitReads : Finset Nat
  publication : Reply
  sourceSites : Finset Nat
  paths : PathAnnotation

abbrev SourceObserver (Tape : Type) := Public → History → JointCall Tape → SourceCall
abbrev DrawsObserver (Tape : Type) := Public → History → JointCall Tape → Draws
abbrev ScopeObserver (Tape : Type) := Public → History → JointCall Tape → List Bytes
abbrev ChronologyObserver (Tape : Type) := Public → History → JointCall Tape → Finset Nat
abbrev PublicationObserver (Tape : Type) := Public → History → JointCall Tape → Reply
abbrev PathsObserver (Tape : Type) := Public → History → JointCall Tape → PathAnnotation

def sourceFootprint (source : (SourceObserver Tape)) (x : Public) (h : History)
    (r : JointCall Tape) : List Bytes :=
  let s := source x h r
  s.attempts.flatMap (attemptPrefix x) ++ s.frames.map (frameAddress x)

def DrawsAdmissible (source : (SourceObserver Tape)) (drawn : (DrawsObserver Tape)) : Prop :=
  drawn = fun x h r => (source x h r).draws

def ScopeAdmissible (source : (SourceObserver Tape)) (scope : (ScopeObserver Tape)) : Prop :=
  scope = sourceFootprint source

def CompletionAdmissible (source : (SourceObserver Tape))
    (trace : (CompletionObserver Tape)) (opened : (OpenedObserver Tape)) : Prop :=
  trace = (fun x h r => (source x h r).completion) ∧
  opened = (fun x h r => (source x h r).opened)

def ChronologyAdmissible (source : (SourceObserver Tape))
    (pole commit : (ChronologyObserver Tape)) : Prop :=
  pole = (fun x h r => (source x h r).poleReads) ∧
  commit = (fun x h r => (source x h r).commitReads)

def PublicationAdmissible (source : (SourceObserver Tape))
    (publication : (PublicationObserver Tape)) : Prop :=
  publication = fun x h r => (source x h r).publication

/-- Exact annotation AND coverage; no always-None escape at a source site. -/
def SourcePathsAdmissible (source : (SourceObserver Tape)) (path : (PathsObserver Tape)) : Prop :=
  path = (fun x h r => (source x h r).paths) ∧
  ∀ x h r i, i ∈ (source x h r).sourceSites ↔ path x h r i ≠ none

abbrev FinalObserver (Tape : Type) := JointCall Tape → FinalObservation

def DecoderAdmissible (parsed : (FinalObserver Tape)) (final : (FinalObserver Tape)) : Prop :=
  final = parsed

/-- Emitted witness/lambda slot set. Lambda is explicit: a set chosen after
seeing chi would have the wrong quantifiers. K is supplied by the field join. -/
abbrev PoleObserver (K : Type) := Witness → History → K → Finset K

def PoleSetAdmissible {K : Type} (emitted poles : PoleObserver K) : Prop :=
  poles = emitted

end AspisRR.Repaired
end
