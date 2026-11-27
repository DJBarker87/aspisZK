import AspisRRObligationConcreteGrammar
import AspisRRObligationExecutionFixed
import AspisRRObligationDecoderPaths
import AspisRRS2Plus

/-! Round 19 observer interfaces. All structures below contain DATA only.
`source` is a separately fixed execution instrumentation function, still owed by
privacy. Equality to it is a retained source attachment premise, not a proof
that arbitrary data describes Rust. Never instantiate source from the observer
being checked. In particular no field stores any of the target Props. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.ReadScope

/-- Fixed grammar DATA, interpreted only by the round-18 byte constructors.
The source join must attach operands to reached local values, including
rejected attempts; this list is not a list of arbitrary byte addresses. -/
inductive OwnFrame where
  | leaf (tag : Fin 256) (payload : Bytes) (salt : State)
  | node (left right : State)
  | start (root : State)
  | semantic (state : State) (row : Nat) (tag : Fin 256) (payload : Bytes)
  | opening (state : State) (row : Nat) (payload : Bytes)
  | challenge (state : State)
  | advance (state : State)

def frameAddress (x : Public) : OwnFrame → Bytes
  | .leaf tag payload salt => saltedLeafAddress tag payload salt
  | .node l r => nodeAddress l r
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
  variant : Fin 256
  digest : State
  nonce : State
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

abbrev SourceObserver := Public → History → CallRecord → SourceCall
abbrev DrawsObserver := Public → History → CallRecord → Draws
abbrev ScopeObserver := Public → History → CallRecord → List Bytes
abbrev ChronologyObserver := Public → History → CallRecord → Finset Nat
abbrev PublicationObserver := Public → History → CallRecord → Reply
abbrev PathsObserver := Public → History → CallRecord → PathAnnotation

def sourceFootprint (source : SourceObserver) (x : Public) (h : History)
    (r : CallRecord) : List Bytes :=
  let s := source x h r
  publicPrefix x s.variant s.digest s.nonce ++ s.frames.map (frameAddress x)

def DrawsAdmissible (source : SourceObserver) (drawn : DrawsObserver) : Prop :=
  drawn = fun x h r => (source x h r).draws

def ScopeAdmissible (source : SourceObserver) (scope : ScopeObserver) : Prop :=
  scope = sourceFootprint source

def CompletionAdmissible (source : SourceObserver)
    (trace : CompletionObserver) (opened : OpenedObserver) : Prop :=
  trace = (fun x h r => (source x h r).completion) ∧
  opened = (fun x h r => (source x h r).opened)

def ChronologyAdmissible (source : SourceObserver)
    (pole commit : ChronologyObserver) : Prop :=
  pole = (fun x h r => (source x h r).poleReads) ∧
  commit = (fun x h r => (source x h r).commitReads)

def PublicationAdmissible (source : SourceObserver)
    (publication : PublicationObserver) : Prop :=
  publication = fun x h r => (source x h r).publication

/-- Exact annotation AND coverage; no always-None escape at a source site. -/
def SourcePathsAdmissible (source : SourceObserver) (path : PathsObserver) : Prop :=
  path = (fun x h r => (source x h r).paths) ∧
  ∀ x h r i, i ∈ (source x h r).sourceSites ↔ path x h r i ≠ none

/-- This is DATA from the final parsed proof and the actual classifier.
It is separate from the serving-call source annotation. -/
structure FinalObservation where
  target : Bytes
  roots : List State
  selected : Finset Nat

abbrev FinalObserver := CallRecord → FinalObservation

def DecoderAdmissible (parsed : FinalObserver) (final : FinalObserver) : Prop :=
  final = parsed

/-- Emitted witness/lambda slot set. Lambda is explicit: a set chosen after
seeing chi would have the wrong quantifiers. K is supplied by the field join. -/
abbrev PoleObserver (K : Type) := Witness → History → K → Finset K

def PoleSetAdmissible {K : Type} (emitted poles : PoleObserver K) : Prop :=
  poles = emitted

/-- Admissibility guards: any disagreement with the separately fixed source
fails. Specializing bad to [] / none / False classifiers / reply projections
rejects exactly the old escape whenever the source actually differs. -/
theorem observer_disagreement {A B : Type} (source bad : A → B)
    (a : A) (different : bad a ≠ source a) : bad ≠ source := by
  intro eq
  exact different (congrFun eq a)

/-- Identity is a satisfier for the equality attachment, NOT source refinement.
The path coverage clause additionally needs the source's exact site inventory. -/
theorem observer_identity {A : Type} (source : A) : source = source := rfl

#print axioms observer_disagreement
#print axioms observer_identity
end AspisRR.Fixed
end
