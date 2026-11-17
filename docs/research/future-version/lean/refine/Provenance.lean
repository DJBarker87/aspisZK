import Instrumented

/- Authored structured-run MODEL. No Rust attachment is asserted here.
   Instance-owned tree-build syntax; no tree well-formedness or Rust attachment.
   No prior-history parameter. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public Reply History)
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable

inductive Tree where
  | C1 | C2 | folded
  deriving DecidableEq

structure Tag where
  instanceId : CommitmentId
  tree : Tree
  position : Nat
  deriving DecidableEq

/-- Full query payload, with precisely the operands of Event.query. -/
structure Query where
  frame : OwnFrame
  answer : State
  pole : Bool
  commit : Bool
  origin : State × List Bytes

def Query.event (q : Query) : Event :=
  .query q.frame q.answer q.pole q.commit q.origin

/-- The leaf frame is forced by the leaf DATA. Other query operands are retained.
    Instance and position are read from the saved leaf, never guessed by address. -/
inductive SEvent where
  | ordinary (event : Event)
  | commit (tree : Tree) (leaf : Leaf) (answer : State)
      (pole commit : Bool) (origin : State × List Bytes)
  /-- level is the children's height; this node has height level+1 and index index.
      Child references are absolute structured-event indices, including ghost markers.
      Link/label consistency is intentionally left to the consumer's WellFormedTree. -/
  | buildNode (instanceId : CommitmentId) (tree : Tree)
      (level index leftEvent rightEvent : Nat) (left right answer : State)
      (pole commit : Bool) (origin : State × List Bytes)
  /-- Ghost completion; rootEvent is an absolute structured-event index. -/
  | treeBuilt (instanceId : CommitmentId) (tree : Tree)
      (height rootEvent : Nat) (root : State)

def SEvent.tag : SEvent → Option Tag
  | .commit t l _ _ _ _ => some ⟨l.instanceId,t,l.position⟩
  | _ => none

def SEvent.erase : SEvent → List Event
  | .ordinary e => [e]
  | .commit _ l v p c o => [.query (.leaf l.tag l.payload l.salt) v p c o, .save l]
  | .buildNode _ _ _ _ _ _ l r v p c o => [.query (.node l r) v p c o]
  | .treeBuilt _ _ _ _ _ => []

structure SRun where
  coins : Bytes
  events : List SEvent
  result : Reply

def SRun.erase (r : SRun) : Run := ⟨r.coins, r.events.flatMap SEvent.erase, r.result⟩

/-- Absolute STRUCTURED event lookup. Neither read offsets nor erased positions. -/
def SRun.eventAt (r : SRun) (j : Nat) : Option SEvent := r.events[j]?

/-- Erased position of the start of structured event j; ghosts have width zero,
    commits width two. This is NOT an Origin index or an observer read offset. -/
def erasedOffset (es : List SEvent) (j : Nat) : Nat :=
  ((es.take j).flatMap SEvent.erase).length

theorem erasure_split (before after : List SEvent) (e : SEvent) :
    (before ++ e :: after).flatMap SEvent.erase =
      before.flatMap SEvent.erase ++ e.erase ++ after.flatMap SEvent.erase := by
  simp [List.flatMap_append, List.append_assoc]

theorem erasedOffset_at (before after : List SEvent) (e : SEvent) :
    erasedOffset (before ++ e :: after) before.length =
      (before.flatMap SEvent.erase).length := by
  simp [erasedOffset]

/-- Each erased event of e occurs at its prefix-width offset, not at its
    structured index. Together with erasure_split this handles zero-width ghosts. -/
theorem erased_event_at (before after : List SEvent) (e : SEvent) (i : Nat)
    (inside : i < e.erase.length) :
    ((before ++ e :: after).flatMap SEvent.erase)[
      erasedOffset (before ++ e :: after) before.length + i]? = e.erase[i]? := by
  rw [erasure_split, erasedOffset_at]
  simp [List.getElem?_append, inside]

def sstep (x : Public) (s : Acc) (e : SEvent) : Acc :=
  e.erase.foldl (step x) s

def sexecute (x : Public) (h : History) (r : SRun) : Acc :=
  r.events.foldl (sstep x) ⟨h.table,[],[],[],false⟩

theorem erasure_execute (x : Public) (h : History) (r : SRun) :
    execute x h r.erase = sexecute x h r := by
  simp only [execute, SRun.erase, sexecute, List.foldl_flatMap]
  rfl

/-- Query first: save appends a completion receipt without changing the table. -/
theorem commit_order (x : Public) (s : Acc) (t : Tree) (l : Leaf)
    (v : State) (p c : Bool) (o : State × List Bytes) :
    sstep x s (.commit t l v p c o) =
      { step x s (.query (.leaf l.tag l.payload l.salt) v p c o) with
        tr := (step x s (.query (.leaf l.tag l.payload l.salt) v p c o)).tr ++ [l.saved] } := rfl

/-- The node receives the cached word when present, exactly as an ordinary query. -/
theorem buildNode_step (x : Public) (s : Acc) (id : CommitmentId) (t : Tree)
    (level index le re : Nat) (l r v : State) (p c : Bool) (o : State × List Bytes) :
    sstep x s (.buildNode id t level index le re l r v p c o) =
      readOne s (frameAddress x (.node l r),v) := rfl

theorem buildNode_received (x : Public) (s : Acc) (id : CommitmentId) (t : Tree)
    (level index le re : Nat) (l r v : State) (p c : Bool) (o : State × List Bytes) :
    (sstep x s (.buildNode id t level index le re l r v p c o)).log =
      s.log ++ [(frameAddress x (.node l r),
        (s.table (frameAddress x (.node l r))).getD v)] := rfl

theorem treeBuilt_step (x : Public) (s : Acc) (id : CommitmentId) (t : Tree)
    (height rootEvent : Nat) (root : State) :
    sstep x s (.treeBuilt id t height rootEvent root) = s := rfl

/-- All existing observers (including every SourceCall field) factor through
    erasure, even if two structured runs carry different ownership syntax. -/
theorem observers_erasure (x : Public) (h : History) (r s : SRun)
    (same : r.erase = s.erase) :
    source x h (replay x h r.erase) = source x h (replay x h s.erase) ∧
    drawn x h (replay x h r.erase) = drawn x h (replay x h s.erase) ∧
    scope x h (replay x h r.erase) = scope x h (replay x h s.erase) ∧
    trace x h (replay x h r.erase) = trace x h (replay x h s.erase) ∧
    openedObserver x h (replay x h r.erase) = openedObserver x h (replay x h s.erase) ∧
    pole x h (replay x h r.erase) = pole x h (replay x h s.erase) := by
  rw [same]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Origin where
  | outside (occurrence : Nat)
  | ordinary (call event : Nat)
  | owned (call event : Nat) (tag : Tag)
  | ownedNode (call event : Nat) (instanceId : CommitmentId) (tree : Tree)
      (level index : Nat)
  deriving DecidableEq

structure Read where
  address : Bytes
  answer : State
  origin : Origin

/-- Origin.event always counts STRUCTURED events; k counts all occurrences.
    Payload origin annotations remain untouched; their observer indices count reads. -/
def eventOrigin (k j : Nat) : SEvent → Origin
  | .commit t l _ _ _ _ => .owned k j ⟨l.instanceId,t,l.position⟩
  | .buildNode id t level index _ _ _ _ _ _ _ _ => .ownedNode k j id t level index
  | _ => .ordinary k j

def eventLedger (x : Public) (k j : Nat) (e : SEvent) : List Read :=
  (e.erase.flatMap (eventReads x)).map fun av => ⟨av.1,av.2,eventOrigin k j e⟩

def callLedger (x : Public) (k : Nat) : Nat → List SEvent → List Read
  | _, [] => []
  | j, e :: es => eventLedger x k j e ++ callLedger x k (j+1) es

/-- Indices are positions in the ordered occurrence list, including outside reads.
    They cannot be reused by supplying a caller-chosen index. -/
inductive Occurrence where
  | call (run : SRun)
  | outside (address : Bytes) (answer : State)

def occurrenceLedger (x : Public) (k : Nat) : Occurrence → List Read
  | .call r => callLedger x k 0 r.events
  | .outside a v => [⟨a,v,.outside k⟩]

structure PrefixState where
  history : History
  ledger : List Read

def empty : PrefixState := ⟨⟨fun _ => none,[],[]⟩,[]⟩

/-- The original execute and History update, not a replacement interpreter.
    An outside query uses the original readOne; answers are memoized there. -/
def advance (x : Public) (k : Nat) (s : PrefixState) (o : Occurrence) : PrefixState :=
  let h := match o with
    | .call r =>
        let a := execute x s.history r.erase
        { table := a.table, log := s.history.log ++ a.log,
          replies := s.history.replies ++ [r.result] : History }
    | .outside a v =>
        let z := readOne ⟨s.history.table,[],[],[],false⟩ (a,v)
        { s.history with table := z.table, log := s.history.log ++ z.log }
  ⟨h, s.ledger ++ occurrenceLedger x k o⟩

def replayFrom (x : Public) : Nat → PrefixState → List Occurrence → PrefixState
  | _, s, [] => s
  | k, s, o :: os => replayFrom x (k+1) (advance x k s o) os

def runPrefix (x : Public) (os : List Occurrence) : PrefixState := replayFrom x 0 empty os

/-- First chronological read. Later cache hits never overwrite its origin. -/
def first : List Read → Bytes → Option Read
  | [], _ => none
  | r :: rs, a => if r.address = a then some r else first rs a

def origins (s : PrefixState) (a : Bytes) : Option Origin := (first s.ledger a).map Read.origin

/-- Exact first-definer specification, with no earlier read of this address. -/
def FirstAt (rs : List Read) (a : Bytes) (r : Read) : Prop :=
  ∃ before after, rs = before ++ r :: after ∧ r.address = a ∧
    ∀ q ∈ before, q.address ≠ a

theorem first_spec (rs : List Read) (a : Bytes) (r : Read) :
    first rs a = some r ↔ FirstAt rs a r := by
  induction rs with
  | nil => simp [first, FirstAt]
  | cons q qs ih =>
    by_cases hit : q.address = a
    · simp only [first, if_pos hit, Option.some.injEq]
      constructor
      · intro eq; subst r; exact ⟨[],qs,rfl,hit,by simp⟩
      · rintro ⟨before,after,eq,ra,prior⟩
        cases before with
        | nil => simpa using (List.cons.inj eq).1
        | cons b bs =>
          have qb : q = b := (List.cons.inj eq).1
          exact False.elim ((prior q (by simp [← qb])) hit)
    · simp only [first, if_neg hit, ih]
      constructor
      · rintro ⟨before,after,eq,ra,prior⟩
        refine ⟨q :: before,after,by simp [eq],ra,?_⟩
        intro b mem
        rcases List.mem_cons.mp mem with h | h
        · subst b; exact hit
        · exact prior b h
      · rintro ⟨before,after,eq,ra,prior⟩
        cases before with
        | nil =>
          have qr : q = r := (List.cons.inj eq).1
          exact False.elim (hit (qr ▸ ra))
        | cons b bs =>
          refine ⟨bs,after,(List.cons.inj eq).2,ra,?_⟩
          intro z mem; exact prior z (by simp [mem])

theorem first_append (rs more : List Read) (a : Bytes) :
    first (rs ++ more) a = (first rs a).or (first more a) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, first]
    split <;> simp_all

/-- Reports a cached definer rather than the current event's ownership tag. -/
def report (s : PrefixState) (a : Bytes) : Option Origin := origins s a

theorem cache_hit (rs more : List Read) (a : Bytes) (r : Read)
    (hit : first rs a = some r) : first (rs ++ more) a = some r := by
  rw [first_append, hit]; rfl

/-- Domain lemma for the existing memoized read, including cache hits. -/
theorem readOne_none (s : Acc) (av : Bytes × State) (a : Bytes) :
    (readOne s av).table a = none ↔ s.table a = none ∧ av.1 ≠ a := by
  by_cases eq : a = av.1
  · subst a
    cases h : s.table av.1 <;> simp [readOne, completeEntry, h]
  · simp [readOne, completeEntry, eq, Ne.symm eq]

theorem readFold_none (rs : List (Bytes × State)) (s : Acc) (a : Bytes) :
    (rs.foldl readOne s).table a = none ↔
      s.table a = none ∧ ∀ av ∈ rs, av.1 ≠ a := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih => simp [List.foldl_cons, ih, readOne_none, and_assoc]

theorem step_none (x : Public) (s : Acc) (e : Event) (a : Bytes) :
    (step x s e).table a = none ↔
      s.table a = none ∧ ∀ av ∈ eventReads x e, av.1 ≠ a := by
  cases e with
  | save l => simp [step, eventReads]
  | «prefix» attempt d b => exact readFold_none _ _ _
  | query f v p c o => simp [step, eventReads, readOne_none]
  | opening l =>
    by_cases eq : a = l.address
    · subst a
      cases ht : s.table l.address <;>
        simp [step, eventReads, ht, readOne_none, completeEntry]
    · cases ht : s.table l.address <;>
        simp [step, eventReads, ht, readOne_none, completeEntry, eq, Ne.symm eq]

theorem events_none (x : Public) (es : List Event) (s : Acc) (a : Bytes) :
    (es.foldl (step x) s).table a = none ↔
      s.table a = none ∧ ∀ av ∈ es.flatMap (eventReads x), av.1 ≠ a := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, step_none, List.flatMap_cons,
      List.mem_append, or_imp, forall_and, and_assoc]

theorem first_none (rs : List Read) (a : Bytes) :
    first rs a = none ↔ ∀ r ∈ rs, r.address ≠ a := by
  induction rs with
  | nil => simp [first]
  | cons r rs ih =>
    by_cases eq : r.address = a <;> simp [first, eq, ih]

theorem eventLedger_none (x : Public) (k j : Nat) (e : SEvent) (a : Bytes) :
    first (eventLedger x k j e) a = none ↔
      ∀ av ∈ e.erase.flatMap (eventReads x), av.1 ≠ a := by
  rw [first_none]
  constructor
  · intro h av mem
    exact h ⟨av.1,av.2,eventOrigin k j e⟩ (List.mem_map.mpr ⟨av,mem,rfl⟩)
  · intro h r mem
    obtain ⟨av,hm,eq⟩ := List.mem_map.mp mem
    subst r
    exact h av hm

theorem call_none (x : Public) (k j : Nat) (es : List SEvent) (s : Acc) (a : Bytes) :
    ((es.flatMap SEvent.erase).foldl (step x) s).table a = none ↔
      s.table a = none ∧ first (callLedger x k j es) a = none := by
  induction es generalizing j s with
  | nil => simp [callLedger, first]
  | cons e es ih =>
    rw [List.flatMap_cons, List.foldl_append, ih, events_none, callLedger,
      first_append, Option.or_eq_none_iff, eventLedger_none, and_assoc]

/-- Table support and origin support coincide from the specified empty boundary. -/
def Aligned (s : PrefixState) : Prop :=
  ∀ a, s.history.table a = none ↔ first s.ledger a = none

theorem advance_aligned (x : Public) (k : Nat) (s : PrefixState)
    (o : Occurrence) (aligned : Aligned s) : Aligned (advance x k s o) := by
  intro a
  cases o with
  | call r =>
    change ((r.events.flatMap SEvent.erase).foldl (step x)
      ⟨s.history.table,[],[],[],false⟩).table a = none ↔
        first (s.ledger ++ callLedger x k 0 r.events) a = none
    rw [call_none, first_append, Option.or_eq_none_iff]
    exact and_congr (aligned a) Iff.rfl
  | outside b v =>
    change (readOne ⟨s.history.table,[],[],[],false⟩ (b,v)).table a = none ↔
      first (s.ledger ++ [⟨b,v,.outside k⟩]) a = none
    rw [readOne_none, first_append, Option.or_eq_none_iff]
    exact and_congr (aligned a) (by simp [first_none])

theorem replay_aligned (x : Public) (os : List Occurrence) (k : Nat)
    (s : PrefixState) (aligned : Aligned s) : Aligned (replayFrom x k s os) := by
  induction os generalizing k s with
  | nil => exact aligned
  | cons o os ih => exact ih (k+1) (advance x k s o) (advance_aligned x k s o aligned)

theorem prefix_aligned (x : Public) (os : List Occurrence) : Aligned (runPrefix x os) :=
  replay_aligned x os 0 empty (by intro a; simp [empty, first])

/-- Origin is determined solely by the first ordered read in the prefix. -/
theorem origin_first (x : Public) (os : List Occurrence) (a : Bytes) (o : Origin) :
    origins (runPrefix x os) a = some o ↔
      ∃ r, FirstAt (runPrefix x os).ledger a r ∧ r.origin = o := by
  simp only [origins, Option.map_eq_some_iff]
  constructor
  · rintro ⟨r,hr,ho⟩; exact ⟨r,(first_spec _ _ _).mp hr,ho⟩
  · rintro ⟨r,hr,ho⟩; exact ⟨r,(first_spec _ _ _).mpr hr,ho⟩

/-- Every address in the actual memoized table has precisely this first definer. -/
theorem table_origin_first (x : Public) (os : List Occurrence) (a : Bytes)
    (present : (runPrefix x os).history.table a ≠ none) :
    ∃ r, FirstAt (runPrefix x os).ledger a r ∧
      origins (runPrefix x os) a = some r.origin := by
  have hn : first (runPrefix x os).ledger a ≠ none :=
    fun h => present ((prefix_aligned x os a).mpr h)
  cases hf : first (runPrefix x os).ledger a with
  | none => exact False.elim (hn hf)
  | some r => exact ⟨r,(first_spec _ _ _).mp hf,by simp [origins,hf]⟩

/-- Classification returns the entire first prover origin for REUSE. -/
inductive Class where
  | owned
  | reuse (definer : Origin)
  | outside (occurrence : Nat)
  deriving DecidableEq

def classify (wanted : Origin) : Origin → Class
  | .outside n => .outside n
  | o => if o = wanted then .owned else .reuse o

def Owned (wanted found : Origin) : Prop := found = wanted
def Reuse (wanted found : Origin) : Prop :=
  (∃ k j, found = .ordinary k j) ∨
  (∃ k j t, found = .owned k j t ∧ found ≠ wanted) ∨
  (∃ k j id t level index, found = .ownedNode k j id t level index ∧ found ≠ wanted)
def Outside (found : Origin) : Prop := ∃ n, found = .outside n

/-- Disjoint, exhaustive cases; equality includes call/event and the complete tag.
    No assumption of hash/address injectivity, distinct roots or fresh salts. -/
theorem classification (k j : Nat) (t : Tag) (found : Origin) :
    (Owned (.owned k j t) found ∨ Reuse (.owned k j t) found ∨ Outside found) ∧
    ¬ (Owned (.owned k j t) found ∧ Reuse (.owned k j t) found) ∧
    ¬ (Owned (.owned k j t) found ∧ Outside found) ∧
    ¬ (Reuse (.owned k j t) found ∧ Outside found) := by
  cases found with
  | outside n => simp [Owned, Reuse, Outside]
  | ordinary n e => simp [Owned, Reuse, Outside]
  | owned n e u =>
    by_cases eq : Origin.owned n e u = .owned k j t
    · simp [Owned, Reuse, Outside, eq]
    · refine ⟨Or.inr (Or.inl (Or.inr (Or.inl ⟨n,e,u,rfl,eq⟩))), ?_, ?_, ?_⟩
      · simp [Owned, eq]
      · simp [Outside]
      · simp [Outside]

  | ownedNode n e id tree level index => simp [Owned, Reuse, Outside]

/-- Node counterpart: full call/event/instance/tree/level/index identity. -/
theorem node_classification (k j : Nat) (id : CommitmentId) (t : Tree)
    (level index : Nat) (found : Origin) :
    (Owned (.ownedNode k j id t level index) found ∨
      Reuse (.ownedNode k j id t level index) found ∨ Outside found) ∧
    ¬ (Owned (.ownedNode k j id t level index) found ∧
      Reuse (.ownedNode k j id t level index) found) ∧
    ¬ (Owned (.ownedNode k j id t level index) found ∧ Outside found) ∧
    ¬ (Reuse (.ownedNode k j id t level index) found ∧ Outside found) := by
  cases found with
  | outside n => simp [Owned, Reuse, Outside]
  | ordinary n e => simp [Owned, Reuse, Outside]
  | owned n e u => simp [Owned, Reuse, Outside]
  | ownedNode n e other tree lev idx =>
    by_cases eq : Origin.ownedNode n e other tree lev idx = .ownedNode k j id t level index
    · simp [Owned, Reuse, Outside, eq]
    · refine ⟨Or.inr (Or.inl (Or.inr (Or.inr ⟨n,e,other,tree,lev,idx,rfl,eq⟩))), ?_, ?_, ?_⟩
      · simp [Owned, eq]
      · simp [Outside]
      · simp [Outside]

/-- Receipt identity is its commit EVENT occurrence, not just a matching address. -/
structure Receipt where
  call : Nat
  event : Nat
  tree : Tree
  leaf : Leaf

def Receipt.owner (r : Receipt) : Origin :=
  .owned r.call r.event ⟨r.leaf.instanceId,r.tree,r.leaf.position⟩

def Receipt.at (r : Receipt) (os : List Occurrence) : Prop :=
  ∃ before after run es fs answer p c o,
    os = before ++ .call run :: after ∧ before.length = r.call ∧
    run.events = es ++ .commit r.tree r.leaf answer p c o :: fs ∧ es.length = r.event

theorem commit_nonempty (x : Public) (k j : Nat) (before after : List SEvent)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes) :
    first (callLedger x k j (before ++ .commit t l v p c o :: after)) l.address ≠ none := by
  induction before generalizing j with
  | nil =>
    simp [callLedger, eventLedger, SEvent.erase, eventReads, frameAddress, Leaf.address, first]
  | cons e es ih =>
    rw [List.cons_append, callLedger, first_append]
    intro hn
    exact ih (j+1) (Option.or_eq_none_iff.mp hn).2

theorem replayFrom_append (x : Public) (before after : List Occurrence)
    (k : Nat) (s : PrefixState) :
    replayFrom x k s (before ++ after) =
      replayFrom x (k + before.length) (replayFrom x k s before) after := by
  induction before generalizing k s with
  | nil => simp [replayFrom]
  | cons o os ih =>
    simp [replayFrom, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem replay_extends (x : Public) (os : List Occurrence) (k : Nat) (s : PrefixState) :
    ∃ more, (replayFrom x k s os).ledger = s.ledger ++ more := by
  induction os generalizing k s with
  | nil => exact ⟨[],by simp [replayFrom]⟩
  | cons o os ih =>
    obtain ⟨more,hm⟩ := ih (k+1) (advance x k s o)
    exact ⟨occurrenceLedger x k o ++ more, by simpa [replayFrom,advance,List.append_assoc] using hm⟩

/-- A syntactic receipt always has a definer, even in a refused run. -/
theorem receipt_has_origin (x : Public) (os : List Occurrence) (r : Receipt)
    (atReceipt : r.at os) : ∃ found, report (runPrefix x os) r.leaf.address = some found := by
  obtain ⟨before,after,run,es,fs,v,p,c,o,hist,_,events,_⟩ := atReceipt
  subst os
  have hn := commit_nonempty x before.length 0 es fs r.tree r.leaf v p c o
  rw [← events] at hn
  let s := replayFrom x 0 empty before
  obtain ⟨more,hm⟩ := replay_extends x after (before.length+1) (advance x before.length s (.call run))
  have hfinal : (runPrefix x (before ++ Occurrence.call run :: after)).ledger =
      s.ledger ++ callLedger x before.length 0 run.events ++ more := by
    simpa [runPrefix, replayFrom_append, replayFrom, s, advance, occurrenceLedger] using hm
  have notnone : first (runPrefix x (before ++ Occurrence.call run :: after)).ledger r.leaf.address ≠ none := by
    rw [hfinal, first_append, first_append]
    intro h
    exact hn (Option.or_eq_none_iff.mp (Option.or_eq_none_iff.mp h).1).2
  cases hf : first (runPrefix x (before ++ Occurrence.call run :: after)).ledger r.leaf.address with
  | none => exact False.elim (notnone hf)
  | some q => exact ⟨q.origin,by simp [report,origins,hf]⟩

theorem receipt_classification (x : Public) (os : List Occurrence) (r : Receipt)
    (atReceipt : r.at os) :
    ∃ found, report (runPrefix x os) r.leaf.address = some found ∧
      (Owned r.owner found ∨ Reuse r.owner found ∨ Outside found) ∧
      ¬ (Owned r.owner found ∧ Reuse r.owner found) ∧
      ¬ (Owned r.owner found ∧ Outside found) ∧
      ¬ (Reuse r.owner found ∧ Outside found) := by
  obtain ⟨found,hf⟩ := receipt_has_origin x os r atReceipt
  exact ⟨found,hf,classification r.call r.event _ found⟩

/-- Syntactic node occurrence, without child-link or fold assumptions. -/
structure NodeReceipt where
  call : Nat
  event : Nat
  instanceId : CommitmentId
  tree : Tree
  level : Nat
  index : Nat
  left : State
  right : State

def NodeReceipt.owner (r : NodeReceipt) : Origin :=
  .ownedNode r.call r.event r.instanceId r.tree r.level r.index

def NodeReceipt.address (x : Public) (r : NodeReceipt) : Bytes :=
  frameAddress x (.node r.left r.right)

def NodeReceipt.at (r : NodeReceipt) (os : List Occurrence) : Prop :=
  ∃ before after run es fs le re answer p c o,
    os = before ++ .call run :: after ∧ before.length = r.call ∧
    run.events = es ++ .buildNode r.instanceId r.tree r.level r.index le re
      r.left r.right answer p c o :: fs ∧ es.length = r.event

theorem node_nonempty (x : Public) (k j : Nat) (before after : List SEvent)
    (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (l r v : State) (p c : Bool) (o : State × List Bytes) :
    first (callLedger x k j (before ++
      .buildNode id t level index le re l r v p c o :: after))
      (frameAddress x (.node l r)) ≠ none := by
  induction before generalizing j with
  | nil => simp [callLedger, eventLedger, SEvent.erase, eventReads, first]
  | cons e es ih =>
    rw [List.cons_append, callLedger, first_append]
    intro hn
    exact ih (j+1) (Option.or_eq_none_iff.mp hn).2

theorem node_has_origin (x : Public) (os : List Occurrence) (r : NodeReceipt)
    (atReceipt : r.at os) : ∃ found, report (runPrefix x os) (r.address x) = some found := by
  obtain ⟨before,after,run,es,fs,le,re,v,p,c,o,hist,_,events,_⟩ := atReceipt
  subst os
  have hn := node_nonempty x before.length 0 es fs r.instanceId r.tree r.level r.index le re r.left r.right v p c o
  rw [← events] at hn
  let s := replayFrom x 0 empty before
  obtain ⟨more,hm⟩ := replay_extends x after (before.length+1) (advance x before.length s (.call run))
  have hfinal : (runPrefix x (before ++ Occurrence.call run :: after)).ledger =
      s.ledger ++ callLedger x before.length 0 run.events ++ more := by
    simpa [runPrefix, replayFrom_append, replayFrom, s, advance, occurrenceLedger] using hm
  have notnone : first (runPrefix x (before ++ Occurrence.call run :: after)).ledger (r.address x) ≠ none := by
    rw [hfinal, first_append, first_append]
    intro h
    exact hn (Option.or_eq_none_iff.mp (Option.or_eq_none_iff.mp h).1).2
  cases hf : first (runPrefix x (before ++ Occurrence.call run :: after)).ledger (r.address x) with
  | none => exact False.elim (notnone hf)
  | some q => exact ⟨q.origin,by simp [report,origins,hf]⟩

theorem node_receipt_classification (x : Public) (os : List Occurrence) (r : NodeReceipt)
    (atReceipt : r.at os) :
    ∃ found, report (runPrefix x os) (r.address x) = some found ∧
      (Owned r.owner found ∨ Reuse r.owner found ∨ Outside found) ∧
      ¬ (Owned r.owner found ∧ Reuse r.owner found) ∧
      ¬ (Owned r.owner found ∧ Outside found) ∧
      ¬ (Reuse r.owner found ∧ Outside found) := by
  obtain ⟨found,hf⟩ := node_has_origin x os r atReceipt
  exact ⟨found,hf,node_classification r.call r.event r.instanceId r.tree r.level r.index found⟩

/-- Result-blind execution and provenance; bottom is retained as an occurrence. -/
def SRun.withResult (r : SRun) (result : Reply) : SRun := { r with result := result }

theorem refusal_events (x : Public) (h : History) (r : SRun) (result : Reply) :
    execute x h (r.withResult result).erase = execute x h r.erase := rfl

theorem refusal_ledger (x : Public) (k : Nat) (r : SRun) (result : Reply) :
    occurrenceLedger x k (.call (r.withResult result)) = occurrenceLedger x k (.call r) := rfl

/-- Replacing any earlier call's publication decision leaves the entire ledger
    of a continuation unchanged. History.replies still records the actual result. -/
theorem replay_ledger (x : Public) (os : List Occurrence) (k : Nat)
    (s u : PrefixState) (same : s.ledger = u.ledger) :
    (replayFrom x k s os).ledger = (replayFrom x k u os).ledger := by
  induction os generalizing k s u with
  | nil => exact same
  | cons o os ih =>
    apply ih
    simp only [advance]
    exact congrArg (fun l => l ++ occurrenceLedger x k o) same

theorem refusal_retry (x : Public) (k : Nat) (s : PrefixState) (r : SRun)
    (published : Reply) (tail : List Occurrence) :
    (replayFrom x (k+1) (advance x k s (.call (r.withResult none))) tail).ledger =
    (replayFrom x (k+1) (advance x k s (.call (r.withResult published))) tail).ledger := by
  apply replay_ledger
  rfl

theorem refusal_classification (x : Public) (k : Nat) (s : PrefixState) (r : SRun)
    (published : Reply) (tail : List Occurrence) (a : Bytes) :
    report (replayFrom x (k+1) (advance x k s (.call (r.withResult none))) tail) a =
    report (replayFrom x (k+1) (advance x k s (.call (r.withResult published))) tail) a := by
  unfold report origins
  rw [refusal_retry]

theorem cache_report (x : Public) (k : Nat) (s : PrefixState) (os : List Occurrence)
    (a : Bytes) (r : Read) (hit : first s.ledger a = some r) :
    report (replayFrom x k s os) a = some r.origin := by
  obtain ⟨more,hm⟩ := replay_extends x os k s
  simp only [report,origins,hm,cache_hit s.ledger more a r hit,Option.map_some]

theorem retry_distinct (k n j e : Nat) (t u : Tag) (later : k ≠ n) :
    Origin.owned k j t ≠ Origin.owned n e u := by
  intro eq
  exact later (Origin.owned.inj eq).1

theorem retry_node_distinct (k n j e : Nat) (id other : CommitmentId)
    (t u : Tree) (level index lev idx : Nat) (later : k ≠ n) :
    Origin.ownedNode k j id t level index ≠ Origin.ownedNode n e other u lev idx := by
  intro eq
  exact later (Origin.ownedNode.inj eq).1

#print axioms erasure_split
#print axioms erasedOffset_at
#print axioms erased_event_at
#print axioms buildNode_step
#print axioms buildNode_received
#print axioms treeBuilt_step
#print axioms node_classification
#print axioms node_nonempty
#print axioms node_has_origin
#print axioms node_receipt_classification
#print axioms retry_node_distinct
#print axioms erasure_execute
#print axioms commit_order
#print axioms observers_erasure
#print axioms prefix_aligned
#print axioms table_origin_first
#print axioms receipt_classification
#print axioms refusal_classification
#print axioms cache_report
#print axioms origin_first
#print axioms cache_hit
#print axioms classification
#print axioms refusal_retry
#print axioms retry_distinct
end PVSim.Round23.Provenance
end
