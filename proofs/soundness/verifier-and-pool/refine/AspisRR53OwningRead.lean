import AspisRR52FirstDefiner

/-! Owning reads are distinct from first definers. The cache equations below
are unconditional interpreter facts. They do not supply missing ownership
coverage for the all-query receivedRoots observer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round53
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- One table value per address: later attempted completions preserve it. -/
theorem completion_preserves (tab : Bytes → Option State) (a b : Bytes)
    (v w : State) (hit : tab a = some v) :
    Repaired.completeEntry tab b w a = some v := by
  by_cases eq : a = b
  · subst b; simp [Repaired.completeEntry,hit]
  · simp [Repaired.completeEntry,eq,hit]

theorem read_preserves (s : Acc) (a : Bytes) (v : State)
    (av : Bytes × State) (hit : s.table a = some v) :
    (readOne s av).table a = some v :=
  completion_preserves s.table a av.1 v _ hit

theorem reads_preserve (s : Acc) (a : Bytes) (v : State)
    (rs : List (Bytes × State)) (hit : s.table a = some v) :
    (rs.foldl readOne s).table a = some v := by
  induction rs generalizing s with
  | nil => exact hit
  | cons q qs ih => exact ih (readOne s q) (read_preserves s a v q hit)

theorem step_preserves (x : Public) (s : Acc) (a : Bytes) (v : State)
    (e : Event) (hit : s.table a = some v) :
    (step x s e).table a = some v := by
  cases e with
  | save l => exact hit
  | «prefix» attempt d b => exact reads_preserve s a v _ hit
  | query f w p c o => exact read_preserves s a v _ hit
  | opening l =>
    cases h : s.table l.address with
    | some w =>
      simp only [PVSim.Round23.step,h]
      exact read_preserves _ a v _ hit
    | none =>
      simp only [PVSim.Round23.step,h]
      apply read_preserves
      exact completion_preserves s.table a l.address v l.label hit

theorem events_preserve (x : Public) (s : Acc) (a : Bytes) (v : State)
    (es : List Event) (hit : s.table a = some v) :
    (es.foldl (step x) s).table a = some v := by
  induction es generalizing s with
  | nil => exact hit
  | cons e es ih => exact ih (step x s e) (step_preserves x s a v e hit)

/-- An owning read consumes the cached value, regardless of who defined it.
In particular this also applies when that definer was outside. -/
theorem owning_cache_read (x : Public) (s : Acc) (id : CommitmentId) (t : Tree)
    (level index le re : Nat) (a b fallback value : State) (p c : Bool)
    (o : State × List Bytes) (hit : s.table (Fixed.nodeAddress a b) = some value) :
    (sstep x s (.buildNode id t level index le re a b fallback p c o)).log =
      s.log ++ [(Fixed.nodeAddress a b,value)] ∧
    (sstep x s (.buildNode id t level index le re a b fallback p c o)).table
      (Fixed.nodeAddress a b) = some value := by
  constructor
  · simpa [frameAddress,hit] using
      buildNode_received x s id t level index le re a b fallback p c o
  · rw [buildNode_step]
    exact read_preserves s _ value _ hit

/-- An ordinary query followed by arbitrary intervening replay events and
an owning read of the same address returns exactly the ordinary query's
RECEIVED value, even when both fallback annotations differ from that value. -/
theorem ordinary_then_owning_read (x : Public) (s : Acc) (id : CommitmentId)
    (t : Tree) (level index le re : Nat) (a b firstFallback fallback : State)
    (p c : Bool) (o : State × List Bytes) (between : List Event) :
    let address := Fixed.nodeAddress a b
    let value := (s.table address).getD firstFallback
    let after := (step x s (.query (.node a b) firstFallback p c o))
    let beforeOwner := between.foldl (step x) after
    (sstep x beforeOwner (.buildNode id t level index le re a b fallback p c o)).log =
      beforeOwner.log ++ [(address,value)] := by
  dsimp only
  have firstHit : (step x s (.query (.node a b) firstFallback p c o)).table
      (Fixed.nodeAddress a b) = some ((s.table (Fixed.nodeAddress a b)).getD firstFallback) := by
    cases hit : s.table (Fixed.nodeAddress a b) <;>
      simp [PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,frameAddress,hit]
  exact (owning_cache_read x _ id t level index le re a b fallback _ p c o
    (events_preserve x _ _ _ between firstHit)).1

/-- If an outside read first fills this address, a later owning build
consumes that planted value. This is a deterministic cache fact, not the
salt-guessing probability law. Freshness is the named first-definer case. -/
theorem fresh_outside_then_owning_read (x : Public) (s : Acc)
    (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (a b planted fallback : State) (p c : Bool) (o : State × List Bytes)
    (between : List Event) (fresh : s.table (Fixed.nodeAddress a b) = none) :
    let beforeOwner := between.foldl (step x) (readOne s (Fixed.nodeAddress a b,planted))
    (sstep x beforeOwner (.buildNode id t level index le re a b fallback p c o)).log =
      beforeOwner.log ++ [(Fixed.nodeAddress a b,planted)] := by
  dsimp only
  have installed : (readOne s (Fixed.nodeAddress a b,planted)).table
      (Fixed.nodeAddress a b) = some planted := by
    simp [readOne,Repaired.completeEntry,fresh]
  exact (owning_cache_read x _ id t level index le re a b fallback planted p c o
    (events_preserve x _ _ _ between installed)).1

/-- Expected height and position are checked at the actual structured event.
The owner here is the reader's tag, not report's first-definer tag. -/
theorem completed_root_read (x : Public) (h : History) (r : SRun)
    (good : Round50.WellFormedTree x h r) (done : Nat) (id : CommitmentId)
    (t : Tree) (height rootEvent : Nat) (root : State)
    (marker : r.eventAt done = some (.treeBuilt id t (height+1) rootEvent root)) :
    ∃ le re a b fallback p c o,
      r.eventAt rootEvent = some (.buildNode id t height 0 le re a b fallback p c o) ∧
      Round50.receivedAt x h r rootEvent (Fixed.nodeAddress a b) fallback = root ∧
      eventOrigin 0 rootEvent (.buildNode id t height 0 le re a b fallback p c o) =
        .ownedNode 0 rootEvent id t height 0 := by
  obtain ⟨build,eventEq,rootEq,valid,_⟩ := good.2.2 done id t (height+1) rootEvent root marker
  cases build with
  | node j left right value =>
    obtain ⟨fallback,p,c,o,atEvent,received⟩ := valid.2.2.1
    change j = rootEvent at eventEq
    change value = root at rootEq
    subst j
    subst value
    exact ⟨left.event,right.event,left.root,right.root,fallback,p,c,o,atEvent,received,rfl⟩

/-- Once a reader is located, ordinary first definers do not affect this
Owned/Reuse split. These predicates compare reader occurrences; they are not
by themselves the operational security events or their numerical charges. -/
theorem reader_classification (wantedCall wantedEvent call event : Nat)
    (wantedId id : CommitmentId) (wantedTree tree : Tree)
    (wantedLevel wantedIndex level index : Nat) :
    Owned (.ownedNode wantedCall wantedEvent wantedId wantedTree wantedLevel wantedIndex)
      (.ownedNode call event id tree level index) ∨
    Reuse (.ownedNode wantedCall wantedEvent wantedId wantedTree wantedLevel wantedIndex)
      (.ownedNode call event id tree level index) := by
  by_cases eq : Origin.ownedNode call event id tree level index =
      .ownedNode wantedCall wantedEvent wantedId wantedTree wantedLevel wantedIndex
  · exact Or.inl eq
  · exact Or.inr (Or.inr (Or.inr ⟨call,event,id,tree,level,index,rfl,eq⟩))

/-- The exact round-52 witness has NO owning read or completion marker.
Consequently an owning-read association for that witness cannot be inferred
from its well-formedness or the presence of its answer in drawn.roots. -/
theorem ordinary_has_no_owning_read (a b v : State) :
    (∀ j id t level index le re left right answer p c o,
      (Round49.nodeOnly a b v).eventAt j ≠
        some (.buildNode id t level index le re left right answer p c o)) ∧
    (∀ j id t height rootEvent root,
      (Round49.nodeOnly a b v).eventAt j ≠
        some (.treeBuilt id t height rootEvent root)) := by
  constructor
  · intro j id t level index le re left right answer p c o
    cases j <;> simp [SRun.eventAt,Round49.nodeOnly]
  · intro j id t height rootEvent root
    cases j <;> simp [SRun.eventAt,Round49.nodeOnly]

#print axioms completion_preserves
#print axioms read_preserves
#print axioms reads_preserve
#print axioms step_preserves
#print axioms events_preserve
#print axioms owning_cache_read
#print axioms ordinary_then_owning_read
#print axioms fresh_outside_then_owning_read
#print axioms completed_root_read
#print axioms reader_classification
#print axioms ordinary_has_no_owning_read
end AspisRR.Round53
end
