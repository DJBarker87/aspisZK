# Round 53 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR53OwningRead.lean (complete source with line numbers)

```lean
   1 import AspisRR52FirstDefiner
   2 
   3 /-! Owning reads are distinct from first definers. The cache equations below
   4 are unconditional interpreter facts. They do not supply missing ownership
   5 coverage for the all-query receivedRoots observer. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round53
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw
  11 open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
  12 attribute [local instance] Classical.propDecidable
  13 
  14 /-- One table value per address: later attempted completions preserve it. -/
  15 theorem completion_preserves (tab : Bytes → Option State) (a b : Bytes)
  16     (v w : State) (hit : tab a = some v) :
  17     Repaired.completeEntry tab b w a = some v := by
  18   by_cases eq : a = b
  19   · subst b; simp [Repaired.completeEntry,hit]
  20   · simp [Repaired.completeEntry,eq,hit]
  21 
  22 theorem read_preserves (s : Acc) (a : Bytes) (v : State)
  23     (av : Bytes × State) (hit : s.table a = some v) :
  24     (readOne s av).table a = some v :=
  25   completion_preserves s.table a av.1 v _ hit
  26 
  27 theorem reads_preserve (s : Acc) (a : Bytes) (v : State)
  28     (rs : List (Bytes × State)) (hit : s.table a = some v) :
  29     (rs.foldl readOne s).table a = some v := by
  30   induction rs generalizing s with
  31   | nil => exact hit
  32   | cons q qs ih => exact ih (readOne s q) (read_preserves s a v q hit)
  33 
  34 theorem step_preserves (x : Public) (s : Acc) (a : Bytes) (v : State)
  35     (e : Event) (hit : s.table a = some v) :
  36     (step x s e).table a = some v := by
  37   cases e with
  38   | save l => exact hit
  39   | «prefix» attempt d b => exact reads_preserve s a v _ hit
  40   | query f w p c o => exact read_preserves s a v _ hit
  41   | opening l =>
  42     cases h : s.table l.address with
  43     | some w =>
  44       simp only [PVSim.Round23.step,h]
  45       exact read_preserves _ a v _ hit
  46     | none =>
  47       simp only [PVSim.Round23.step,h]
  48       apply read_preserves
  49       exact completion_preserves s.table a l.address v l.label hit
  50 
  51 theorem events_preserve (x : Public) (s : Acc) (a : Bytes) (v : State)
  52     (es : List Event) (hit : s.table a = some v) :
  53     (es.foldl (step x) s).table a = some v := by
  54   induction es generalizing s with
  55   | nil => exact hit
  56   | cons e es ih => exact ih (step x s e) (step_preserves x s a v e hit)
  57 
  58 /-- An owning read consumes the cached value, regardless of who defined it.
  59 In particular this also applies when that definer was outside. -/
  60 theorem owning_cache_read (x : Public) (s : Acc) (id : CommitmentId) (t : Tree)
  61     (level index le re : Nat) (a b fallback value : State) (p c : Bool)
  62     (o : State × List Bytes) (hit : s.table (Fixed.nodeAddress a b) = some value) :
  63     (sstep x s (.buildNode id t level index le re a b fallback p c o)).log =
  64       s.log ++ [(Fixed.nodeAddress a b,value)] ∧
  65     (sstep x s (.buildNode id t level index le re a b fallback p c o)).table
  66       (Fixed.nodeAddress a b) = some value := by
  67   constructor
  68   · simpa [frameAddress,hit] using
  69       buildNode_received x s id t level index le re a b fallback p c o
  70   · rw [buildNode_step]
  71     exact read_preserves s _ value _ hit
  72 
  73 /-- An ordinary query followed by arbitrary intervening replay events and
  74 an owning read of the same address returns exactly the ordinary query's
  75 RECEIVED value, even when both fallback annotations differ from that value. -/
  76 theorem ordinary_then_owning_read (x : Public) (s : Acc) (id : CommitmentId)
  77     (t : Tree) (level index le re : Nat) (a b firstFallback fallback : State)
  78     (p c : Bool) (o : State × List Bytes) (between : List Event) :
  79     let address := Fixed.nodeAddress a b
  80     let value := (s.table address).getD firstFallback
  81     let after := (step x s (.query (.node a b) firstFallback p c o))
  82     let beforeOwner := between.foldl (step x) after
  83     (sstep x beforeOwner (.buildNode id t level index le re a b fallback p c o)).log =
  84       beforeOwner.log ++ [(address,value)] := by
  85   dsimp only
  86   have firstHit : (step x s (.query (.node a b) firstFallback p c o)).table
  87       (Fixed.nodeAddress a b) = some ((s.table (Fixed.nodeAddress a b)).getD firstFallback) := by
  88     cases hit : s.table (Fixed.nodeAddress a b) <;>
  89       simp [PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,frameAddress,hit]
  90   exact (owning_cache_read x _ id t level index le re a b fallback _ p c o
  91     (events_preserve x _ _ _ between firstHit)).1
  92 
  93 /-- If an outside read first fills this address, a later owning build
  94 consumes that planted value. This is a deterministic cache fact, not the
  95 salt-guessing probability law. Freshness is the named first-definer case. -/
  96 theorem fresh_outside_then_owning_read (x : Public) (s : Acc)
  97     (id : CommitmentId) (t : Tree) (level index le re : Nat)
  98     (a b planted fallback : State) (p c : Bool) (o : State × List Bytes)
  99     (between : List Event) (fresh : s.table (Fixed.nodeAddress a b) = none) :
 100     let beforeOwner := between.foldl (step x) (readOne s (Fixed.nodeAddress a b,planted))
 101     (sstep x beforeOwner (.buildNode id t level index le re a b fallback p c o)).log =
 102       beforeOwner.log ++ [(Fixed.nodeAddress a b,planted)] := by
 103   dsimp only
 104   have installed : (readOne s (Fixed.nodeAddress a b,planted)).table
 105       (Fixed.nodeAddress a b) = some planted := by
 106     simp [readOne,Repaired.completeEntry,fresh]
 107   exact (owning_cache_read x _ id t level index le re a b fallback planted p c o
 108     (events_preserve x _ _ _ between installed)).1
 109 
 110 /-- Expected height and position are checked at the actual structured event.
 111 The owner here is the reader's tag, not report's first-definer tag. -/
 112 theorem completed_root_read (x : Public) (h : History) (r : SRun)
 113     (good : Round50.WellFormedTree x h r) (done : Nat) (id : CommitmentId)
 114     (t : Tree) (height rootEvent : Nat) (root : State)
 115     (marker : r.eventAt done = some (.treeBuilt id t (height+1) rootEvent root)) :
 116     ∃ le re a b fallback p c o,
 117       r.eventAt rootEvent = some (.buildNode id t height 0 le re a b fallback p c o) ∧
 118       Round50.receivedAt x h r rootEvent (Fixed.nodeAddress a b) fallback = root ∧
 119       eventOrigin 0 rootEvent (.buildNode id t height 0 le re a b fallback p c o) =
 120         .ownedNode 0 rootEvent id t height 0 := by
 121   obtain ⟨build,eventEq,rootEq,valid,_⟩ := good.2.2 done id t (height+1) rootEvent root marker
 122   cases build with
 123   | node j left right value =>
 124     obtain ⟨fallback,p,c,o,atEvent,received⟩ := valid.2.2.1
 125     change j = rootEvent at eventEq
 126     change value = root at rootEq
 127     subst j
 128     subst value
 129     exact ⟨left.event,right.event,left.root,right.root,fallback,p,c,o,atEvent,received,rfl⟩
 130 
 131 /-- Once a reader is located, ordinary first definers do not affect this
 132 Owned/Reuse split. These predicates compare reader occurrences; they are not
 133 by themselves the operational security events or their numerical charges. -/
 134 theorem reader_classification (wantedCall wantedEvent call event : Nat)
 135     (wantedId id : CommitmentId) (wantedTree tree : Tree)
 136     (wantedLevel wantedIndex level index : Nat) :
 137     Owned (.ownedNode wantedCall wantedEvent wantedId wantedTree wantedLevel wantedIndex)
 138       (.ownedNode call event id tree level index) ∨
 139     Reuse (.ownedNode wantedCall wantedEvent wantedId wantedTree wantedLevel wantedIndex)
 140       (.ownedNode call event id tree level index) := by
 141   by_cases eq : Origin.ownedNode call event id tree level index =
 142       .ownedNode wantedCall wantedEvent wantedId wantedTree wantedLevel wantedIndex
 143   · exact Or.inl eq
 144   · exact Or.inr (Or.inr (Or.inr ⟨call,event,id,tree,level,index,rfl,eq⟩))
 145 
 146 /-- The exact round-52 witness has NO owning read or completion marker.
 147 Consequently an owning-read association for that witness cannot be inferred
 148 from its well-formedness or the presence of its answer in drawn.roots. -/
 149 theorem ordinary_has_no_owning_read (a b v : State) :
 150     (∀ j id t level index le re left right answer p c o,
 151       (Round49.nodeOnly a b v).eventAt j ≠
 152         some (.buildNode id t level index le re left right answer p c o)) ∧
 153     (∀ j id t height rootEvent root,
 154       (Round49.nodeOnly a b v).eventAt j ≠
 155         some (.treeBuilt id t height rootEvent root)) := by
 156   constructor
 157   · intro j id t level index le re left right answer p c o
 158     cases j <;> simp [SRun.eventAt,Round49.nodeOnly]
 159   · intro j id t height rootEvent root
 160     cases j <;> simp [SRun.eventAt,Round49.nodeOnly]
 161 
 162 #print axioms completion_preserves
 163 #print axioms read_preserves
 164 #print axioms reads_preserve
 165 #print axioms step_preserves
 166 #print axioms events_preserve
 167 #print axioms owning_cache_read
 168 #print axioms ordinary_then_owning_read
 169 #print axioms fresh_outside_then_owning_read
 170 #print axioms completed_root_read
 171 #print axioms reader_classification
 172 #print axioms ordinary_has_no_owning_read
 173 end AspisRR.Round53
 174 end
```
