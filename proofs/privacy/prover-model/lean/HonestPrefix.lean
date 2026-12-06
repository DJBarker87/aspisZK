import Provenance

/- Authored mathematical program, not emitted Lean. Slice 1 starts at the
   encoded C1 leaf payload/salt interface and stops after semantic start.
   No encoder, secret derivation, error branch, or source attachment is claimed.
   Receipt roots are retrospective ghost annotations, never query operands. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.PModel
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public Reply)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance

/-- Data interface, with no desired conclusion or oracle answer supplied. -/
structure Input where
  attempt : Nat
  payload : Nat → Bytes
  salt : Nat → State

abbrev Hash := Bytes → State
abbrev Row := Nat → State

def id (d : Input) : CommitmentId := ⟨d.attempt,0⟩
-- C1 tag is 0x71 (the existing source constant).
def leafWord (x : Public) (H : Hash) (d : Input) (i : Nat) : State :=
  H (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)))

def parentRow (x : Public) (H : Hash) (row : Row) : Row := fun i =>
  H (frameAddress x (.node (row (2*i)) (row (2*i+1))))

/-- Independent mathematical binary fold, leaves then parents. -/
def foldRow (x : Public) (H : Hash) (d : Input) : Nat → Row
  | 0 => leafWord x H d
  | n+1 => parentRow x H (foldRow x H d n)

def width (height level : Nat) : Nat := 2^(height-level)
def offset (height : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => offset height l + width height l

def leaf (x : Public) (H : Hash) (d : Input) (root : State) (i : Nat) : Leaf :=
  ⟨id d,root,i,0x71,d.payload i,d.salt i,leafWord x H d i⟩

def leafEvent (x : Public) (H : Hash) (d : Input) (root : State) (i : Nat) : SEvent :=
  .commit .C1 (leaf x H d root i) (leafWord x H d i) false false (root,[])

def nodeEvent (x : Public) (H : Hash) (d : Input) (height level : Nat)
    (row : Row) (i : Nat) : SEvent :=
  .buildNode (id d) .C1 level i (offset height level + 2*i)
    (offset height level + 2*i+1) (row (2*i)) (row (2*i+1))
    (parentRow x H row i) false false (row (2*i),[])

/-- Counted emission loop: appends one computed event per increasing index. -/
def emit {α : Type} (f : Nat → α) : Nat → Nat → List α → List α
  | _, 0, acc => acc
  | i, n+1, acc => emit f (i+1) n (acc ++ [f i])

theorem emit_exact {α : Type} (f : Nat → α) (n i : Nat) (acc : List α) :
    emit f i n acc = acc ++ (List.range' i n).map f := by
  induction n generalizing i acc with
  | zero => simp [emit]
  | succ n ih =>
    simp [emit, ih, List.range'_succ, List.append_assoc]

/-- Program state carries computed labels and ordered structured events. -/
def build (x : Public) (H : Hash) (d : Input) (height : Nat) (root : State) :
    Nat → Row × List SEvent
  | 0 => (leafWord x H d, emit (leafEvent x H d root) 0 (width height 0) [])
  | n+1 =>
      let old := build x H d height root n
      (parentRow x H old.1,
       emit (nodeEvent x H d height n old.1) 0 (width height (n+1)) old.2)

/-- Closed form: all leaves, then each complete parent level in increasing order. -/
def closed (x : Public) (H : Hash) (d : Input) (height : Nat) (root : State)
    (n : Nat) : List SEvent :=
  (List.range (width height 0)).map (leafEvent x H d root) ++
    (List.range n).flatMap (fun l =>
      (List.range (width height (l+1))).map
        (nodeEvent x H d height l (foldRow x H d l)))

theorem build_exact (x : Public) (H : Hash) (d : Input) (height : Nat)
    (root : State) (n : Nat) :
    (build x H d height root n).1 = foldRow x H d n ∧
    (build x H d height root n).2 = closed x H d height root n := by
  induction n with
  | zero => simp [build, closed, foldRow, emit_exact, ← List.range_eq_range']
  | succ n ih =>
    simp [build, ih.1, ih.2, foldRow, closed, emit_exact,
      ← List.range_eq_range', List.range_succ, List.flatMap_append, List.append_assoc]

theorem closed_succ (x : Public) (H : Hash) (d : Input) (height : Nat)
    (root : State) (n : Nat) :
    closed x H d height root (n+1) = closed x H d height root n ++
      (List.range (width height (n+1))).map
        (nodeEvent x H d height n (foldRow x H d n)) := by
  simp [closed,List.range_succ,List.flatMap_append,List.append_assoc]

theorem closed_length (x : Public) (H : Hash) (d : Input) (height : Nat)
    (root : State) (n : Nat) :
    (closed x H d height root n).length = offset height (n+1) := by
  induction n with
  | zero => simp [closed,offset]
  | succ n ih =>
    rw [closed_succ,List.length_append,List.length_map,List.length_range,ih]
    rfl

/-- The fixed real domain has 2^18 leaves. Height remains symbolic in lemmas
    so no reduction of the large concrete tree is needed. -/
def run (x : Public) (H : Hash) (d : Input) (height : Nat := 18) : SRun :=
  let receiptRoot := foldRow x H d height 0
  let built := build x H d height receiptRoot height
  let root := built.1 0
  let start := H (frameAddress x (.start root))
  ⟨[], built.2 ++ [.treeBuilt (id d) .C1 height (offset height height) root,
    .ordinary (.query (.start root) start false true (root,[]))], none⟩

theorem events_exact (x : Public) (H : Hash) (d : Input) (height : Nat) :
    (run x H d height).events =
      closed x H d height (foldRow x H d height 0) height ++
      [.treeBuilt (id d) .C1 height (offset height height) (foldRow x H d height 0),
       .ordinary (.query (.start (foldRow x H d height 0))
         (H (frameAddress x (.start (foldRow x H d height 0))))
         false true (foldRow x H d height 0,[]))] := by
  simp only [run, (build_exact x H d height (foldRow x H d height 0) height).1,
    (build_exact x H d height (foldRow x H d height 0) height).2]

/-- Membership observer anticipated by builtRoots: no free root parameter. -/
def builtRoots (es : List SEvent) : List State := es.filterMap fun e =>
  match e with | .treeBuilt _ _ _ _ r => some r | _ => none

theorem root_is_fold (x : Public) (H : Hash) (d : Input) (height : Nat) :
    foldRow x H d height 0 ∈ builtRoots (run x H d height).events := by
  rw [events_exact]
  simp [builtRoots, List.filterMap_append]

/-- At positive height the folded root is also the answer of the top buildNode,
    whose operands are exactly the previous folded level's two children. -/
theorem root_node_member (x : Public) (H : Hash) (d : Input) (h : Nat) :
    nodeEvent x H d (h+1) h (foldRow x H d h) 0 ∈ (run x H d (h+1)).events := by
  rw [events_exact]
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨h, List.mem_range.mpr (Nat.lt_succ_self h), ?_⟩
  apply List.mem_map.mpr
  exact ⟨0, by simp [width], rfl⟩

/-- A direct link to the event's answer field, not equality of two root names. -/
theorem root_node_answer (x : Public) (H : Hash) (d : Input) (h : Nat) :
    ∃ le re l r p c o,
      SEvent.buildNode (id d) .C1 h 0 le re l r (foldRow x H d (h+1) 0) p c o
        ∈ (run x H d (h+1)).events := by
  exact ⟨_,_,_,_,_,_,_,root_node_member x H d h⟩

/-- The completion marker's rootEvent is the top buildNode's actual position. -/
theorem root_event_at (x : Public) (H : Hash) (d : Input) (h : Nat) :
    (run x H d (h+1)).events[offset (h+1) (h+1)]? =
      some (nodeEvent x H d (h+1) h (foldRow x H d h) 0) := by
  rw [events_exact,closed_succ]
  have one : width (h+1) (h+1) = 1 := by simp [width]
  rw [one]
  rw [← closed_length x H d (h+1) (foldRow x H d (h+1) 0) h]
  simp [List.append_assoc]

/-- Each fixed-domain leaf occurs with its hash answer and instance position. -/
theorem leaf_member (x : Public) (H : Hash) (d : Input) (height i : Nat)
    (inside : i < width height 0) :
    leafEvent x H d (foldRow x H d height 0) i ∈ (run x H d height).events := by
  rw [events_exact]
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr inside, rfl⟩

/-- A real leaf occurrence has a receipt at an actual structured-event index.
    The origin classification retains reuse; no freshness hypothesis is added. -/
theorem leaf_receipt (x : Public) (H : Hash) (d : Input) (height i : Nat)
    (inside : i < width height 0) :
    ∃ r : Receipt, r.leaf = leaf x H d (foldRow x H d height 0) i ∧
      r.at [.call (run x H d height)] := by
  obtain ⟨es,fs,he⟩ := List.mem_iff_append.mp (leaf_member x H d height i inside)
  refine ⟨⟨0,es.length,.C1,leaf x H d (foldRow x H d height 0) i⟩,rfl,?_⟩
  exact ⟨[],[],run x H d height,es,fs,leafWord x H d i,false,false,
    (foldRow x H d height 0,[]),rfl,rfl,he,rfl⟩

theorem leaf_origin_cases (x : Public) (H : Hash) (d : Input) (height i : Nat)
    (inside : i < width height 0) :
    ∃ r : Receipt, r.leaf = leaf x H d (foldRow x H d height 0) i ∧
      ∃ found, report (runPrefix x [.call (run x H d height)]) r.leaf.address = some found ∧
        (Owned r.owner found ∨ Reuse r.owner found ∨ Outside found) ∧
        ¬ (Owned r.owner found ∧ Reuse r.owner found) ∧
        ¬ (Owned r.owner found ∧ Outside found) ∧
        ¬ (Reuse r.owner found ∧ Outside found) := by
  obtain ⟨r,hr,hat⟩ := leaf_receipt x H d height i inside
  exact ⟨r,hr,receipt_classification x _ r hat⟩

/-- Every parent occurrence has a source-syntax node receipt. -/
theorem node_receipt (x : Public) (H : Hash) (d : Input) (height l i : Nat)
    (levelInside : l < height) (inside : i < width height (l+1)) :
    ∃ r : NodeReceipt, r.instanceId = id d ∧ r.tree = .C1 ∧ r.level = l ∧
      r.index = i ∧ r.at [.call (run x H d height)] := by
  have mem : nodeEvent x H d height l (foldRow x H d l) i ∈
      (run x H d height).events := by
    rw [events_exact]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨l,List.mem_range.mpr levelInside,
      List.mem_map.mpr ⟨i,List.mem_range.mpr inside,rfl⟩⟩
  obtain ⟨es,fs,he⟩ := List.mem_iff_append.mp mem
  refine ⟨⟨0,es.length,id d,.C1,l,i,foldRow x H d l (2*i),foldRow x H d l (2*i+1)⟩,
    rfl,rfl,rfl,rfl,?_⟩
  exact ⟨[],[],run x H d height,es,fs,_,_,_,false,false,_,rfl,rfl,he,rfl⟩

theorem node_origin_cases (x : Public) (H : Hash) (d : Input) (height l i : Nat)
    (levelInside : l < height) (inside : i < width height (l+1)) :
    ∃ r : NodeReceipt, r.instanceId = id d ∧ r.tree = .C1 ∧ r.level = l ∧ r.index = i ∧
      ∃ found, report (runPrefix x [.call (run x H d height)]) (r.address x) = some found ∧
        (Owned r.owner found ∨ Reuse r.owner found ∨ Outside found) ∧
        ¬ (Owned r.owner found ∧ Reuse r.owner found) ∧
        ¬ (Owned r.owner found ∧ Outside found) ∧
        ¬ (Reuse r.owner found ∧ Outside found) := by
  obtain ⟨r,hid,ht,hl,hi,hat⟩ := node_receipt x H d height l i levelInside inside
  exact ⟨r,hid,ht,hl,hi,node_receipt_classification x _ r hat⟩

/-- All erased read operands carry the answer of the same arbitrary function.
    This includes duplicate queries; no injectivity or freshness premise. -/
def HashSound (x : Public) (H : Hash) (e : SEvent) : Prop :=
  ∀ av ∈ e.erase.flatMap (eventReads x), av.2 = H av.1

theorem leaf_sound (x : Public) (H : Hash) (d : Input) (root : State) (i : Nat) :
    HashSound x H (leafEvent x H d root i) := by
  simp [HashSound,leafEvent,leaf,SEvent.erase,eventReads,leafWord]

theorem node_sound (x : Public) (H : Hash) (d : Input) (height l i : Nat) (row : Row) :
    HashSound x H (nodeEvent x H d height l row i) := by
  simp [HashSound,nodeEvent,SEvent.erase,eventReads,parentRow]

theorem reads_hash (x : Public) (H : Hash) (d : Input) (height : Nat) :
    ∀ e ∈ (run x H d height).events, HashSound x H e := by
  rw [events_exact]
  simp only [closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false]
  intro e mem
  rcases mem with (⟨i,_,rfl⟩ | ⟨l,_,i,_,rfl⟩) | (rfl | rfl)
  · exact leaf_sound x H d _ i
  · exact node_sound x H d height l i _
  · simp [HashSound,SEvent.erase]
  · simp [HashSound,SEvent.erase,eventReads]

/-- Alignment holds for the concrete prefix, including arbitrary collisions. -/
theorem aligned (x : Public) (H : Hash) (d : Input) (height : Nat) :
    Aligned (runPrefix x [.call (run x H d height)]) := prefix_aligned _ _

/-- Every actually present address has its first chronological origin. -/
theorem present_origin (x : Public) (H : Hash) (d : Input) (height : Nat) (a : Bytes)
    (present : (runPrefix x [.call (run x H d height)]).history.table a ≠ none) :
    ∃ r, FirstAt (runPrefix x [.call (run x H d height)]).ledger a r ∧
      origins (runPrefix x [.call (run x H d height)]) a = some r.origin :=
  table_origin_first _ _ _ present

/-- The actual first read need not be owned by a later leaf/node occurrence.
    Reuse is possible even for the honest program: duplicate inputs are allowed. -/
theorem duplicate_reuses (x : Public) (H : Hash) (d : Input) (root : State)
    (same : (leaf x H d root 0).address = (leaf x H d root 1).address) :
    first (callLedger x 0 0
      [leafEvent x H d root 0, leafEvent x H d root 1])
        (leaf x H d root 1).address =
      some ⟨(leaf x H d root 0).address, leafWord x H d 0,
        .owned 0 0 ⟨id d,.C1,0⟩⟩ := by
  rw [← same]
  simp [callLedger, eventLedger, leafEvent, SEvent.erase, eventReads,
    leaf, Leaf.address, frameAddress, first, eventOrigin]

#print axioms emit_exact
#print axioms build_exact
#print axioms closed_succ
#print axioms closed_length
#print axioms root_event_at
#print axioms events_exact
#print axioms root_is_fold
#print axioms root_node_member
#print axioms root_node_answer
#print axioms leaf_member
#print axioms leaf_receipt
#print axioms leaf_origin_cases
#print axioms node_receipt
#print axioms node_origin_cases
#print axioms leaf_sound
#print axioms node_sound
#print axioms reads_hash
#print axioms aligned
#print axioms present_origin
#print axioms duplicate_reuses
end PVSim.PModel
end
