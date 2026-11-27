import BridgeRoots

set_option autoImplicit false
noncomputable section
namespace PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude
open AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem commit_label (x : Public) (H : Hash) (d : PModel.Input) (height : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (mem : .commit t l v p c o ∈ (PModel.run x H d height).events) : l.label = H l.address := by
  rw [PModel.events_exact] at mem
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (⟨i,_,eq⟩ | ⟨lev,_,i,_,eq⟩) | (eq | eq)
  · simp only [PModel.leafEvent,SEvent.commit.injEq] at eq
    have leq : PModel.leaf x H d (PModel.foldRow x H d height 0) i = l := eq.2.1
    rw [← leq]
    simp [PModel.leaf,PModel.leafWord,Leaf.address,frameAddress]
  · simp [PModel.nodeEvent] at eq
  · simp at eq
  · simp at eq

theorem wellformed_commit (x : Public) (h : History) (H : Hash) (d : PModel.Input) (height : Nat) :
    AspisRR.Round49.WellFormedCommit x h (PModel.run x (complete h.table H) d height) := by
  intro before after t l v p c o split
  let K := complete h.table H
  have mem : .commit t l v p c o ∈ (PModel.run x K d height).events := by
    rw [split]
    simp
  have label := commit_label x K d height t l v p c o mem
  have answer : v = K l.address := by
    have sound := PModel.reads_hash x K d height (.commit t l v p c o) mem
    exact sound (l.address,v) (by simp [SEvent.erase,eventReads,frameAddress,Leaf.address])
  have same := received_sound x h H (PModel.run x K d height)
    (PModel.reads_hash x K d height) before.length l.address
  have take : ((PModel.run x K d height).events.take before.length) = before := by
    rw [split]
    simp
  unfold receivedAt at same
  change v = complete h.table H l.address at answer
  rw [take,← answer] at same
  exact label.trans (answer.symm.trans same.symm)

/-- A data tree, computed from the same fold; no validity proposition is stored. -/
def tree (x : Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (n : Nat) → Nat → TreeBuild n
  | 0,i => .leaf i (PModel.leaf x H d (PModel.foldRow x H d height 0) i)
  | n+1,i => .node (PModel.offset height (n+1)+i)
      (tree x H d height n (2*i)) (tree x H d height n (2*i+1))
      (PModel.foldRow x H d (n+1) i)

theorem tree_root (x : Public) (H : Hash) (d : PModel.Input) (height n i : Nat) :
    (tree x H d height n i).root = PModel.foldRow x H d n i := by
  cases n <;> simp [tree,TreeBuild.root,PModel.leaf,PModel.foldRow]

theorem tree_event (x : Public) (H : Hash) (d : PModel.Input) (height n i : Nat) :
    (tree x H d height n i).event = PModel.offset height n + i := by
  cases n <;> simp [tree,TreeBuild.event,PModel.offset]

theorem width_split (height n : Nat) (inside : n < height) :
    PModel.width height n = 2 * PModel.width height (n+1) := by
  unfold PModel.width
  have eq : height-n = (height-(n+1))+1 := by omega
  rw [eq,Nat.pow_succ]
  omega

theorem closed_extend (x : Public) (H : Hash) (d : PModel.Input) (height : Nat)
    (root : State) (n k : Nat) :
    ∃ tail, PModel.closed x H d height root (n+k) = PModel.closed x H d height root n ++ tail := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨tail,eq⟩ := ih
    rw [show n+(k+1) = (n+k)+1 by omega,PModel.closed_succ,eq]
    exact ⟨_,List.append_assoc _ _ _⟩

theorem leaf_at (x : Public) (H : Hash) (d : PModel.Input) (height i : Nat)
    (inside : i < PModel.width height 0) :
    (PModel.run x H d height).eventAt i =
      some (PModel.leafEvent x H d (PModel.foldRow x H d height 0) i) := by
  unfold SRun.eventAt
  rw [PModel.events_exact]
  simp [PModel.closed,List.getElem?_append,inside]

theorem node_at (x : Public) (H : Hash) (d : PModel.Input) (height n i : Nat)
    (level : n < height) (inside : i < PModel.width height (n+1)) :
    (PModel.run x H d height).eventAt (PModel.offset height (n+1)+i) =
      some (PModel.nodeEvent x H d height n (PModel.foldRow x H d n) i) := by
  obtain ⟨tail,eq⟩ := closed_extend x H d height (PModel.foldRow x H d height 0)
    (n+1) (height-(n+1))
  rw [show n+1+(height-(n+1)) = height by omega] at eq
  unfold SRun.eventAt
  rw [PModel.events_exact,eq,PModel.closed_succ]
  have len := PModel.closed_length x H d height (PModel.foldRow x H d height 0) n
  have small : PModel.offset height (n+1)+i <
      (PModel.closed x H d height (PModel.foldRow x H d height 0) n ++
        (List.range (PModel.width height (n+1))).map
          (PModel.nodeEvent x H d height n (PModel.foldRow x H d n))).length := by
    simp only [List.length_append,List.length_map,List.length_range,len]
    omega
  rw [List.append_assoc,List.getElem?_append_left small]
  rw [List.getElem?_append_right (by omega),len]
  simp [inside]

theorem tree_valid (x : Public) (h : History) (H : Hash) (d : PModel.Input) (height n i : Nat)
    (level : n ≤ height) (inside : i < PModel.width height n) :
    (tree x (complete h.table H) d height n i).valid x h
      (PModel.run x (complete h.table H) d height) (PModel.id d) .C1
      (PModel.foldRow x (complete h.table H) d height 0) i := by
  let K := complete h.table H
  induction n generalizing i with
  | zero =>
    refine ⟨?_,?_,?_,PModel.leafWord x K d i,false,false,_,leaf_at x K d height i inside,?_⟩
    · simp [PModel.leaf]
    · simp [PModel.leaf]
    · simp [PModel.leaf]
    · exact received_sound x h H _ (PModel.reads_hash x K d height) _ _
  | succ n ih =>
    have lower : n < height := by omega
    have widths := width_split height n lower
    have left : 2*i < PModel.width height n := by omega
    have right : 2*i+1 < PModel.width height n := by omega
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [tree_event,tree_root]
    refine ⟨?_,?_,?_,ih (2*i) (by omega) left,ih (2*i+1) (by omega) right⟩
    · simp only [PModel.offset]; omega
    · simp only [PModel.offset]; omega
    · refine ⟨PModel.foldRow x K d (n+1) i,false,false,_,node_at x K d height n i lower inside,?_⟩
      exact received_sound x h H _ (PModel.reads_hash x K d height) _ _

/-- Exact leaf inventory of a computed subtree, including event positions. -/
theorem tree_leaves (x : Public) (H : Hash) (d : PModel.Input) (height n i : Nat) :
    (tree x H d height n i).leaves =
      (List.range' (i*2^n) (2^n)).map
        (fun j => (j,PModel.leaf x H d (PModel.foldRow x H d height 0) j)) := by
  induction n generalizing i with
  | zero => simp [tree,TreeBuild.leaves]
  | succ n ih =>
    simp only [tree,TreeBuild.leaves,ih,← List.map_append]
    congr 1
    rw [Nat.pow_succ]
    have left : 2*i*2^n = i*(2^n*2) := by ring
    have right : (2*i+1)*2^n = i*(2^n*2)+2^n := by ring
    rw [left,right,List.range'_append_1]
    congr 1 <;> omega

theorem leaf_in_tree (x : Public) (H : Hash) (d : PModel.Input) (height j : Nat) (l : Leaf) :
    (j,l) ∈ (tree x H d height height 0).leaves ↔
      j < PModel.width height 0 ∧ l = PModel.leaf x H d (PModel.foldRow x H d height 0) j := by
  rw [tree_leaves]
  simp [PModel.width,List.mem_map,List.mem_range',eq_comm]

/-- Every indexed internal reader belongs to the full C1 tree. The interval
is a symbolic subtree boundary, never an enumerated height-18 computation. -/
theorem node_in_subtree (x : Public) (H : Hash) (d : PModel.Input)
    (height n pos lev idx : Nat) (level : lev < n)
    (lo : pos*2^(n-(lev+1)) ≤ idx) (hi : idx < (pos+1)*2^(n-(lev+1))) :
    NodeReceipt.mk 0 (PModel.offset height (lev+1)+idx) (PModel.id d) .C1 lev idx
      (PModel.foldRow x H d lev (2*idx)) (PModel.foldRow x H d lev (2*idx+1)) ∈
      (tree x H d height n pos).nodes 0 (PModel.id d) .C1 pos := by
  induction n generalizing pos with
  | zero => omega
  | succ n ih =>
    simp only [tree,TreeBuild.nodes,tree_root,List.mem_cons,List.mem_append]
    by_cases top : lev = n
    · subst lev
      simp only [Nat.add_sub_cancel_left,Nat.sub_self,pow_zero,Nat.mul_one] at lo hi
      have eq : idx = pos := by omega
      subst idx
      exact Or.inl (by simp)
    · have lower : lev < n := by omega
      have sub : n+1-(lev+1) = (n-(lev+1))+1 := by omega
      rw [sub,Nat.pow_succ] at lo hi
      by_cases half : idx < (2*pos+1)*2^(n-(lev+1))
      · exact Or.inr (Or.inl (ih (2*pos) lower (by nlinarith) half))
      · exact Or.inr (Or.inr (ih (2*pos+1) lower (by omega) (by nlinarith)))

theorem node_in_tree (x : Public) (H : Hash) (d : PModel.Input) (height lev idx : Nat)
    (level : lev < height) (inside : idx < PModel.width height (lev+1)) :
    NodeReceipt.mk 0 (PModel.offset height (lev+1)+idx) (PModel.id d) .C1 lev idx
      (PModel.foldRow x H d lev (2*idx)) (PModel.foldRow x H d lev (2*idx+1)) ∈
      (tree x H d height height 0).nodes 0 (PModel.id d) .C1 0 := by
  exact node_in_subtree x H d height height 0 lev idx level (by simp) (by simpa [PModel.width] using inside)

theorem closed_nodup (x : Public) (H : Hash) (d : PModel.Input) (height : Nat)
    (root : State) (n : Nat) : (PModel.closed x H d height root n).Nodup := by
  induction n with
  | zero =>
    simp only [PModel.closed,List.range_zero,List.flatMap_nil,List.append_nil]
    apply List.Nodup.map
    · intro i j eq
      have h := congrArg (fun e => match e with | .commit _ l _ _ _ _ => l.position | _ => 0) eq
      simpa [PModel.leafEvent,PModel.leaf] using h
    · exact List.nodup_range
  | succ n ih =>
    rw [PModel.closed_succ,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · apply List.Nodup.map
      · intro i j eq
        have h := congrArg (fun e => match e with | .buildNode _ _ _ idx _ _ _ _ _ _ _ _ => idx | _ => 0) eq
        simpa [PModel.nodeEvent] using h
      · exact List.nodup_range
    · intro e he f hf eq
      simp only [List.mem_map] at hf
      obtain ⟨i,_,rfl⟩ := hf
      simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap] at he
      rcases he with ⟨j,_,rfl⟩ | ⟨lev,hl,j,_,rfl⟩
      · simp [PModel.leafEvent,PModel.nodeEvent] at eq
      · have levels := congrArg (fun e => match e with | .buildNode _ _ l _ _ _ _ _ _ _ _ _ => l | _ => 0) eq
        simp only [PModel.nodeEvent] at levels
        have inside := List.mem_range.mp hl
        omega

theorem run_nodup (x : Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    (PModel.run x H d height).events.Nodup := by
  rw [PModel.events_exact,List.nodup_append]
  refine ⟨closed_nodup x H d height _ height,by simp,?_⟩
  intro e he f hf eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  all_goals
    simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap] at he
    rcases he with ⟨j,_,rfl⟩ | ⟨lev,_,j,_,rfl⟩
    · simp [PModel.leafEvent] at eq
    · simp [PModel.nodeEvent] at eq

theorem event_index_unique (x : Public) (H : Hash) (d : PModel.Input) (height i j : Nat)
    (e : SEvent) (a : (PModel.run x H d height).eventAt i = some e)
    (b : (PModel.run x H d height).eventAt j = some e) : i = j := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp a
  exact (List.Nodup.getElem?_inj bound (run_nodup x H d height)).mp (a.trans b.symm)

theorem commit_location (x : Public) (H : Hash) (d : PModel.Input) (height j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : (PModel.run x H d height).eventAt j = some (.commit t l v p c o)) :
    j < PModel.width height 0 ∧ t = .C1 ∧
      l = PModel.leaf x H d (PModel.foldRow x H d height 0) j := by
  have mem := List.mem_of_getElem? hit
  rw [PModel.events_exact] at mem
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (⟨i,hi,eq⟩ | ⟨lev,_,i,_,eq⟩) | (eq | eq)
  · have there := leaf_at x H d height i (List.mem_range.mp hi)
    rw [eq] at there
    have ji := event_index_unique x H d height j i _ hit there
    subst j
    simp only [PModel.leafEvent,SEvent.commit.injEq] at eq
    exact ⟨List.mem_range.mp hi,eq.1.symm,eq.2.1.symm⟩
  · simp [PModel.nodeEvent] at eq
  · simp at eq
  · simp at eq

/-- All three consumer tree clauses, with complete leaf/node inventories and
cache-aware validity, concern the current C1 prefix already. -/
theorem wellformed_tree (x : Public) (h : History) (H : Hash) (d : PModel.Input) (height : Nat) :
    AspisRR.Round50.WellFormedTree x h (PModel.run x (complete h.table H) d height) := by
  let K := complete h.table H
  let b := tree x K d height height 0
  let done := (PModel.closed x K d height (PModel.foldRow x K d height 0) height).length
  have valid := tree_valid x h H d height height 0 (by omega) (by simp [PModel.width])
  have prior : b.event < done := by
    simp only [b,tree_event,Nat.add_zero,done,PModel.closed_length,PModel.offset]
    have one : PModel.width height height = 1 := by simp [PModel.width]
    omega
  have marker : (PModel.run x K d height).eventAt done =
      some (.treeBuilt (PModel.id d) .C1 height b.event (PModel.foldRow x K d height 0)) := by
    simpa only [b,tree_event,Nat.add_zero] using model_marker x K d height
  refine ⟨?_,?_,?_⟩
  · intro t l saved
    obtain ⟨v,p,c,o,mem⟩ := saved
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨inside,rfl,rfl⟩ := commit_location x K d height j t l v p c o hit
    refine ⟨height,b,done,tree_root x K d height height 0,valid,prior,marker,?_⟩
    intro i q
    constructor
    · rintro ⟨v,p,c,o,hit,_⟩
      obtain ⟨inside,_,eq⟩ := commit_location x K d height i .C1 q v p c o hit
      exact (leaf_in_tree x K d height i q).mpr ⟨inside,eq⟩
    · intro mem
      obtain ⟨inside,rfl⟩ := (leaf_in_tree x K d height i q).mp mem
      exact ⟨_,false,false,_,leaf_at x K d height i inside,by simp [PModel.leaf]⟩
  · intro j id t lev idx le re left right answer pole commit origin hit
    have mem := List.mem_of_getElem? hit
    rw [PModel.events_exact] at mem
    simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (⟨i,_,eq⟩ | ⟨l,hl,i,hi,eq⟩) | (eq | eq)
    · simp [PModel.leafEvent] at eq
    · have there := node_at x K d height l i (List.mem_range.mp hl) (List.mem_range.mp hi)
      rw [eq] at there
      have ji := event_index_unique x K d height j (PModel.offset height (l+1)+i) _ hit there
      subst j
      simp only [PModel.nodeEvent,SEvent.buildNode.injEq] at eq
      rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨height,b,done,_,tree_root x K d height height 0,valid,prior,marker,
        node_in_tree x K d height l i (List.mem_range.mp hl) (List.mem_range.mp hi)⟩
    · simp at eq
    · simp at eq
  · intro j id t n event root hit
    obtain ⟨hid,ht,hn,he,hr⟩ := completion_fields x K d height j id t n event root hit
    subst id; subst t; subst n; subst event; subst root
    have jd := event_index_unique x K d height j done _ hit (model_marker x K d height)
    subst j
    exact ⟨b,by simp [b,tree_event],tree_root x K d height height 0,valid,by simpa [b,tree_event] using prior⟩

#print axioms event_index_unique
#print axioms commit_location
#print axioms wellformed_tree

#print axioms tree_leaves
#print axioms leaf_in_tree
#print axioms node_in_subtree
#print axioms node_in_tree
#print axioms closed_nodup
#print axioms run_nodup

#print axioms commit_label
#print axioms wellformed_commit
#print axioms tree_root
#print axioms tree_event
#print axioms width_split
#print axioms closed_extend
#print axioms leaf_at
#print axioms node_at
#print axioms tree_valid
end PVSim.ConsumerBridge
end
