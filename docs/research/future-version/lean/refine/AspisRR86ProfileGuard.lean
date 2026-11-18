import AspisRR86CompletedRoots

/-! Symbolic completed-root guard with a complete binary source-width C1
build of height 18. This is NOT a joint honest-code-conjunction satisfier. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round86
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85
attribute [local instance] Classical.propDecidable

def uniformTable (root : State) (tab : Bytes → Option State) : Prop :=
  ∀ a, tab a = none ∨ tab a = some root

theorem uniform_answer (root : State) (tab : Bytes → Option State)
    (good : uniformTable root tab) (a : Bytes) : (tab a).getD root = root := by
  rcases good a with eq | eq <;> simp only [eq,Option.getD_none,Option.getD_some]

theorem uniform_install (root : State) (tab : Bytes → Option State)
    (good : uniformTable root tab) (a : Bytes) :
    uniformTable root (Repaired.completeEntry tab a root) := by
  intro b
  by_cases same : b = a
  · subst b
    right
    rcases good a with eq | eq <;> simp [Repaired.completeEntry,eq]
  · simpa only [Repaired.completeEntry,if_neg same] using good b

def uniformEvent (root : State) : SEvent → Prop
  | .ordinary _ => False
  | .commit _ _ answer _ _ _ => answer = root
  | .buildNode _ _ _ _ _ _ _ _ answer _ _ _ => answer = root
  | .treeBuilt _ _ _ _ answer => answer = root

theorem uniform_step (x : Public) (root : State) (s : Acc) (e : SEvent)
    (tab : uniformTable root s.table) (event : uniformEvent root e) :
    uniformTable root (sstep x s e).table := by
  cases e with
  | ordinary e => exact False.elim event
  | commit t l v p c o =>
    change v = root at event
    subst v
    simpa only [sstep,SEvent.erase,List.foldl_cons,List.foldl_nil,PVSim.Round23.step,
      eventReads,readOne,uniform_answer root s.table tab] using
      uniform_install root s.table tab (frameAddress x (.leaf l.tag l.payload l.salt))
  | buildNode id t n i le re a b v p c o =>
    change v = root at event
    subst v
    simpa only [sstep,SEvent.erase,List.foldl_cons,List.foldl_nil,PVSim.Round23.step,
      eventReads,readOne,uniform_answer root s.table tab] using
      uniform_install root s.table tab (frameAddress x (.node a b))
  | treeBuilt id t n e v => exact tab

theorem uniform_fold (x : Public) (root : State) (es : List SEvent) (s : Acc)
    (tab : uniformTable root s.table) (events : ∀ e ∈ es, uniformEvent root e) :
    uniformTable root (es.foldl (sstep x) s).table := by
  induction es generalizing s with
  | nil => exact tab
  | cons e es ih =>
    exact ih (sstep x s e) (uniform_step x root s e tab (events e (by simp)))
      (fun q mem => events q (List.mem_cons_of_mem e mem))

theorem uniform_received (x : Public) (root : State) (r : SRun)
    (events : ∀ e ∈ r.events, uniformEvent root e) (j : Nat) (a : Bytes) :
    receivedAt x Provenance.empty.history r j a root = root := by
  apply uniform_answer root _ _ a
  rw [List.foldl_flatMap]
  exact uniform_fold x root (r.events.take j) _ (fun _ => Or.inl rfl)
    (fun e mem => events e (List.mem_of_mem_take mem))

/-- Symbolic event count: never reduce a height-18 event list. -/
def buildSize : Nat → Nat
  | 0 => 1
  | n+1 => buildSize n + buildSize n + 1

def sourceProfileLeaf (base : Leaf) (root : State) (i : Nat) : Leaf :=
  {base with root := root,position := i,tag := treeTag .C1, payload := List.replicate 480 0,label := root}

theorem profile_leaf_source (base : Leaf) (root : State) (i : Nat) :
    SourceLeaf .C1 (sourceProfileLeaf base root i) :=
  ⟨rfl,by change (List.replicate 480 (0 : Fin 256)).length = 480; exact List.length_replicate⟩

/-- Postorder serialization, exact binary child pointers, source leaf widths.
Only the full build gets a completion marker. -/
def profileEvents (base : Leaf) (root : State) : Nat → Nat → Nat → List SEvent
  | 0, i, _ => [.commit .C1 (sourceProfileLeaf base root i) root false false (root,[])]
  | n+1, i, off =>
      profileEvents base root n (2*i) off ++
      profileEvents base root n (2*i+1) (off+buildSize n) ++
      [.buildNode base.instanceId .C1 n i (off+buildSize n-1)
        (off+buildSize n+buildSize n-1) root root root false false (root,[])]

def profileBuild (base : Leaf) (root : State) : (n : Nat) → Nat → Nat → TreeBuild n
  | 0, i, off => .leaf off (sourceProfileLeaf base root i)
  | n+1, i, off => .node (off+buildSize n+buildSize n)
      (profileBuild base root n (2*i) off)
      (profileBuild base root n (2*i+1) (off+buildSize n)) root

theorem profile_leaf_count (base : Leaf) (root : State) (n i off : Nat) :
    (profileBuild base root n i off).leaves.length = 2^n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [profileBuild,TreeBuild.leaves,List.length_append,ih,pow_succ]
    omega

theorem profile_build_source (base : Leaf) (root : State) (n i off : Nat) :
    ∀ j l, (j,l) ∈ (profileBuild base root n i off).leaves → SourceLeaf .C1 l := by
  induction n generalizing i off with
  | zero =>
    intro j l mem
    have eq : (j,l) = (off,sourceProfileLeaf base root i) := by
      simpa only [profileBuild,TreeBuild.leaves,List.mem_singleton] using mem
    cases eq
    exact profile_leaf_source base root i
  | succ n ih =>
    intro j l mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ih _ _ j l mem
    · exact ih _ _ j l mem

theorem profile_length (base : Leaf) (root : State) (n i off : Nat) :
    (profileEvents base root n i off).length = buildSize n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [profileEvents,List.length_append,List.length_singleton,ih,buildSize]

theorem profile_uniform (base : Leaf) (root : State) (n i off : Nat) :
    ∀ e ∈ profileEvents base root n i off, uniformEvent root e := by
  induction n generalizing i off with
  | zero =>
    intro e mem
    have eq : e = .commit .C1 (sourceProfileLeaf base root i) root false false (root,[]) := by
      simpa only [profileEvents,List.mem_singleton] using mem
    subst e; rfl
  | succ n ih =>
    intro e mem
    simp only [profileEvents,List.mem_append,List.mem_singleton] at mem
    rcases mem with (mem | mem) | eq
    · exact ih _ _ e mem
    · exact ih _ _ e mem
    · subst e; rfl

def profileRun (base : Leaf) (root : State) (n : Nat) : SRun :=
  ⟨[],profileEvents base root n 0 0 ++
    [.treeBuilt base.instanceId .C1 n (buildSize n-1) root],none⟩

theorem profile_marker (base : Leaf) (root : State) (n : Nat) :
    (profileRun base root n).eventAt (buildSize n) =
      some (.treeBuilt base.instanceId .C1 n (buildSize n-1) root) := by
  have hit : (profileEvents base root n 0 0 ++
      [.treeBuilt base.instanceId .C1 n (buildSize n-1) root])[
        (profileEvents base root n 0 0).length]? =
      some (.treeBuilt base.instanceId .C1 n (buildSize n-1) root) := by simp
  simpa only [profileRun,SRun.eventAt,profile_length] using hit

/-- Only marker values need validating; all generated marker operands are
root. Internal and leaf queries remain in the UNCHANGED drawn observer. -/
theorem profile_completed (x : Public) (base : Leaf) (root : State) (n : Nat) :
    CompletedRootsBody x Provenance.empty.history (profileRun base root (n+1)) := by
  have events : ∀ e ∈ (profileRun base root (n+1)).events, uniformEvent root e := by
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact profile_uniform base root (n+1) 0 0 e mem
    · have eq := List.mem_singleton.mp mem
      subst e; rfl
  intro value built
  obtain ⟨done,id,t,height,re,marker⟩ := built
  have mem := List.mem_of_getElem? marker
  have rootEq : value = root := events _ mem
  subst value
  refine ⟨buildSize (n+1),base.instanceId,.C1,n+1,buildSize (n+1)-1,
    profile_marker base root (n+1),Or.inr ?_⟩
  let es := profileEvents base root n 0 0 ++ profileEvents base root n 1 (buildSize n)
  have len : es.length = buildSize n+buildSize n := by
    simp only [es,List.length_append,profile_length]
  have atNode : (profileRun base root (n+1)).eventAt (buildSize (n+1)-1) =
      some (.buildNode base.instanceId .C1 n 0 (buildSize n-1)
        (buildSize n+buildSize n-1) root root root false false (root,[])) := by
    have hit : (es ++ [.buildNode base.instanceId .C1 n 0 (buildSize n-1)
        (buildSize n+buildSize n-1) root root root false false (root,[])] ++
        [.treeBuilt base.instanceId .C1 (n+1) (buildSize (n+1)-1) root])[es.length]? =
      some (.buildNode base.instanceId .C1 n 0 (buildSize n-1)
        (buildSize n+buildSize n-1) root root root false false (root,[])) := by simp
    simpa only [profileRun,SRun.eventAt,profileEvents,es,buildSize,Nat.add_sub_cancel,
      Nat.zero_add,Nat.mul_zero,Nat.zero_add,Nat.add_zero,profile_length,List.length_append] using hit
  exact ⟨n,buildSize n-1,buildSize n+buildSize n-1,root,root,root,false,false,(root,[]),
    rfl,atNode,uniform_received x root _ events _ _⟩

/-- Height 18, C1 width 480+salt32, 2^18 leaves by binary recursion.
No large tree is evaluated and no whole-conjunction claim is made. -/
theorem height18_completed (x : Public) (base : Leaf) (root : State) :
    CompletedRootsBody x Provenance.empty.history (profileRun base root 18) :=
  profile_completed x base root 17

#print axioms uniform_answer
#print axioms uniform_install
#print axioms uniform_step
#print axioms uniform_fold
#print axioms uniform_received
#print axioms profile_leaf_source
#print axioms profile_leaf_count
#print axioms profile_build_source
#print axioms profile_length
#print axioms profile_uniform
#print axioms profile_marker
#print axioms profile_completed
#print axioms height18_completed
end AspisRR.Round86
end
