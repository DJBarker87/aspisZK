import AspisRR48HistoricalBoundary

/-! Honest structured-stream obligations. These predicates do not restrict the
adversary and are not Rust conformance. Internal queries remain ordinary;
no event type or observer is replaced here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round49
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- Includes cache hits: the answer is the word actually received at this event,
not an unchecked fallback operand. A predicate on the private SRun at its call boundary. -/
def WellFormedCommit (x : Public) (h : History) (r : SRun) : Prop :=
  ∀ before after t l v p c o,
    r.events = before ++ .commit t l v p c o :: after →
    l.label = (((before.flatMap SEvent.erase).foldl (PVSim.Round23.step x)
      ⟨h.table,[],[],[],false⟩).table l.address).getD v

/-- DATA only: a perfect binary tree with recorded internal answers. -/
inductive Build : Nat → Type where
  | leaf (l : Leaf) : Build 0
  | node {n : Nat} (left right : Build n) (answer : State) : Build (n+1)

def Build.root : {n : Nat} → Build n → State
  | _, .leaf l => l.label
  | _, .node _ _ answer => answer

def Build.leaves : {n : Nat} → Build n → List Leaf
  | _, .leaf l => [l]
  | _, .node a b _ => a.leaves ++ b.leaves

def Saved (r : SRun) (t : Tree) (l : Leaf) : Prop :=
  ∃ v p c o, .commit t l v p c o ∈ r.events

def sharedLog (x : Public) (h : History) (r : SRun) : List (Bytes × State) :=
  h.log ++ (execute x h r.erase).log

/-- A leaf at its exact index in this instance; every internal equation has a
node query in THIS run and its received equation in the shared replay log.
The two children recursively account for all siblings on every leaf path. -/
def Build.valid (x : Public) (h : History) (r : SRun) (t : Tree)
    (id : CommitmentId) (root : State) : {n : Nat} → Nat → Build n → Prop
  | _, pos, .leaf l =>
      l.instanceId = id ∧ l.root = root ∧ l.position = pos ∧ Saved r t l ∧
      (l.address,l.label) ∈ sharedLog x h r
  | n+1, pos, .node a b answer =>
      (∃ p c o, .ordinary (.query (.node a.root b.root) answer p c o) ∈ r.events) ∧
      (AspisRR.Fixed.nodeAddress a.root b.root,answer) ∈ sharedLog x h r ∧
      a.valid x h r t id root pos ∧ b.valid x h r t id root (pos + 2^n)

/-- Every saved root is the fold of a complete, indexed instance tree. Coverage
is bidirectional, so unrelated leaves cannot be silently omitted. Depth is
existential here; attachment to the pinned profile's dimensions remains open. -/
def WellFormedTree (x : Public) (h : History) (r : SRun) : Prop :=
  ∀ t l, Saved r t l → ∃ (n : Nat) (b : Build n),
    b.root = l.root ∧ b.valid x h r t l.instanceId l.root 0 ∧
    ∀ q, (Saved r t q ∧ q.instanceId = l.instanceId) ↔ q ∈ b.leaves

/-- Fixed source obligation on precisely the code parameter used by the game.
There is no quantifier over arbitrary adversarial structured runs. The history
is completed before code executes, as in the existing Fixed provider premises. -/
def HonestCodeWellFormed {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    let r := (eval (complete h.table H) (code seed x h)).2.privateRun
    WellFormedCommit x h r ∧ WellFormedTree x h r

/-- Positive singleton, with an actual save; depth zero is intentional and is
not asserted to have the pinned production profile's dimensions. -/
def single (t : Tree) (l : Leaf) (v : State) : SRun :=
  ⟨[],[.commit t l v false false (v,[])],none⟩

theorem single_saved (t u : Tree) (l q : Leaf) (v : State) :
    Saved (single t l v) u q ↔ u = t ∧ q = l := by
  simp [Saved,single]

theorem commit_violator (x : Public) (t : Tree) (l : Leaf) (v : State)
    (different : l.label ≠ v) :
    ¬ WellFormedCommit x Provenance.empty.history (single t l v) := by
  intro good
  exact different (good [] [] t l v false false (v,[]) rfl)

theorem commit_satisfier (x : Public) (t : Tree) (l : Leaf) :
    WellFormedCommit x Provenance.empty.history (single t l l.label) := by
  intro before after u q v p c o eq
  cases before with
  | nil =>
    have e := (List.cons.inj eq).1
    cases e
    rfl
  | cons e es =>
    have len := congrArg List.length eq
    simp [single] at len

/-- A singleton with a different saved root cannot manufacture missing node queries. -/
theorem tree_violator (x : Public) (h : History) (t : Tree) (l : Leaf) (v : State)
    (different : l.label ≠ l.root) : ¬ WellFormedTree x h (single t l v) := by
  intro good
  obtain ⟨n,b,root,valid,_⟩ := good t l ((single_saved t t l l v).mpr ⟨rfl,rfl⟩)
  cases b with
  | leaf q =>
    have saved := valid.2.2.2.1
    have same := ((single_saved t t l q v).mp saved).2
    subst q
    exact different root
  | node a b answer =>
    obtain ⟨p,c,o,member⟩ := valid.1
    simp [single] at member

theorem tree_satisfier (x : Public) (t : Tree) (l : Leaf)
    (root : l.label = l.root) (pos : l.position = 0) :
    WellFormedTree x Provenance.empty.history (single t l l.label) := by
  intro u q saved
  obtain ⟨eu,eq⟩ := (single_saved t u l q l.label).mp saved
  subst u
  subst q
  refine ⟨0,.leaf l,root,?_,?_⟩
  · refine ⟨rfl,rfl,pos,(single_saved t t l l l.label).mpr ⟨rfl,rfl⟩,?_⟩
    simp [sharedLog,single,execute,SRun.erase,SEvent.erase,PVSim.Round23.step,
      eventReads,readOne,Provenance.empty,frameAddress,Leaf.address]
  · intro q
    simp only [single_saved,Build.leaves,List.mem_singleton, true_and]
    constructor
    · exact And.left
    · intro eq
      subst q
      exact ⟨rfl,rfl⟩

/-- Empty honest code remains a useful satisfier on ALL histories, including
ones whose table already contains arbitrary words. -/
def emptyCode : Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .done (Round47.replay x h ⟨[],[],none⟩)

theorem honest_satisfier : HonestCodeWellFormed emptyCode := by
  intro seed x h H
  constructor
  · intro before after t l v p c o eq
    have len := congrArg List.length eq
    simp [emptyCode,eval,Round47.replay] at len
  · intro t l saved
    simp [emptyCode,eval,Round47.replay,Saved] at saved

def badCode (t : Tree) (l : Leaf) (v : State) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .done (Round47.replay x h (single t l v))

theorem honest_violator (x : Public) (t : Tree) (l : Leaf) (v : State)
    (different : l.label ≠ v) : ¬ HonestCodeWellFormed (badCode t l v) := by
  intro good
  exact commit_violator x t l v different
    (good () x Provenance.empty.history (fun _ => v)).1

/-- A well-formed run may have a received node word with no saved tree at all.
This is a coverage diagnostic, not an accepted-forgery counterexample. -/
def nodeOnly (a b v : State) : SRun :=
  ⟨[],[.ordinary (.query (.node a b) v false false (v,[]))],none⟩

theorem node_only_wellformed (x : Public) (h : History) (a b v : State) :
    WellFormedCommit x h (nodeOnly a b v) ∧
    WellFormedTree x h (nodeOnly a b v) ∧
    (∀ t l, ¬ Saved (nodeOnly a b v) t l) := by
  have absent : ∀ t l, ¬ Saved (nodeOnly a b v) t l := by
    intro t l
    simp [Saved,nodeOnly]
  refine ⟨?_,?_,absent⟩
  · intro before after t l w p c o eq
    have mem : SEvent.commit t l w p c o ∈ (nodeOnly a b v).events := by
      rw [eq]
      simp
    simp [nodeOnly] at mem
  · intro t l saved
    exact False.elim (absent t l saved)

theorem node_only_received (x : Public) (a b v : State) :
    (Round47.drawn x Provenance.empty.history
      (Round47.replay x Provenance.empty.history (nodeOnly a b v))).roots = [v] := by
  simp [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
    PVSim.Round23.drawn,drawData,receivedRoots,nodeOnly,SRun.erase,SEvent.erase,
    Provenance.empty]

#print axioms single_saved
#print axioms commit_violator
#print axioms commit_satisfier
#print axioms tree_violator
#print axioms tree_satisfier
#print axioms honest_satisfier
#print axioms honest_violator
#print axioms node_only_wellformed
#print axioms node_only_received
set_option pp.fullNames true
#check @WellFormedCommit
#check @WellFormedTree
#check @HonestCodeWellFormed
#check @single_saved
#check @commit_violator
#check @commit_satisfier
#check @tree_violator
#check @tree_satisfier
#check @honest_satisfier
#check @honest_violator
#check @node_only_wellformed
#check @node_only_received
end AspisRR.Round49
end
