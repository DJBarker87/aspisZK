import AspisRR49WellFormed

/-! Structured build coverage. This is a model predicate on the same code,
not a Rust refinement or a restriction on adversarial runs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round50
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- Data only. Every pointer is an absolute structured event index. -/
inductive TreeBuild : Nat → Type where
  | leaf (event : Nat) (leaf : Leaf) : TreeBuild 0
  | node {n : Nat} (event : Nat) (left right : TreeBuild n)
      (received : State) : TreeBuild (n+1)

def TreeBuild.event : {n : Nat} → TreeBuild n → Nat
  | _, .leaf j _ => j
  | _, .node j _ _ _ => j

def TreeBuild.root : {n : Nat} → TreeBuild n → State
  | _, .leaf _ l => l.label
  | _, .node _ _ _ v => v

def TreeBuild.leaves : {n : Nat} → TreeBuild n → List (Nat × Leaf)
  | _, .leaf j l => [(j,l)]
  | _, .node _ a b _ => a.leaves ++ b.leaves

/-- Cached-or-fallback answer at an absolute structured index. -/
def receivedAt (x : Public) (h : History) (r : SRun) (j : Nat)
    (address : Bytes) (fallback : State) : State :=
  (((r.events.take j).flatMap SEvent.erase).foldl (step x)
    ⟨h.table,[],[],[],false⟩).table address |>.getD fallback

/-- Equations concern the word actually received. Child links and metadata
are checked against eventAt, rather than inferred from address equality. -/
def TreeBuild.valid (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) :
    {n : Nat} → Nat → TreeBuild n → Prop
  | _, i, .leaf j l =>
      l.instanceId = id ∧ l.root = root ∧ l.position = i ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt x h r j l.address v = l.label
  | n+1, i, .node j a b value =>
      a.event < j ∧ b.event < j ∧
      (∃ v p c o, r.eventAt j = some (.buildNode id t n i a.event b.event
        a.root b.root v p c o) ∧
        receivedAt x h r j (Fixed.nodeAddress a.root b.root) v = value) ∧
      a.valid x h r id t root (2*i) ∧ b.valid x h r id t root (2*i+1)

/-- Every saved leaf belongs to a complete owned build. The completion marker
checks the root pointer, height and root value. Conversely every leaf of that
build is an actual commit of this instance, with its exact event index. -/
def WellFormedTree (x : Public) (h : History) (r : SRun) : Prop :=
  ∀ t l, Round49.Saved r t l → ∃ (n : Nat) (b : TreeBuild n) (done : Nat),
    b.root = l.root ∧ b.valid x h r l.instanceId t l.root 0 ∧
    b.event < done ∧ r.eventAt done = some (.treeBuilt l.instanceId t n b.event l.root) ∧
    ∀ j q, (∃ v p c o, r.eventAt j = some (.commit t q v p c o) ∧
      q.instanceId = l.instanceId) ↔ (j,q) ∈ b.leaves

def HonestCodeWellFormed {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    let r := (eval (complete h.table H) (code seed x h)).2.privateRun
    Round49.WellFormedCommit x h r ∧ WellFormedTree x h r

/-- eventAt yields a split at the STRUCTURED position, including ghosts. -/
theorem eventAt_split (r : SRun) (j : Nat) (e : SEvent)
    (atEvent : r.eventAt j = some e) :
    ∃ before after, r.events = before ++ e :: after ∧ before.length = j := by
  have atEvent' : r.events[j]? = some e := atEvent
  have split : ∀ (es : List SEvent) (i : Nat), es[i]? = some e →
      ∃ before after, es = before ++ e :: after ∧ before.length = i := by
    intro es
    induction es with
    | nil => intro i hit; simp at hit
    | cons a es ih =>
      intro i hit
      cases i with
      | zero =>
        have eq : a = e := Option.some.inj hit
        exact ⟨[],es,by simp [eq],rfl⟩
      | succ i =>
        obtain ⟨before,after,eq,len⟩ := ih i hit
        exact ⟨a::before,after,by simp [eq],by simp [len]⟩
  exact split r.events j atEvent' 

/-- Every covered leaf gives the exact syntactic receipt needed by the
provenance classifier; metadata equality is independent of address equality. -/
theorem covered_leaf_receipt (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt x h r j l.address v = l.label := by
  induction b generalizing i with
  | leaf k q =>
    have eq := List.mem_singleton.mp member
    have ej := congrArg Prod.fst eq
    have el := congrArg Prod.snd eq
    subst j
    subst l
    exact ⟨valid.1,valid.2.1,valid.2.2.2⟩
  | node k a b v ia ib =>
    rcases List.mem_append.mp member with ha | hb
    · exact ia (2*i) valid.2.2.2.1 ha
    · exact ib (2*i+1) valid.2.2.2.2 hb

/-- A completed build has its exact root event and full leaf coverage. -/
theorem saved_build (x : Public) (h : History) (r : SRun)
    (good : WellFormedTree x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) :
    ∃ (n : Nat) (b : TreeBuild n) (done : Nat),
      b.root = l.root ∧ b.valid x h r l.instanceId t l.root 0 ∧
      b.event < done ∧ r.eventAt done = some (.treeBuilt l.instanceId t n b.event l.root) ∧
      ∃ j, (j,l) ∈ b.leaves := by
  obtain ⟨n,b,done,root,valid,prior,marker,coverage⟩ := good t l saved
  obtain ⟨v,p,c,o,mem⟩ := saved
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨n,b,done,root,valid,prior,marker,j,
    (coverage j l).mp ⟨v,p,c,o,hj,rfl⟩⟩

#print axioms eventAt_split
#print axioms covered_leaf_receipt
#print axioms saved_build
end AspisRR.Round50
end
