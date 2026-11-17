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
  (((r.events.take j).flatMap SEvent.erase).foldl (PVSim.Round23.step x)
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

/-- Owned receipts for ALL internal nodes, not just for the root. -/
def TreeBuild.nodes (k : Nat) (id : CommitmentId) (t : Tree) :
    {n : Nat} → Nat → TreeBuild n → List NodeReceipt
  | _, _, .leaf _ _ => []
  | n+1, i, .node j a b _ =>
      ⟨k,j,id,t,n,i,a.root,b.root⟩ ::
        (a.nodes k id t (2*i) ++ b.nodes k id t (2*i+1))

/-- Every saved leaf belongs to a complete owned build. The completion marker
checks the root pointer, height and root value. Conversely every leaf of that
build is an actual commit of this instance, with its exact event index. -/
def WellFormedTree (x : Public) (h : History) (r : SRun) : Prop :=
  (∀ t l, Round49.Saved r t l → ∃ (n : Nat) (b : TreeBuild n) (done : Nat),
    b.root = l.root ∧ b.valid x h r l.instanceId t l.root 0 ∧
    b.event < done ∧ r.eventAt done = some (.treeBuilt l.instanceId t n b.event l.root) ∧
    ∀ j q, (∃ v p c o, r.eventAt j = some (.commit t q v p c o) ∧
      q.instanceId = l.instanceId) ↔ (j,q) ∈ b.leaves) ∧
  (∀ j id t level index le re left right answer pole commit origin,
    r.eventAt j = some (.buildNode id t level index le re left right answer pole commit origin) →
    ∃ (n : Nat) (b : TreeBuild n) (done : Nat) (root : State),
      b.root = root ∧ b.valid x h r id t root 0 ∧ b.event < done ∧
      r.eventAt done = some (.treeBuilt id t n b.event root) ∧
      NodeReceipt.mk 0 j id t level index left right ∈ b.nodes 0 id t 0) ∧
  (∀ done id t n rootEvent root,
    r.eventAt done = some (.treeBuilt id t n rootEvent root) →
    ∃ b : TreeBuild n, b.event = rootEvent ∧ b.root = root ∧
      b.valid x h r id t root 0 ∧ rootEvent < done)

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
    have ej : j = k := congrArg Prod.fst eq
    have el : l = q := congrArg Prod.snd eq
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
  obtain ⟨n,b,done,root,valid,prior,marker,coverage⟩ := good.1 t l saved
  obtain ⟨v,p,c,o,mem⟩ := saved
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨n,b,done,root,valid,prior,marker,j,
    (coverage j l).mp ⟨v,p,c,o,hj,rfl⟩⟩

/-- Every reached read remains in the private replay log, including cache hits. -/
theorem readFold_log_extends (rs : List (Bytes × State)) (s : Acc) :
    ∃ more, (rs.foldl readOne s).log = s.log ++ more := by
  induction rs generalizing s with
  | nil => exact ⟨[],by simp⟩
  | cons q rs ih =>
    obtain ⟨more,eq⟩ := ih (readOne s q)
    exact ⟨[(q.1,(s.table q.1).getD q.2)] ++ more,
      by simpa [readOne,List.append_assoc] using eq⟩

theorem step_log_extends (x : Public) (e : Event) (s : Acc) :
    ∃ more, (PVSim.Round23.step x s e).log = s.log ++ more := by
  cases e with
  | save l => exact ⟨[],by simp [PVSim.Round23.step]⟩
  | «prefix» a d b => exact readFold_log_extends _ _
  | query f v p c o => exact ⟨[(frameAddress x f,(s.table (frameAddress x f)).getD v)],rfl⟩
  | opening l =>
    cases hit : s.table l.address <;>
      simp [PVSim.Round23.step,hit,readOne]

theorem events_log_extends (x : Public) (es : List Event) (s : Acc) :
    ∃ more, (es.foldl (PVSim.Round23.step x) s).log = s.log ++ more := by
  induction es generalizing s with
  | nil => exact ⟨[],by simp⟩
  | cons e es ih =>
    obtain ⟨first,ef⟩ := step_log_extends x e s
    obtain ⟨rest,er⟩ := ih (PVSim.Round23.step x s e)
    exact ⟨first ++ rest,by simpa [ef,List.append_assoc] using er⟩

theorem query_logged (x : Public) (h : History) (es before after : List Event)
    (f : OwnFrame) (v : State) (p c : Bool) (o : State × List Bytes)
    (split : es = before ++ .query f v p c o :: after) :
    (frameAddress x f,((before.foldl (PVSim.Round23.step x) ⟨h.table,[],[],[],false⟩).table
      (frameAddress x f)).getD v) ∈
      (es.foldl (PVSim.Round23.step x) ⟨h.table,[],[],[],false⟩).log := by
  rw [split,List.foldl_append,List.foldl_cons]
  obtain ⟨more,eq⟩ := events_log_extends x after
    (PVSim.Round23.step x (before.foldl (PVSim.Round23.step x) ⟨h.table,[],[],[],false⟩) (.query f v p c o))
  rw [eq]
  exact List.mem_append_left _ (List.mem_append_right _ (by simp [PVSim.Round23.step,readOne]))

theorem commit_logged (x : Public) (h : History) (r : SRun)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.commit t l v p c o)) :
    (l.address,receivedAt x h r j l.address v) ∈ Round49.sharedLog x h r := by
  obtain ⟨before,after,eq,len⟩ := eventAt_split r j _ atEvent
  have erased : r.erase.events = before.flatMap SEvent.erase ++
      .query (.leaf l.tag l.payload l.salt) v p c o ::
        .save l :: after.flatMap SEvent.erase := by
    simp [SRun.erase,eq,List.flatMap_append,SEvent.erase]
  have logged := query_logged x h _ _ _ _ v p c o erased
  apply List.mem_append_right h.log
  simpa [Round49.sharedLog,execute,receivedAt,eq,← len,frameAddress,Leaf.address] using logged

theorem node_logged (x : Public) (h : History) (r : SRun)
    (j : Nat) (id : CommitmentId) (t : Tree) (n i le re : Nat)
    (a b v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.buildNode id t n i le re a b v p c o)) :
    (Fixed.nodeAddress a b,receivedAt x h r j (Fixed.nodeAddress a b) v) ∈
      Round49.sharedLog x h r := by
  obtain ⟨before,after,eq,len⟩ := eventAt_split r j _ atEvent
  have erased : r.erase.events = before.flatMap SEvent.erase ++
      .query (.node a b) v p c o :: after.flatMap SEvent.erase := by
    simp [SRun.erase,eq,List.flatMap_append,SEvent.erase]
  have logged := query_logged x h _ _ _ _ v p c o erased
  apply List.mem_append_right h.log
  simpa [Round49.sharedLog,execute,receivedAt,eq,← len,frameAddress] using logged

theorem covered_node_event (x : Public) (h : History) (r : SRun)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i : Nat) (q : NodeReceipt)
    (valid : b.valid x h r id t root i) (member : q ∈ b.nodes k id t i) :
    q.call = k ∧ ∃ le re v p c o,
      r.eventAt q.event = some (.buildNode q.instanceId q.tree q.level q.index le re
        q.left q.right v p c o) := by
  induction b generalizing i with
  | leaf j l => cases member
  | node j a b value ia ib =>
    rcases List.mem_cons.mp member with eq | mem
    · subst q
      obtain ⟨v,p,c,o,atEvent,_⟩ := valid.2.2.1
      exact ⟨rfl,a.event,b.event,v,p,c,o,atEvent⟩
    · rcases List.mem_append.mp mem with ha | hb
      · exact ia (2*i) valid.2.2.2.1 ha
      · exact ib (2*i+1) valid.2.2.2.2 hb

theorem leaf_at_occurrence (r : SRun) (before after : List Occurrence)
    (t : Tree) (l : Leaf) (j : Nat) (v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.commit t l v p c o)) :
    (Receipt.mk before.length j t l).at (before ++ .call r :: after) := by
  obtain ⟨es,fs,eq,len⟩ := eventAt_split r j _ atEvent
  exact ⟨before,after,r,es,fs,v,p,c,o,rfl,rfl,eq,len⟩

theorem covered_leaf_classification (x : Public) (h : History) (r : SRun)
    (before after : List Occurrence) (id : CommitmentId) (t : Tree) (root : State)
    {n : Nat} (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.valid x h r id t root i) (member : (j,l) ∈ b.leaves) :
    let receipt := Receipt.mk before.length j t l
    ∃ found, report (runPrefix x (before ++ .call r :: after)) l.address = some found ∧
      (Owned receipt.owner found ∨ Reuse receipt.owner found ∨ Outside found) ∧
      ¬ (Owned receipt.owner found ∧ Reuse receipt.owner found) ∧
      ¬ (Owned receipt.owner found ∧ Outside found) ∧
      ¬ (Reuse receipt.owner found ∧ Outside found) := by
  obtain ⟨_,_,v,p,c,o,atEvent,_⟩ := covered_leaf_receipt x h r id t root b i j l valid member
  exact receipt_classification x _ _ (leaf_at_occurrence r before after t l j v p c o atEvent)

theorem covered_node_classification (x : Public) (h : History) (r : SRun)
    (before after : List Occurrence) (id : CommitmentId) (t : Tree) (root : State)
    {n : Nat} (b : TreeBuild n) (i : Nat) (q : NodeReceipt)
    (valid : b.valid x h r id t root i) (member : q ∈ b.nodes before.length id t i) :
    ∃ found, report (runPrefix x (before ++ .call r :: after)) (q.address x) = some found ∧
      (Owned q.owner found ∨ Reuse q.owner found ∨ Outside found) ∧
      ¬ (Owned q.owner found ∧ Reuse q.owner found) ∧
      ¬ (Owned q.owner found ∧ Outside found) ∧
      ¬ (Reuse q.owner found ∧ Outside found) := by
  obtain ⟨call,le,re,v,p,c,o,atEvent⟩ := covered_node_event x h r before.length id t root b i q valid member
  obtain ⟨es,fs,eq,len⟩ := eventAt_split r q.event _ atEvent
  exact node_receipt_classification x _ q ⟨before,after,r,es,fs,le,re,v,p,c,o,rfl,call.symm,eq,len⟩

/-- Nonempty depth-zero guard: an actual received leaf and completion marker. -/
def completedSingle (t : Tree) (l : Leaf) : SRun :=
  ⟨[],[.commit t l l.label false false (l.label,[]),
    .treeBuilt l.instanceId t 0 0 l.root],none⟩

theorem completed_single_valid (x : Public) (t : Tree) (l : Leaf)
    (root : l.label = l.root) (pos : l.position = 0) :
    (TreeBuild.leaf 0 l).valid x Provenance.empty.history (completedSingle t l)
      l.instanceId t l.root 0 := by
  refine ⟨rfl,rfl,pos,l.label,false,false,(l.label,[]),rfl,?_⟩
  rfl

theorem completed_single_wellformed (x : Public) (t : Tree) (l : Leaf)
    (root : l.label = l.root) (pos : l.position = 0) :
    WellFormedTree x Provenance.empty.history (completedSingle t l) := by
  have valid := completed_single_valid x t l root pos
  refine ⟨?_,?_,?_⟩
  · intro u q saved
    have eq : u = t ∧ q = l := by simpa [Round49.Saved,completedSingle] using saved
    rcases eq with ⟨eu,eq⟩
    subst u
    subst q
    refine ⟨0,.leaf 0 l,1,root,valid,by decide,rfl,?_⟩
    intro j q
    cases j with
    | zero =>
      simp only [SRun.eventAt,completedSingle,List.getElem?_cons_zero,Option.some.injEq,
        SEvent.commit.injEq,TreeBuild.leaves,List.mem_singleton,Prod.mk.injEq,true_and]
      constructor
      · rintro ⟨v,p,c,o,⟨_,eq,_,_,_,_⟩,same⟩
        exact ⟨rfl,eq.symm⟩
      · rintro ⟨_,eq⟩
        subst q
        exact ⟨l.label,false,false,(l.label,[]),⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    | succ j =>
      cases j with
      | zero =>
      simp only [SRun.eventAt,completedSingle,List.getElem?_cons_zero,Option.some.injEq,
        SEvent.commit.injEq,TreeBuild.leaves,List.mem_singleton,Prod.mk.injEq,true_and]
      constructor
      · rintro ⟨v,p,c,o,⟨_,eq,_,_,_,_⟩,same⟩
        exact ⟨rfl,eq.symm⟩
      · rintro ⟨_,eq⟩
        subst q
        exact ⟨l.label,false,false,(l.label,[]),⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      | succ j => simp [SRun.eventAt,completedSingle,TreeBuild.leaves]
  · intro j id u level index le re a b answer pole commit origin atEvent
    cases j with
    | zero => simp [SRun.eventAt,completedSingle] at atEvent
    | succ j =>
      cases j with
      | zero => simp [SRun.eventAt,completedSingle] at atEvent
      | succ j => simp [SRun.eventAt,completedSingle] at atEvent
  · intro done id u n rootEvent value atEvent
    cases done with
    | zero => simp [SRun.eventAt,completedSingle] at atEvent
    | succ done =>
      cases done with
      | zero =>
        have eq : l.instanceId = id ∧ t = u ∧ 0 = n ∧ 0 = rootEvent ∧ l.root = value := by
          simpa [SRun.eventAt,completedSingle] using atEvent
        rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
        exact ⟨.leaf 0 l,rfl,root,valid,by decide⟩
      | succ done => simp [SRun.eventAt,completedSingle] at atEvent

#print axioms completed_single_valid
#print axioms completed_single_wellformed
#print axioms eventAt_split
#print axioms covered_leaf_receipt
#print axioms saved_build
#print axioms readFold_log_extends
#print axioms step_log_extends
#print axioms events_log_extends
#print axioms query_logged
#print axioms commit_logged
#print axioms node_logged
#print axioms covered_node_event
#print axioms leaf_at_occurrence
#print axioms covered_leaf_classification
#print axioms covered_node_classification
end AspisRR.Round50
end
