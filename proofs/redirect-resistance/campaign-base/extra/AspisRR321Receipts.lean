import AspisRR321Observers

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round321
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.ReadScope AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320
attribute [local instance] Classical.propDecidable

open AspisRR.Round50

/-- Cached-or-fallback receipt at a structured event index, using this node grammar. -/
def receivedAt (node : NodeAddress) (x : Public) (h : History) (r : SRun) (j : Nat)
    (address : Bytes) (fallback : State) : State :=
  (((r.events.take j).flatMap SEvent.erase).foldl (Round320.eventStep node x)
    ⟨h.table,[],[],[],false⟩).table address |>.getD fallback

def sharedLog (node : NodeAddress) (x : Public) (h : History) (r : SRun) : List (Bytes × State) :=
  h.log ++ (rawExecute node x h r).log

/-- Node receipts retain their original data carrier, with address interpreted here. -/
def nodeAddress (node : NodeAddress) (q : NodeReceipt) : Bytes := node q.left q.right

def treeValid (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) :
    {n : Nat} → Nat → TreeBuild n → Prop
  | _, i, .leaf j l =>
      l.instanceId = id ∧ l.root = root ∧ l.position = i ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt node x h r j l.address v = l.label
  | n+1, i, .node j a b value =>
      a.event < j ∧ b.event < j ∧
      (∃ v p c o, r.eventAt j = some (.buildNode id t n i a.event b.event
        a.root b.root v p c o) ∧
        receivedAt node x h r j (node a.root b.root) v = value) ∧
      treeValid node x h r id t root (2*i) a ∧ treeValid node x h r id t root (2*i+1) b

theorem receivedAt_old (x : Public) (h : History) (r : SRun) (j : Nat) (a : Bytes) (v : State) :
    receivedAt Fixed.nodeAddress x h r j a v = Round50.receivedAt x h r j a v := by
  have hs : Round320.eventStep Fixed.nodeAddress x = PVSim.Round23.step x :=
    funext fun s => funext fun e => Round320.eventStep_old x s e
  simp only [receivedAt, Round50.receivedAt, hs]

theorem sharedLog_old (x : Public) (h : History) (r : SRun) :
    sharedLog Fixed.nodeAddress x h r = Round49.sharedLog x h r := by
  simp only [sharedLog, Round49.sharedLog, rawExecute_old]

theorem nodeAddress_old (x : Public) (q : NodeReceipt) :
    nodeAddress Fixed.nodeAddress q = q.address x := rfl

theorem treeValid_old (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n) (i : Nat) :
    treeValid Fixed.nodeAddress x h r id t root i b = b.valid x h r id t root i := by
  induction b generalizing i with
  | leaf j l => simp only [treeValid, TreeBuild.valid, receivedAt_old]
  | node j a b v ia ib => simp only [treeValid, TreeBuild.valid, receivedAt_old, ia, ib]

theorem covered_leaf_receipt (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : treeValid node x h r id t root i b) (member : (j,l) ∈ b.leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt node x h r j l.address v = l.label := by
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


theorem step_log_extends (node : NodeAddress) (x : Public) (e : Event) (s : Acc) :
    ∃ more, (Round320.eventStep node x s e).log = s.log ++ more := by
  cases e with
  | save l => exact ⟨[],by simp [Round320.eventStep]⟩
  | «prefix» a d b => exact readFold_log_extends _ _
  | query f v p c o => exact ⟨[(Round320.frameAddress node x f,(s.table (Round320.frameAddress node x f)).getD v)],rfl⟩
  | opening l =>
    cases hit : s.table l.address <;>
      simp [Round320.eventStep,hit,readOne]


theorem events_log_extends (node : NodeAddress) (x : Public) (es : List Event) (s : Acc) :
    ∃ more, (es.foldl (Round320.eventStep node x) s).log = s.log ++ more := by
  induction es generalizing s with
  | nil => exact ⟨[],by simp⟩
  | cons e es ih =>
    obtain ⟨first,ef⟩ := step_log_extends node x e s
    obtain ⟨rest,er⟩ := ih (Round320.eventStep node x s e)
    exact ⟨first ++ rest,by simpa [ef,List.append_assoc] using er⟩


theorem query_logged (node : NodeAddress) (x : Public) (h : History) (es before after : List Event)
    (f : OwnFrame) (v : State) (p c : Bool) (o : State × List Bytes)
    (split : es = before ++ .query f v p c o :: after) :
    (Round320.frameAddress node x f,((before.foldl (Round320.eventStep node x) ⟨h.table,[],[],[],false⟩).table
      (Round320.frameAddress node x f)).getD v) ∈
      (es.foldl (Round320.eventStep node x) ⟨h.table,[],[],[],false⟩).log := by
  rw [split,List.foldl_append,List.foldl_cons]
  obtain ⟨more,eq⟩ := events_log_extends node x after
    (Round320.eventStep node x (before.foldl (Round320.eventStep node x) ⟨h.table,[],[],[],false⟩) (.query f v p c o))
  rw [eq]
  exact List.mem_append_left _ (List.mem_append_right _ (by simp [Round320.eventStep,readOne]))


theorem commit_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (j : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.commit t l v p c o)) :
    (l.address,receivedAt node x h r j l.address v) ∈ sharedLog node x h r := by
  obtain ⟨before,after,eq,len⟩ := eventAt_split r j _ atEvent
  have erased : r.erase.events = before.flatMap SEvent.erase ++
      .query (.leaf l.tag l.payload l.salt) v p c o ::
        .save l :: after.flatMap SEvent.erase := by
    simp [SRun.erase,eq,List.flatMap_append,SEvent.erase]
  have logged := query_logged node x h _ _ _ _ v p c o erased
  apply List.mem_append_right h.log
  simpa [Round49.sharedLog,rawExecute,receivedAt,eq,← len,Round320.frameAddress,Leaf.address] using logged


theorem node_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (j : Nat) (id : CommitmentId) (t : Tree) (n i le re : Nat)
    (a b v : State) (p c : Bool) (o : State × List Bytes)
    (atEvent : r.eventAt j = some (.buildNode id t n i le re a b v p c o)) :
    (node a b,receivedAt node x h r j (node a b) v) ∈
      sharedLog node x h r := by
  obtain ⟨before,after,eq,len⟩ := eventAt_split r j _ atEvent
  have erased : r.erase.events = before.flatMap SEvent.erase ++
      .query (.node a b) v p c o :: after.flatMap SEvent.erase := by
    simp [SRun.erase,eq,List.flatMap_append,SEvent.erase]
  have logged := query_logged node x h _ _ _ _ v p c o erased
  apply List.mem_append_right h.log
  simpa [Round49.sharedLog,rawExecute,receivedAt,eq,← len,Round320.frameAddress] using logged


theorem received_query (node : NodeAddress) (x : AspisRR.Public) (s : Acc) (es : List Event)
    (root : State) (member : root ∈ receivedRoots node x s es) :
    ∃ pre frame answer pole commit origin post,
      es = pre ++ .query frame answer pole commit origin :: post ∧
      root = ((pre.foldl (Round320.eventStep node x) s).table (Round320.frameAddress node x frame)).getD answer := by
  induction es generalizing s with
  | nil => cases member
  | cons e es ih =>
    have tail (h : root ∈ receivedRoots node x (Round320.eventStep node x s e) es) :
        ∃ pre frame answer pole commit origin post,
          e :: es = pre ++ .query frame answer pole commit origin :: post ∧
          root = ((pre.foldl (Round320.eventStep node x) s).table (Round320.frameAddress node x frame)).getD answer := by
      obtain ⟨pre,f,a,p,c,o,post,eq,value⟩ := ih (Round320.eventStep node x s e) h
      exact ⟨e::pre,f,a,p,c,o,post,congrArg (List.cons e) eq,value⟩
    cases e with
    | query f a p c o =>
      rcases List.mem_cons.mp member with eq | rest
      · exact ⟨[],f,a,p,c,o,es,rfl,eq⟩
      · exact tail rest
    | «prefix» a d b => exact tail member
    | save l => exact tail member
    | opening l => exact tail member


theorem accepted_reuse_query (node : NodeAddress)
    (T : VisitTrace.Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (coins : HonestIdeal.Coins)
    (accepted : RootSplit.ReusedAccept (own node T) (eval H (VisitTrace.erase T)) coins) :
    ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
      ∃ tree < 3, ∃ v ∈ (VisitTrace.run H T).2.2.2,
        ∃ pre frame answer pole commit origin post,
          v.call.privateRun.erase.events = pre ++ .query frame answer pole commit origin :: post ∧
          AspisR1.OraclePortBatchDraft.committedRoot p tree =
            ((pre.foldl (Round320.eventStep node v.publicInput) ⟨v.history.table,[],[],[],false⟩).table
              (Round320.frameAddress node v.publicInput frame)).getD answer := by
  obtain ⟨p,parsed,tree,bound,member⟩ := accepted.2.2
  change AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
    Round37.produced T (drawn node) (eval H (VisitTrace.erase T)) at member
  rw [Round37.produced_at] at member
  obtain ⟨v,invoked,receipt⟩ := List.mem_flatMap.mp member
  change AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
    receivedRoots node v.publicInput ⟨v.history.table,[],[],[],false⟩
      v.call.privateRun.erase.events at receipt
  exact ⟨p,parsed,tree,bound,v,invoked,received_query node _ _ _ _ receipt⟩


/-- The receipt is an actual private node event, even when its answer is cached. -/
theorem node_receipt_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (q : NodeReceipt) (le re : Nat) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt q.event = some
      (.buildNode q.instanceId q.tree q.level q.index le re q.left q.right v p c o)) :
    (nodeAddress node q, receivedAt node x h r q.event (nodeAddress node q) v) ∈
      sharedLog node x h r :=
  node_logged node x h r q.event q.instanceId q.tree q.level q.index le re q.left q.right v p c o hit

#print axioms receivedAt_old
#print axioms sharedLog_old
#print axioms nodeAddress_old
#print axioms treeValid_old
#print axioms covered_leaf_receipt
#print axioms step_log_extends
#print axioms events_log_extends
#print axioms query_logged
#print axioms commit_logged
#print axioms node_logged
#print axioms received_query
#print axioms accepted_reuse_query
#print axioms node_receipt_logged
end AspisRR.Round321
end
