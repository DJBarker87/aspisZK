import Provenance
import AspisRR45ReceiptProvenance

/-! Structured calls with the fixed observers applied to erasure.
This does not assert Rust attachment or an accepted-reuse probability bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round47
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- Only the private run carrier changes; every public call field is retained. -/
def eraseCall (r : JointCall SRun) : JointCall PVSim.Round23.Run :=
  { r.toCallRecord with privateRun := r.privateRun.erase }

def replay (x : Public) (h : History) (r : SRun) : JointCall SRun :=
  let c := PVSim.Round23.replay x h r.erase
  { c.toCallRecord with privateRun := r }

theorem replay_erasure (x : Public) (h : History) (r : SRun) :
    eraseCall (replay x h r) = PVSim.Round23.replay x h r.erase := rfl

def simulator (runs : Public → History → Law SRun) : Repaired.Simulator SRun :=
  fun x h => (runs x h).map (fun rw => (replay x h rw.1,rw.2))

def drawn : DrawsObserver SRun := fun x h r => PVSim.Round23.drawn x h (eraseCall r)
def source : SourceObserver SRun := fun x h r => PVSim.Round23.source x h (eraseCall r)
def trace : Repaired.CompletionObserver SRun := fun x h r => PVSim.Round23.trace x h (eraseCall r)
def opened : Repaired.OpenedObserver SRun := fun x h r => PVSim.Round23.openedObserver x h (eraseCall r)

def scope : ScopeObserver SRun := fun x h r => PVSim.Round23.scope x h (eraseCall r)
def pole : ChronologyObserver SRun := fun x h r => PVSim.Round23.pole x h (eraseCall r)
def commit : ChronologyObserver SRun := fun x h r => PVSim.Round23.commit x h (eraseCall r)
def publication : PublicationObserver SRun := fun x h r => PVSim.Round23.publication x h (eraseCall r)
def path : PathsObserver SRun := fun x h r => PVSim.Round23.path x h (eraseCall r)

def own (T : VisitTrace.Trace SRun (Outcome × Bool)) : AspisRR.Run → List State :=
  Round37.produced T drawn

/-- The existing operational game, specialized to structured private calls. -/
def game {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) : VisitTrace.Trace SRun Outcome :=
  VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨fun _ => none,[],[]⟩

/-- Full observer equality, including all SourceCall fields, on replay. -/
theorem observers_at (x : Public) (h : History) (r : SRun) :
    source x h (replay x h r) = PVSim.Round23.source x h (PVSim.Round23.replay x h r.erase) ∧
    drawn x h (replay x h r) = PVSim.Round23.drawn x h (PVSim.Round23.replay x h r.erase) ∧
    trace x h (replay x h r) = PVSim.Round23.trace x h (PVSim.Round23.replay x h r.erase) ∧
    opened x h (replay x h r) = PVSim.Round23.openedObserver x h (PVSim.Round23.replay x h r.erase) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The accepted root still attaches to an actual query in the erased run.
It does not yet attach to a leaf receipt: internal-node queries are ordinary. -/
theorem accepted_reuse_query
    (T : VisitTrace.Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (coins : HonestIdeal.Coins)
    (accepted : RootSplit.ReusedAccept (own T) (eval H (VisitTrace.erase T)) coins) :
    ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
      ∃ tree < 3, ∃ v ∈ (VisitTrace.run H T).2.2.2,
        ∃ pre frame answer pole commit origin post,
          v.call.privateRun.erase.events = pre ++ .query frame answer pole commit origin :: post ∧
          AspisR1.OraclePortBatchDraft.committedRoot p tree =
            ((pre.foldl (PVSim.Round23.step v.publicInput) ⟨v.history.table,[],[],[],false⟩).table
              (frameAddress v.publicInput frame)).getD answer := by
  obtain ⟨p,parsed,tree,bound,member⟩ := accepted.2.2
  change AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
    Round37.produced T drawn (eval H (VisitTrace.erase T)) at member
  rw [Round37.produced_at] at member
  obtain ⟨v,invoked,receipt⟩ := List.mem_flatMap.mp member
  change AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
    receivedRoots v.publicInput ⟨v.history.table,[],[],[],false⟩
      v.call.privateRun.erase.events at receipt
  exact ⟨p,parsed,tree,bound,v,invoked,Round45.received_query _ _ _ _ receipt⟩

/-- A genuine leaf receipt can reuse a prior save of the SAME instance,
even within one call. Receipt-level Reuse is not cross-instance alias. -/
def twice (t : Tree) (l : Leaf) (v : State) : SRun :=
  ⟨[],[.commit t l v false false (v,[]),.commit t l v false false (v,[])],none⟩

theorem same_instance_reuse (x : Public) (t : Tree) (l : Leaf) (v : State) :
    let r : Receipt := ⟨0,1,t,l⟩
    r.at [.call (twice t l v)] ∧
    report (runPrefix x [.call (twice t l v)]) l.address =
      some (.owned 0 0 ⟨l.instanceId,t,l.position⟩) ∧
    Reuse r.owner (.owned 0 0 ⟨l.instanceId,t,l.position⟩) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact ⟨[],[],twice t l v,[.commit t l v false false (v,[])],[],v,false,false,(v,[]),
      rfl,rfl,rfl,rfl⟩
  · simp [report,origins,runPrefix,replayFrom,Provenance.advance,empty,occurrenceLedger,
      twice,callLedger,eventLedger,SEvent.erase,eventReads,eventOrigin,SEvent.tag,
      first,frameAddress,Leaf.address]
  · right
    left
    refine ⟨0,0,⟨l.instanceId,t,l.position⟩,rfl,?_⟩
    simp [Receipt.owner]

/-- W-INSTANCE-OWNERSHIP must count distinct saving CALL occurrences for
an instance, including refused attempts. retry_distinct does not bound that
count and does not imply distinct instanceIds or fresh addresses. -/
theorem retry_same_instance (k n j e : Nat) (t : Tag) (different : k ≠ n) :
    Origin.owned k j t ≠ Origin.owned n e t :=
  retry_distinct k n j e t t different

/-- Every old run still has a structured representation using ordinary events.
Thus changing the carrier alone supplies no new source invariant. -/
def ordinaryRun (r : PVSim.Round23.Run) : SRun :=
  ⟨r.coins,r.events.map SEvent.ordinary,r.result⟩

theorem ordinaryRun_erasure (r : PVSim.Round23.Run) :
    (ordinaryRun r).erase = r := by
  cases r with
  | mk coins events result =>
    simp [ordinaryRun,SRun.erase,List.flatMap_map,SEvent.erase]

/-- Structured syntax does not associate a received word with Leaf.root.
This diagnostic is not an accepted-forgery counterexample. -/
theorem single_commit_boundary (x : Public) (t : Tree) (l : Leaf) (v : State) :
    let r : SRun := ⟨[],[.commit t l v false false (v,[])],none⟩
    (drawn x Provenance.empty.history (replay x Provenance.empty.history r)).roots = [v] ∧
    trace x Provenance.empty.history (replay x Provenance.empty.history r) =
      [.read l.address v,l.saved] := by
  simp [drawn,trace,eraseCall,replay,PVSim.Round23.replay,PVSim.Round23.drawn,
    PVSim.Round23.trace,drawData,receivedRoots,execute,SRun.erase,SEvent.erase,
    PVSim.Round23.step,eventReads,readOne,Provenance.empty,frameAddress,Leaf.address]

#print axioms ordinaryRun_erasure
#print axioms replay_erasure
#print axioms observers_at
#print axioms accepted_reuse_query
#print axioms same_instance_reuse
#print axioms retry_same_instance
#print axioms single_commit_boundary
end AspisRR.Round47
end
