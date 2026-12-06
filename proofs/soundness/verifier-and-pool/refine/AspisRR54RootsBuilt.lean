import AspisRR53OwningRead

/-! Guarded honest-code root coverage. Source attachment: every published
commitment root is the root of a tree the prover built (structured-stream
conformance, client pin aee17fea8c4). No Rust attachment is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round54
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Operational VisitTrace Round50

/-- A marker in THIS call, retaining its instance, kind, height and root pointer.
The fixed drawn observer has no instance/kind fields; those are recovered from
this marker and checked against the actual reader by WellFormedTree. -/
def BuiltRoot (r : SRun) (root : State) : Prop :=
  ∃ done id t height rootEvent,
    r.eventAt done = some (.treeBuilt id t height rootEvent root)

/-- Every received/reported root of the actual returned call has a completion.
This quantifies over the SAME code and completed history as the Fixed premises.
It neither assumes an owning read nor carries a partition or probability law. -/
def RootsBuilt {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    let call := (eval (complete h.table H) (code seed x h)).2
    ∀ root ∈ (Round47.drawn x h call).roots, BuiltRoot call.privateRun root

def HonestCodeWellFormed2 {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round50.HonestCodeWellFormed code ∧ RootsBuilt code

/-- The owning READ, including the degenerate height-zero leaf case. Marker
and reader carry the SAME instance/kind; received values, not annotations,
are compared with the reported root. A treeBuilt ghost is not a read. -/
def RootRead (x : Public) (h : History) (r : SRun) (root : State) : Prop :=
  ∃ done id t height rootEvent,
    r.eventAt done = some (.treeBuilt id t height rootEvent root) ∧
    ((height = 0 ∧ ∃ l v p c o,
        r.eventAt rootEvent = some (.commit t l v p c o) ∧
        l.instanceId = id ∧ l.position = 0 ∧ l.root = root ∧
        receivedAt x h r rootEvent l.address v = root) ∨
      (∃ level le re a b v p c o, height = level+1 ∧
        r.eventAt rootEvent = some (.buildNode id t level 0 le re a b v p c o) ∧
        receivedAt x h r rootEvent (Fixed.nodeAddress a b) v = root))

theorem built_root_read (x : Public) (h : History) (r : SRun) (root : State)
    (good : WellFormedTree x h r) (built : BuiltRoot r root) :
    RootRead x h r root := by
  obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  refine ⟨done,id,t,height,rootEvent,marker,?_⟩
  cases height with
  | zero =>
    left
    obtain ⟨b,eventEq,rootEq,valid,_⟩ := good.2.2 done id t 0 rootEvent root marker
    cases b with
    | leaf j l =>
      change j = rootEvent at eventEq
      change l.label = root at rootEq
      subst j
      obtain ⟨instanceEq,rootField,pos,v,p,c,o,atEvent,received⟩ := valid
      exact ⟨rfl,l,v,p,c,o,atEvent,instanceEq,pos,rootField,received.trans rootEq⟩
  | succ level =>
    right
    obtain ⟨le,re,a,b,v,p,c,o,atEvent,received,_⟩ :=
      Round53.completed_root_read x h r good done id t level rootEvent root marker
    exact ⟨level,le,re,a,b,v,p,c,o,rfl,atEvent,received⟩

/-- A recovered owning read is a real entry of this call's replay log. -/
theorem root_read_logged (x : Public) (h : History) (r : SRun) (root : State)
    (reader : RootRead x h r root) :
    ∃ address, (address,root) ∈ Round49.sharedLog x h r := by
  obtain ⟨done,id,t,height,rootEvent,marker,leaf | node⟩ := reader
  · obtain ⟨_,l,v,p,c,o,atEvent,_,_,_,received⟩ := leaf
    refine ⟨l.address,?_⟩
    simpa only [received] using commit_logged x h r rootEvent t l v p c o atEvent
  · obtain ⟨level,le,re,a,b,v,p,c,o,_,atEvent,received⟩ := node
    refine ⟨Fixed.nodeAddress a b,?_⟩
    simpa only [received] using node_logged x h r rootEvent id t level 0 le re a b v p c o atEvent

/-- Exact round-52 run, including its collision-free chosen value, violates
root coverage; this remains a diagnostic, not an accepted forgery. -/
theorem ordinary_violator (x : Public) (a b v : State) :
    ¬ (∀ root ∈ (Round47.drawn x Provenance.empty.history
      (Round47.replay x Provenance.empty.history (Round49.nodeOnly a b v))).roots,
      BuiltRoot (Round49.nodeOnly a b v) root) := by
  intro all
  have built := all v (by rw [Round49.node_only_received]; simp)
  obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  exact (Round53.ordinary_has_no_owning_read a b v).2
    done id t height rootEvent v marker

/-- The exact old honest-code premise permits this code at every history. -/
def ordinaryCode (a b v : State) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .done (Round47.replay x h (Round49.nodeOnly a b v))

theorem ordinary_code_wellformed (a b v : State) :
    Round50.HonestCodeWellFormed (ordinaryCode a b v) := by
  intro seed x h H
  exact Round52.ordinary_wellformed x h a b v

theorem ordinary_code_violator (x : Public) (a b v : State) :
    ¬ RootsBuilt (ordinaryCode a b v) := by
  intro good
  exact ordinary_violator x a b v (good () x Provenance.empty.history (fun _ => v))

/-- Nonempty root-coverage satisfier: the received leaf has its own marker.
The root=label and position premises are exactly the depth-zero build shape. -/
theorem completed_single_roots (x : Public) (t : Tree) (l : Leaf)
    (root : l.label = l.root) :
    ∀ value ∈ (Round47.drawn x Provenance.empty.history
      (Round47.replay x Provenance.empty.history (completedSingle t l))).roots,
      BuiltRoot (completedSingle t l) value := by
  intro value member
  have eq : value = l.label := by
    simpa [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
      PVSim.Round23.drawn,drawData,receivedRoots,completedSingle,SRun.erase,
      SEvent.erase,Provenance.empty] using member
  subst value
  exact ⟨1,l.instanceId,t,0,0,by simpa [root] using
    (show (completedSingle t l).eventAt 1 =
      some (.treeBuilt l.instanceId t 0 0 l.root) from rfl)⟩

/-- HonestCodeWellFormed2 is satisfiable on every history, including cache hits. -/
theorem honest_satisfier : HonestCodeWellFormed2 Round49.emptyCode := by
  constructor
  · intro seed x h H
    refine ⟨?_,?_,?_,?_⟩
    · intro before after t l v p c o eq
      have len := congrArg List.length eq
      simp [Round49.emptyCode,eval,Round47.replay] at len
    · intro t l saved
      simp [Round49.emptyCode,eval,Round47.replay,Round49.Saved] at saved
    · intro j id t level index le re a b v p c o hit
      simp [Round49.emptyCode,eval,Round47.replay,SRun.eventAt] at hit
    · intro done id t n rootEvent root hit
      simp [Round49.emptyCode,eval,Round47.replay,SRun.eventAt] at hit
  · intro seed x h H
    dsimp only
    intro root member
    simp [Round49.emptyCode,eval,Round47.drawn,Round47.eraseCall,Round47.replay,
      PVSim.Round23.replay,PVSim.Round23.drawn,drawData,receivedRoots,SRun.erase] at member

/-- Proof-local induction predicate; no new assumption on arbitrary runs. -/
def RootVisits (H : Bytes → State) {O : Type} : VisitTrace.Trace SRun O → Prop
  | .done _ => True
  | .ask _ a next => RootVisits H (next (H a))
  | .visit x h call next =>
      (∀ root ∈ (Round47.drawn x h call).roots, BuiltRoot call.privateRun root) ∧
        RootVisits H next

variable {Seed O R : Type}

theorem roots_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → VisitTrace.Trace SRun R)
    (tail : RootVisits H (k (eval H P).2)) :
    RootVisits H (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem roots_seq (H : Bytes → State) (P : VisitTrace.Trace SRun O)
    (k : O → VisitTrace.Trace SRun R) (head : RootVisits H P)
    (tail : RootVisits H (k (eval H (VisitTrace.erase P)).2)) :
    RootVisits H (seq P k) := by
  induction P with
  | done o => exact tail
  | ask origin a next ih => exact ih (H a) head tail
  | visit x h call next ih => exact ⟨head.1,ih head.2 tail⟩

theorem roots_invoke (H : Bytes → State)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : RootsBuilt code) (seed : Seed) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → VisitTrace.Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → RootVisits H (k reply hh)) :
    RootVisits H (invoke (code seed) x h k) := by
  unfold invoke
  apply roots_lift
  have good := track_agrees H (code seed x h) h agree
  have roots := honest seed x h H
  rw [complete_agrees H h.table agree] at roots
  rw [track_eval] at good ⊢
  exact ⟨roots,tail _ _ good⟩

theorem roots_game (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (honest : RootsBuilt code) (nc pc : Nat → Seed) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (agree : TableAgrees H h.table) :
    RootVisits H (VisitTrace.game sample code nc pc adv j xs hs q h) := by
  induction adv generalizing j xs hs q h with
  | output f => trivial
  | hash a k ih =>
    exact ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a),h.log++[(a,H a)],h.replies⟩ (agrees_put H h.table agree a)
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · rw [VisitTrace.game,if_pos rel]
      apply roots_invoke H code honest (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good
    · rw [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies++[none]⟩ agree
  | prove_h i k ih =>
    unfold VisitTrace.game
    apply roots_lift
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good ⊢
    apply roots_invoke H code honest (pc j) _ _ good
    intro reply hh good'
    exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies++[reply]⟩ good'

theorem roots_member (H : Bytes → State) (T : VisitTrace.Trace SRun O)
    (good : RootVisits H T) (v : Invocation SRun)
    (member : v ∈ (VisitTrace.run H T).2.2.2) :
    ∀ root ∈ (Round47.drawn v.publicInput v.history v.call).roots,
      BuiltRoot v.call.privateRun root := by
  induction T with
  | done o => cases member
  | ask origin a next ih => exact ih (H a) good member
  | visit x h call next ih =>
    rcases List.mem_cons.mp member with eq | mem
    · subst v; exact good.1
    · exact ih good.2 mem

/-- EVERY reused root (not just one selected witness) has an owning read in
an actual invocation. Provider/joint law/total-first-read budget remain explicit
in this operational interface. Provider and joint law transport the owning
read to the ACTUAL shared log; the budget is retained for the collision
consumer. None is discharged or replaced by a coverage callback. -/
theorem operational_root_reads (H : Bytes → State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (d : Decision) :
    let T := VisitTrace.experiment D d
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    ∀ root ∈ Round47.own T (eval H (VisitTrace.erase T)),
      ∃ v ∈ (VisitTrace.run H T).2.2.2,
        RootRead v.publicInput v.history v.call.privateRun root ∧
        ∃ address, (address,root) ∈ (eval H (VisitTrace.erase T)).1 ∧ H address = root := by
  intro T _budget root member
  have roots : RootVisits H T := by
    apply roots_seq H _ _ (roots_game H sample code honest.2 nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply roots_lift
    trivial
  have good : Round51.WellFormedVisits H T := by
    apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code honest.1 nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply Round51.wellformed_lift
    trivial
  change root ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T)) at member
  rw [Round37.produced_at] at member
  obtain ⟨v,invoked,reported⟩ := List.mem_flatMap.mp member
  have reader := built_root_read _ _ _ root
    (Round51.wellformed_member H T good v invoked).2
    (roots_member H T roots v invoked root reported)
  obtain ⟨address,logged⟩ := root_read_logged _ _ _ root reader
  have included := operational_shared_log H n c sample runs code provider law nc pc adv D d v invoked
  have actual := included.subset logged
  exact ⟨v,invoked,reader,address,actual,(FS.eval_consistent H _ _ actual).symm⟩

/-- Direct attachment of ReusedAccept to a completion and its owning read;
no caller supplies a marker or an association equation. -/
theorem accepted_root_read (H : Bytes → State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
      ∃ kind < 3, ∃ v ∈ (VisitTrace.run H T).2.2.2,
        RootRead v.publicInput v.history v.call.privateRun
          (OraclePortBatchDraft.committedRoot p kind) ∧
        ∃ address, (address,OraclePortBatchDraft.committedRoot p kind) ∈
          (eval H (VisitTrace.erase T)).1 ∧
          H address = OraclePortBatchDraft.committedRoot p kind := by
  intro T budget accepted
  obtain ⟨p,parsed,kind,bound,member⟩ := accepted.2.2
  obtain ⟨v,invoked,reader⟩ := operational_root_reads H n c Q sample runs code
    honest provider law nc pc adv D AspisR33.dV_aspisR33 budget _ member
  exact ⟨p,parsed,kind,bound,v,invoked,reader⟩

/-- Root coverage does not impose production dimensions. A valid nonempty
completed tree can have height zero and no buildNode at ANY index. This is
not a ReusedAccept counterexample; the accepted-path association must still
be derived rather than inferred from the name RootsBuilt. -/
theorem completed_single_no_node (t : Tree) (l : Leaf) :
    ∀ j id u level index le re a b v p c o,
      (completedSingle t l).eventAt j ≠
        some (.buildNode id u level index le re a b v p c o) := by
  intro j id u level index le re a b v p c o
  cases j with
  | zero => simp [SRun.eventAt,completedSingle]
  | succ j =>
    cases j with
    | zero => simp [SRun.eventAt,completedSingle]
    | succ j => simp [SRun.eventAt,completedSingle]

#print axioms built_root_read
#print axioms root_read_logged
#print axioms ordinary_violator
#print axioms ordinary_code_wellformed
#print axioms ordinary_code_violator
#print axioms completed_single_roots
#print axioms honest_satisfier
#print axioms roots_lift
#print axioms roots_seq
#print axioms roots_invoke
#print axioms roots_game
#print axioms roots_member
#print axioms operational_root_reads
#print axioms accepted_root_read
#print axioms completed_single_no_node
end AspisRR.Round54
end
