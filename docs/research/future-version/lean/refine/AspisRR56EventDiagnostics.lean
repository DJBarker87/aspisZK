import AspisRR56SemanticEvents

/-! Small semantic satisfiers/violators. These exercise the exact bodies used
by the five events, not reachability of an accepted forgery. Decoder/candidate
attachment remains mandatory in the outer four predicates. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round56
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- A private save followed by an actual opening. The read is a cache hit. -/
def shown (x : Public) (l : Leaf) : Invocation SRun :=
  let r : SRun := ⟨[],[.commit .C1 l l.label false false (l.label,[]),
    .ordinary (.opening l)],none⟩
  ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history r,[]⟩

def hidden (x : Public) (l : Leaf) : Invocation SRun :=
  let r : SRun := ⟨[],[.commit .C1 l l.label false false (l.label,[])],none⟩
  ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history r,[]⟩

theorem visible_satisfier (x : Public) (l : Leaf) : Visible (shown x l) l := by
  simp [Visible,shown,Round47.opened,Round47.trace,Round47.eraseCall,Round47.replay,
    SRun.erase,SEvent.erase,PVSim.Round23.openedObserver,PVSim.Round23.trace,opened,execute,PVSim.Round23.step,readOne,Provenance.empty,
    eventReads,Repaired.frameAddress,Repaired.completeEntry,Leaf.address]

theorem visible_violator (x : Public) (l : Leaf) : ¬ Visible (hidden x l) l := by
  simp [Visible,hidden,Round47.replay,SRun.erase,SEvent.erase]

theorem owned_satisfier (x : Public) (l : Leaf) :
    Covered [shown x l] l.instanceId l.root (fun _ => (l.position,l.address,l.label)) := by
  intro pos
  exact ⟨0,shown x l,l,by simp,by simp,visible_satisfier x l,rfl,rfl,rfl,rfl,rfl⟩

theorem owned_violator (l : Leaf) :
    ¬ Covered [] l.instanceId l.root (fun _ => (l.position,l.address,l.label)) := by
  intro good
  obtain ⟨k,v,m,lt,_⟩ := good 0
  simp at lt

/-- Outcome is DATA only; none of these core tests asserts terminal acceptance. -/
def testObservation (o : Outcome) (log : List (Bytes × State))
    (origins : List VisitTrace.Origin) (calls : List (Invocation SRun)) : Observation :=
  (log,(o,false),origins,calls)

theorem hidden_read (o : Outcome) (x : Public) (l : Leaf) :
    LeafRead (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
      (hidden x l) 0 .C1 l := by
  refine ⟨l.label,false,false,(l.label,[]),rfl,?_,rfl⟩
  simp [Round50.receivedAt,hidden,Round47.replay,Provenance.empty,
    readOffset]

theorem reuse_satisfier (o : Outcome) (x : Public) (l : Leaf) :
    ReuseAt (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
      { l.instanceId with attempt := l.instanceId.attempt + 1 } l.address := by
  refine ⟨0,hidden x l,0,.C1,l,rfl,hidden_read o x l,?_,rfl,?_⟩
  · intro eq
    have := congrArg CommitmentId.attempt eq
    simp at this
  · intro i lt
    simp [readOffset,hidden,Round47.replay,Provenance.empty] at lt

theorem reuse_violator (o : Outcome) (id : CommitmentId) (address : Bytes) :
    ¬ ReuseAt (testObservation o [] [] []) id address := by
  rintro ⟨k,v,e,t,l,atCall,_⟩
  simp [testObservation] at atCall

/-- The outside read plants a cache entry before the owning read. -/
def planted (x : Public) (l : Leaf) : Invocation SRun :=
  { hidden x l with history :=
      ⟨fun a => if a = l.address then some l.label else none,[(l.address,l.label)],[]⟩ }

theorem outside_satisfier (o : Outcome) (x : Public) (l : Leaf) :
    OutsideAt (testObservation o [(l.address,l.label),(l.address,l.label)]
      [.adversary,.simulator] [planted x l]) (planted x l) l.instanceId .C1 l.address := by
  refine ⟨0,l,0,l.label,?_,rfl,rfl,?_,rfl,rfl,?_⟩
  · refine ⟨l.label,false,false,(l.label,[]),rfl,?_,?_⟩
    · simp [Round50.receivedAt,planted,hidden,Round47.replay]
    · rfl
  · simp [readOffset,planted]
  · intro j lt; omega

theorem outside_violator (o : Outcome) (x : Public) (l : Leaf) :
    ¬ OutsideAt (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
      (hidden x l) l.instanceId .C1 l.address := by
  rintro ⟨e,m,i,a,read,_,_,lt,_,origin,_⟩
  have : i = 0 := by
    by_contra ne
    have : i ≥ 1 := by omega
    simp [testObservation,List.getElem?_cons,this] at origin
  subst i
  simp [testObservation] at origin

/-- A full supplied label and an empty visible history; private saves do not
make the label visible. This tests the exact MissingAt recovery mechanism. -/
theorem supplied_satisfier (label : State) : SuppliedLabel (bytes label) label := by
  exact ⟨0,by simp [bytes_length],by simp [bytes_length]⟩

theorem supplied_violator (label : State) : ¬ SuppliedLabel [] label := by
  rintro ⟨offset,lt,_⟩
  simp at lt

theorem missing_satisfier (o : Outcome) (x : Public) (l : Leaf) :
    MissingAt (testObservation { o with forgery := { o.forgery with stored := bytes l.label } }
      [(l.address,l.label)] [.simulator] [hidden x l])
      (hidden x l) l.instanceId .C1 l.root := by
  refine ⟨0,l,hidden_read _ x l,rfl,rfl,supplied_satisfier l.label,?_⟩
  rintro ⟨k,w,m,_,atCall,visible,_,_⟩
  cases k with
  | zero =>
    simp only [testObservation,List.getElem?_cons_zero,Option.some.injEq] at atCall
    subst w
    simp [Visible,hidden,Round47.replay,SRun.erase,SEvent.erase] at visible
  | succ k => simp [testObservation] at atCall

theorem missing_violator (o : Outcome) (x : Public) (l : Leaf) :
    ¬ MissingAt (testObservation { o with forgery := { o.forgery with stored := [] } }
      [(l.address,l.label)] [.simulator] [hidden x l])
      (hidden x l) l.instanceId .C1 l.root := by
  rintro ⟨event,m,_,_,_,supplied,_⟩
  exact supplied_violator m.label supplied

/-- A complete event-level collision satisfier/violator, on the same view type. -/
theorem collision_satisfier (o : Outcome) (iv : State) :
    Collision iv 1 (testObservation o [([],iv)] [.adversary] []) := by
  change hitsBad _ _ _
  left
  refine ⟨rfl,?_,Or.inl rfl⟩
  exact ⟨∅,by simp,by simp [emptyTable]⟩

theorem collision_violator (o : Outcome) (iv : State) (Q : Nat) :
    ¬ Collision iv Q (testObservation o [] [] []) := by
  exact id

#print axioms missing_satisfier
#print axioms missing_violator
#print axioms visible_satisfier
#print axioms visible_violator
#print axioms owned_satisfier
#print axioms owned_violator
#print axioms hidden_read
#print axioms reuse_satisfier
#print axioms reuse_violator
#print axioms outside_satisfier
#print axioms outside_violator
#print axioms supplied_satisfier
#print axioms supplied_violator
#print axioms collision_satisfier
#print axioms collision_violator
end AspisRR.Round56
end
