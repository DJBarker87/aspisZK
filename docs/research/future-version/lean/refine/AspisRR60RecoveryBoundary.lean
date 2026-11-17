import AspisRR60SemanticTransport

/-! Counterexamples to inferring public information or literal stored-label
recovery from a first-definer case alone. These are not accepted forgeries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round60
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59
attribute [local instance] Classical.propDecidable

/-- A complete private one-leaf tree, with the original replay and observer. -/
def privateSingle (x : Public) (l : Leaf) : Invocation SRun :=
  ⟨x,Provenance.empty.history,
    Round47.replay x Provenance.empty.history (Round50.completedSingle .C1 l),[]⟩

def singleObservation (o : Outcome) (x : Public) (l : Leaf) : Round56.Observation :=
  Round56.testObservation { o with forgery := { o.forgery with stored := [] } }
    [(l.address,l.label)] [.simulator] [privateSingle x l]

/-- Root/position are normalized as DATA. A completed valid private build,
actual owning read and same-instance first definition still do not imply
visibility or a literal label window in arbitrary final stored bytes. -/
theorem same_instance_boundary (o : Outcome) (x : Public) (input : Leaf) :
    let l : Leaf := { input with root := input.label, position := 0 }
    let z := singleObservation o x l
    let es := [Cell.call x Provenance.empty.history (privateSingle x l).call]
    Round50.WellFormedTree x Provenance.empty.history (privateSingle x l).call.privateRun ∧
    (Round50.TreeBuild.leaf 0 l).valid x Provenance.empty.history
      (privateSingle x l).call.privateRun l.instanceId .C1 l.root 0 ∧
    Round56.LeafRead z (privateSingle x l) 0 .C1 l ∧
    FirstAt (drive x 0 Provenance.empty es).ledger l.address
      ⟨l.address,l.label,.owned 0 0 ⟨l.instanceId,.C1,l.position⟩⟩ ∧
    LeafDefinition es ⟨l.address,l.label,.owned 0 0 ⟨l.instanceId,.C1,l.position⟩⟩ l.instanceId ∧
    ¬ KnownLabel z.2.2.2 l.instanceId l.label ∧
    ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label := by
  intro l z es
  refine ⟨Round50.completed_single_wellformed x .C1 l rfl rfl,
    Round50.completed_single_valid x .C1 l rfl rfl,?_,?_,?_,?_,no_empty_recovery l.label⟩
  · refine ⟨l.label,false,false,(l.label,[]),rfl,rfl,?_⟩
    rfl
  · exact ⟨[],[],rfl,rfl,by simp⟩
  · refine ⟨[],[],x,Provenance.empty.history,(privateSingle x l).call,[],
      [.treeBuilt l.instanceId .C1 0 0 l.root],.C1,l,l.label,false,false,(l.label,[]),
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨k,v,m,_,hit,visible,_,_⟩
    have sameInvocation : v = privateSingle x l := by
      cases k with
      | zero => simpa only [z,singleObservation,Round56.testObservation,List.getElem?_cons_zero,Option.some.injEq] using hit.symm
      | succ k => simp [z,singleObservation,Round56.testObservation] at hit
    subst v
    have opening := visible.1
    simp [privateSingle,Round47.replay,Round50.completedSingle,SRun.erase,SEvent.erase] at opening

/-- The ordinary leaf-query arm also retains a private owning read. The first
query's classification does not entail either public information or recovery.
No tree-completion or accepted-execution claim is made for this diagnostic. -/
def ordinaryLeaf (x : Public) (l : Leaf) : Invocation SRun :=
  let r : SRun := ⟨[],[
    .ordinary (.query (.leaf l.tag l.payload l.salt) l.label false false (l.label,[])),
    .commit .C1 l l.label false false (l.label,[])],none⟩
  ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history r,[]⟩

theorem ordinary_boundary (o : Outcome) (x : Public) (l : Leaf) :
    let v := ordinaryLeaf x l
    let z := Round56.testObservation { o with forgery := { o.forgery with stored := [] } }
      [(l.address,l.label),(l.address,l.label)] [.simulator,.simulator] [v]
    let es := [Cell.call x Provenance.empty.history v.call]
    Round56.LeafRead z v 1 .C1 l ∧
    FirstAt (drive x 0 Provenance.empty es).ledger l.address
      ⟨l.address,l.label,.ordinary 0 0⟩ ∧
    OrdinaryDefinition es ⟨l.address,l.label,.ordinary 0 0⟩ ∧
    ¬ KnownLabel z.2.2.2 l.instanceId l.label ∧
    ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label := by
  intro v z es
  refine ⟨?_,?_,?_,?_,no_empty_recovery l.label⟩
  · refine ⟨l.label,false,false,(l.label,[]),rfl,?_,?_⟩
    · simp [Round50.receivedAt,v,ordinaryLeaf,Round47.replay,SEvent.erase,
        PVSim.Round23.step,eventReads,readOne,Provenance.empty,frameAddress,Leaf.address,AspisRR.Repaired.completeEntry]
    · rfl
  · exact ⟨[],[⟨l.address,l.label,.owned 0 1 ⟨l.instanceId,.C1,l.position⟩⟩],rfl,rfl,by simp⟩
  · refine ⟨[],[],x,Provenance.empty.history,v.call,[],
      .query (.leaf l.tag l.payload l.salt) l.label false false (l.label,[]),
      [.commit .C1 l l.label false false (l.label,[])],rfl,rfl,?_,rfl⟩
    simp [eventOrigin,eventLedger,SEvent.erase,eventReads,frameAddress,Leaf.address]
  · rintro ⟨k,w,m,_,hit,visible,_,_⟩
    have sameInvocation : w = v := by
      cases k with
      | zero => simpa only [z,Round56.testObservation,List.getElem?_cons_zero,Option.some.injEq] using hit.symm
      | succ k => simp [z,Round56.testObservation] at hit
    subst w
    have opening := visible.1
    simp [v,ordinaryLeaf,Round47.replay,SRun.erase,SEvent.erase] at opening

#print axioms same_instance_boundary
#print axioms ordinary_boundary
end AspisRR.Round60
end
