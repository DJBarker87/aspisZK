import AspisRR56EventDiagnostics

/-! Authorized conservative revision. Round56 definitions are preserved.
No mass law or source conformance is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round80
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortBatchDraft OraclePortCompactDraft
open OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRR.VisitTrace Round56

/-- Sampler work is charged alongside adversary work, per the lead ruling. -/
def NonHonest (origin : VisitTrace.Origin) : Prop :=
  origin = .adversary ∨ origin = .sampler

/-- Same owning salted leaf, strict chronology and first definition as Round56.
ONLY the origin condition is widened. -/
def OutsideAt2 (z : Observation) (v : Invocation SRun) (id : CommitmentId)
    (t : Tree) (address : Bytes) : Prop :=
  ∃ event l i answer, LeafRead z v event t l ∧ l.instanceId = id ∧
    l.address = address ∧ i < readOffset v event ∧
    z.1[i]? = some (address,answer) ∧
    (z.2.2.1[i]? = some .adversary ∨ z.2.2.1[i]? = some .sampler) ∧
    ∀ j, j < i → ∀ av, z.1[j]? = some av → av.1 ≠ address

/-- The outer candidate and accepted-opening restrictions are UNCHANGED. -/
def Outside2 (D : LiteralByteProtocol.Decoder) (z : Observation) : Prop :=
  Semantic D z (fun p _ kind v id t =>
    ∃ pos, pos < 22 ∧ OutsideAt2 z v id t (leaf p kind pos))

/-- Read-count parameter only; not an established epsilonOutside formula. -/
def outsideReadCount (Q_H Q_S : Nat) : Nat := Q_H + Q_S

theorem outsideAt_widen (z : Observation) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree) (address : Bytes)
    (old : OutsideAt z v id t address) : OutsideAt2 z v id t address := by
  obtain ⟨event,l,i,answer,read,instanceEq,addressEq,earlier,atRead,origin,first⟩ := old
  exact ⟨event,l,i,answer,read,instanceEq,addressEq,earlier,atRead,Or.inl origin,first⟩

theorem outside_widen (D : LiteralByteProtocol.Decoder) (z : Observation)
    (old : Outside D z) : Outside2 D z := by
  obtain ⟨p,q,kind,k,v,id,t,candidate,built,pos,bound,atLeaf⟩ := old
  exact ⟨p,q,kind,k,v,id,t,candidate,built,pos,bound,
    outsideAt_widen z v id t _ atLeaf⟩

/-- Strictness guard on the same planted salted-leaf receipt. -/
theorem sampler_strict_widening (o : Outcome) (x : Public) (l : Leaf) :
    let z := testObservation o [(l.address,l.label),(l.address,l.label)]
      [.sampler,.simulator] [planted x l]
    OutsideAt2 z (planted x l) l.instanceId .C1 l.address ∧
      ¬ OutsideAt z (planted x l) l.instanceId .C1 l.address := by
  intro z
  constructor
  · refine ⟨0,l,0,l.label,?_,rfl,rfl,?_,rfl,Or.inr rfl,?_⟩
    · refine ⟨l.label,false,false,(l.label,[]),rfl,?_,rfl⟩
      simp [Round50.receivedAt,planted,Round56.hidden,Round47.replay]
    · simp [readOffset,planted]
    · intro j lt; omega
  · rintro ⟨event,m,i,answer,read,instanceEq,addressEq,earlier,atRead,origin,first⟩
    cases i with
    | zero => simp [z,testObservation] at origin
    | succ i =>
      cases i with
      | zero => simp [z,testObservation] at origin
      | succ i => simp [z,testObservation] at origin

theorem outsideAt2_violator (o : Outcome) (x : Public) (l : Leaf) :
    ¬ OutsideAt2 (testObservation o [(l.address,l.label)] [.simulator] [hidden x l])
      (hidden x l) l.instanceId .C1 l.address := by
  rintro ⟨event,m,i,answer,read,instanceEq,addressEq,earlier,atRead,origin,first⟩
  cases i with
  | zero => simp [testObservation] at origin
  | succ i => simp [testObservation] at origin

#print axioms outsideAt_widen
#print axioms outside_widen
#print axioms sampler_strict_widening
#print axioms outsideAt2_violator
end AspisRR.Round80
end
