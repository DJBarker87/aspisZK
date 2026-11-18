import AspisRR89JointWitness
import AspisRR67DuplicateHonestLeaf

/-! W-INSTANCE-OWNERSHIP, strengthened by the round-94 lead ruling.
One shared durable nonce ledger and an injective nonce-generation attachment
are wallet requirements, not client conformance proved by this module. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round95
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

/-- Every structured occurrence of an instance, not just published roots. -/
def eventIds : SEvent → List CommitmentId
  | .commit _ l _ _ _ _ => [l.instanceId]
  | .buildNode id _ _ _ _ _ _ _ _ _ _ _ => [id]
  | .treeBuilt id _ _ _ _ => [id]
  | .ordinary _ => []

def Carries (r : SRun) (id : CommitmentId) : Prop :=
  ∃ e ∈ r.events, id ∈ eventIds e

/-- Indexed occurrences distinguish even two identical call records. Tree kind
is not the allocator: distinct calls have distinct attempt components. -/
def InstancePerCall (calls : List (Invocation SRun)) : Prop :=
  ∀ (i j : Nat) (v w : Invocation SRun) (id other : CommitmentId), calls[i]? = some v → calls[j]? = some w →
    Carries v.call.privateRun id → Carries w.call.privateRun other →
    i ≠ j → id.attempt ≠ other.attempt

/-- The old universal code clauses AND the new chronological wallet clause.
No classification conclusion or publication fact is stored in this premise. -/
def HonestRunsClassified {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (calls : List (Invocation SRun)) : Prop :=
  Round89.HonestRunsClassified code ∧ InstancePerCall calls

theorem saved_carries (r : SRun) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) : Carries r l.instanceId := by
  obtain ⟨v,p,c,o,mem⟩ := saved
  exact ⟨.commit t l v p c o,mem,by simp [eventIds]⟩

theorem same_instance_vacuous (calls : List (Invocation SRun))
    (fresh : InstancePerCall calls) (i j : Nat) (v w : Invocation SRun)
    (id other : CommitmentId) (hv : calls[i]? = some v) (hw : calls[j]? = some w)
    (a : Carries v.call.privateRun id) (b : Carries w.call.privateRun other)
    (distinct : i ≠ j) (same : id = other) : False :=
  fresh i j v w id other hv hw a b distinct (congrArg CommitmentId.attempt same)

theorem singleton_satisfier (v : Invocation SRun) : InstancePerCall [v] := by
  intro i j a b id other hi hj ca cb different
  have zi : i = 0 := by cases i <;> simp_all
  have zj : j = 0 := by cases j <;> simp_all
  exact False.elim (different (zi.trans zj.symm))

theorem repeated_call_violator (x : Public) (l : Leaf) :
    ¬ InstancePerCall [Round56.hidden x l,Round56.hidden x l] := by
  intro good
  have carries := saved_carries (Round56.hidden x l).call.privateRun .C1 l
    ⟨l.label,false,false,(l.label,[]),by simp [Round56.hidden,Round47.replay]⟩
  exact good 0 1 _ _ l.instanceId l.instanceId rfl rfl carries carries (by omega) rfl

/-- The whole conjunction has ONE production-height positive witness: the
same universally classified code, same oracle, real build, structured saves,
transcript, openings, exact replay and off-Coll as round89. The new occurrence
clause is checked on that actual one-call inventory, not separately chosen data.
This does not claim that repeatedly running the constant-base code is fresh. -/
theorem source_height_joint (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
    Round89.JointWitness base 18 x iv ∧
    ∃ H : Bytes → State,
      let call := (eval H (Round89.jointCode base 18 () x Provenance.empty.history)).2
      HonestRunsClassified (Round89.jointCode base 18)
        [⟨x,Provenance.empty.history,call,[]⟩] ∧
      call.log = (eval H (Round89.jointCode base 18 () x Provenance.empty.history)).1 ∧
      ¬ BinCombinedMerkleCollision.Coll iv (Round89.cellCount 18+75)
        (eval H (Round89.jointCode base 18 () x Provenance.empty.history)) := by
  have witness := Round89.source_height_joint base x pub iv
  refine ⟨witness,?_⟩
  obtain ⟨H,replay,length,sl,sm,unequal,saveL,saveM,marker,openL,openM,off⟩ := witness.2
  exact ⟨H,⟨witness.1,singleton_satisfier _⟩,replay,off⟩

#print axioms saved_carries
#print axioms same_instance_vacuous
#print axioms singleton_satisfier
#print axioms repeated_call_violator
#print axioms source_height_joint
end AspisRR.Round95
end
