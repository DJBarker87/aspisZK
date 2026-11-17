import AspisRR59AcceptedDefiners

/-! Exact interpretation of the unchanged missing-label event. In particular
its inventory ranges over every historical root of the same instance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round59
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58
attribute [local instance] Classical.propDecidable

def KnownLabel (calls : List (Invocation SRun)) (id : CommitmentId) (label : State) : Prop :=
  ∃ k v l, k < calls.length ∧ calls[k]? = some v ∧ Round56.Visible v l ∧
    l.instanceId = id ∧ l.label = label

/-- Exact same-instance label union at the actual full cut, including repeated
roots/instances. No fixed-root absence is silently strengthened to this. -/
theorem known_label_exact {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (id : CommitmentId) (label : State) :
    KnownLabel (VisitTrace.run H T).2.2.2 id label ↔
      ∃ root, label ∈ labels (scan H T) (scan H T).length id root := by
  constructor
  · rintro ⟨k,v,l,bound,hit,visible,hi,lab⟩
    have available : Round56.Available (VisitTrace.run H T).2.2.2
        (VisitTrace.run H T).2.2.2.length id l.root l.position l.address label :=
      ⟨k,v,l,bound,hit,visible,hi,rfl,rfl,rfl,lab⟩
    obtain ⟨m,mem,_,_,labelEq⟩ :=
      (actual_available H T id l.root l.position l.address label).mpr available
    exact ⟨l.root,Finset.mem_image.mpr ⟨m,mem,labelEq⟩⟩
  · rintro ⟨root,mem⟩
    obtain ⟨l,inUnion,lab⟩ := Finset.mem_image.mp mem
    obtain ⟨k,v,m,bound,hit,visible,hi,_,_,_,labelEq⟩ :=
      (actual_available H T id root l.position l.address label).mp ⟨l,inUnion,rfl,rfl,lab⟩
    exact ⟨k,v,m,bound,hit,visible,hi,labelEq⟩

/-- The exact semantic event on the SAME actual observation: authenticated
owning read, supplied stored-proof label, and absence from ALL same-instance
historical root unions. There is no additional operational/source hypothesis. -/
theorem missing_on_actual (H : Bytes → State) (T : Trace SRun (Outcome × Bool))
    (v : Invocation SRun) (id : CommitmentId) (t : Tree) (root : State) :
    Round56.MissingAt (VisitTrace.run H T) v id t root ↔
      ∃ event l, Round56.LeafRead (VisitTrace.run H T) v event t l ∧
        l.instanceId = id ∧ l.root = root ∧
        Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label ∧
        ∀ historicalRoot, l.label ∉ labels (scan H T) (scan H T).length id historicalRoot := by
  change (∃ event l, Round56.LeafRead (VisitTrace.run H T) v event t l ∧
    l.instanceId = id ∧ l.root = root ∧
    Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label ∧
    ¬ KnownLabel (VisitTrace.run H T).2.2.2 id l.label) ↔ _
  simp only [known_label_exact,not_exists]

#print axioms known_label_exact
#print axioms missing_on_actual
end AspisRR.Round59
end
