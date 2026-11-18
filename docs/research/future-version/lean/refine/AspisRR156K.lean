import AspisRR155Saving

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round156
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Ordinary saves are invisible to InstancePerCall. -/
theorem instance_alone_counterexample (x : Public) (l : Leaf) :
    Round95.InstancePerCall [Round67.observer x l,Round67.observer x l] ∧
    Round71.k [Round67.observer x l,Round67.observer x l] 2 l.instanceId = 2 := by
  constructor
  · intro i j v w id other hi hj ca cb ne
    have member := List.mem_of_getElem? hi
    have same : v = Round67.observer x l := by simpa using member
    subst v
    obtain ⟨e,mem,carried⟩ := ca
    simp only [Round67.observer,Round47.replay,Round67.observerRun,List.mem_cons,
      List.mem_singleton] at mem
    rcases mem with rfl | rfl <;> simp [Round95.eventIds] at carried
  · have saved := (Round67.observer_visible x l).2.2
    have traces : ∀ i ∈ Finset.range 2,
        ∃ root pos label, .save l.instanceId root pos label ∈
          Round71.traceAt [Round67.observer x l,Round67.observer x l] i := by
      intro i hi
      have lt := Finset.mem_range.mp hi
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl <;>
        exact ⟨l.root,l.position,l.label,saved⟩
    have eq : Round71.savingCalls [Round67.observer x l,Round67.observer x l] 2 l.instanceId =
        Finset.range 2 := by
      ext i
      simp only [Round71.savingCalls,Round42.savingCalls,List.length_cons,List.length_nil,
        Nat.min_self,Finset.mem_filter]
      exact ⟨And.left,fun h => ⟨h,traces i h⟩⟩
    simp only [Round71.k,eq,Finset.card_range]

/-- Recover structured ownership from the completion observer. -/
theorem trace_save_carries (v : Invocation SRun) (id : CommitmentId) (root label : State)
    (pos : Nat) (structured : Round68.RunSavesStructured v.call.privateRun)
    (saved : .save id root pos label ∈ Round47.trace v.publicInput v.history v.call) :
    Round95.Carries v.call.privateRun id := by
  let l : Leaf := ⟨id,root,pos,0,[],fun _ => 0,label⟩
  have hit : l.saved ∈ (execute v.publicInput v.history v.call.privateRun.erase).tr := saved
  rcases Round69.events_save v.publicInput ⟨v.history.table,[],[],[],false⟩ _ l hit with h | ⟨m,mem,eq⟩
  · cases h
  obtain ⟨t,save⟩ := Round68.erased_save _ structured m mem
  have metadata : m.instanceId = id := by
    have all : m.instanceId = l.instanceId ∧ m.root = l.root ∧
        m.position = l.position ∧ m.label = l.label := by simpa [Leaf.saved] using eq
    exact all.1
  rw [← metadata]
  exact Round95.saved_carries _ t m save

/-- The additional clause is already required by RR_end's classification. -/
theorem k_le_one (calls : List (Invocation SRun))
    (fresh : Round95.InstancePerCall calls)
    (structured : ∀ v ∈ calls, Round68.RunSavesStructured v.call.privateRun)
    (cut : Nat) (id : CommitmentId) : Round71.k calls cut id ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have si := (Finset.mem_filter.mp hi).2
  have sj := (Finset.mem_filter.mp hj).2
  have ilt : i < calls.length := by
    have b := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have jlt : j < calls.length := by
    have b := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  let v := calls[i]
  let w := calls[j]
  have hv : calls[i]? = some v := List.getElem?_eq_getElem ilt
  have hw : calls[j]? = some w := List.getElem?_eq_getElem jlt
  obtain ⟨r,p,l,sv⟩ := si
  obtain ⟨s,q,m,sw⟩ := sj
  rw [Round71.traceAt,hv] at sv
  rw [Round71.traceAt,hw] at sw
  by_contra different
  exact fresh i j v w id id hv hw
    (trace_save_carries v id r l p (structured v (List.mem_of_getElem? hv)) sv)
    (trace_save_carries w id s m q (structured w (List.mem_of_getElem? hw)) sw)
    different rfl

/-- The correction needs no change to InstancePerCall or RR_end. -/
theorem instance_prefix (calls tail : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (calls ++ tail)) : Round95.InstancePerCall calls := by
  intro i j v w id other hv hw a b ne
  have extend {i : Nat} {v : Invocation SRun} (h : calls[i]? = some v) :
      (calls ++ tail)[i]? = some v := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  exact fresh i j v w id other (extend hv) (extend hw) a b ne

#print axioms instance_alone_counterexample
#print axioms trace_save_carries
#print axioms k_le_one
#print axioms instance_prefix
end AspisRR.Round156
end
