import AspisRR327Residual

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round327
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

theorem step_save (node : NodeAddress) (x : Public) (s : Acc) (e : Event) (l : Leaf) :
    l.saved ∈ (Round320.eventStep node x s e).tr →
      l.saved ∈ s.tr ∨ ∃ m, e = .save m ∧ m.saved = l.saved := by
  cases e with
  | save m =>
    simp only [Round320.eventStep node,List.mem_append,List.mem_singleton]
    intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨m,rfl,h.symm⟩
  | opening m =>
    cases hit : s.table m.address with
    | none => simp [Round320.eventStep node,hit,readOne,Leaf.saved,Leaf.install]
    | some v => simp [Round320.eventStep node,hit,Round69.read_save]
  | «prefix» a d b =>
    intro h
    exact Or.inl ((Round69.reads_save _ _ l).mp h)
  | query f v p c o =>
    intro h
    exact Or.inl ((Round69.reads_save _ _ l).mp h)

theorem events_save (node : NodeAddress) (x : Public) (s : Acc) (es : List Event) (l : Leaf)
    (hit : l.saved ∈ (es.foldl (Round320.eventStep node x) s).tr) :
    l.saved ∈ s.tr ∨ ∃ m, .save m ∈ es ∧ m.saved = l.saved := by
  induction es generalizing s with
  | nil => exact Or.inl hit
  | cons e es ih =>
    rcases ih _ hit with prior | ⟨m,mem,eq⟩
    · rcases step_save node x s e l prior with prior | ⟨m,eq,hm⟩
      · exact Or.inl prior
      · exact Or.inr ⟨m,by simp [eq],hm⟩
    · exact Or.inr ⟨m,List.mem_cons_of_mem _ mem,eq⟩

/-- Visible metadata has a genuine structured saving leaf, but its address
need not equal the opening annotation. Only saved metadata is transported. -/
theorem visible_save (node : NodeAddress) (v : Invocation SRun) (l : Leaf)
    (structured : Round68.RunSavesStructured v.call.privateRun)
    (visible : Semantics.Visible node v l) :
    ∃ t m, Round49.Saved v.call.privateRun t m ∧
      m.instanceId = l.instanceId ∧ m.position = l.position ∧ m.label = l.label := by
  have hit := visible.2.2
  change l.saved ∈ (Round320.rawExecute node v.publicInput v.history v.call.privateRun).tr at hit
  rcases events_save node v.publicInput ⟨v.history.table,[],[],[],false⟩ _ l hit with h | ⟨m,mem,eq⟩
  · cases h
  obtain ⟨t,saved⟩ := Round68.erased_save _ structured m mem
  have metadata : m.instanceId = l.instanceId ∧ m.root = l.root ∧
      m.position = l.position ∧ m.label = l.label := by
    simpa [Leaf.saved] using eq
  exact ⟨t,m,saved,metadata.1,metadata.2.2.1,metadata.2.2.2⟩

/-- Every structured saving leaf is logged with its own label in the selected
node interpreter. -/
theorem saved_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (wf : Round321.WellFormedTree node x h r) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) : (l.address,l.label) ∈ Round321.sharedLog node x h r := by
  obtain ⟨n,b,done,_,valid,_,_,members⟩ := wf.1 t l saved
  obtain ⟨fallback,pole,commit,origin,mem⟩ := saved
  obtain ⟨event,atEvent⟩ := List.mem_iff_getElem?.mp mem
  have leafMem : (event,l) ∈ b.leaves := (members event l).mp
    ⟨fallback,pole,commit,origin,atEvent,rfl⟩
  obtain ⟨_,_,v,p,c,o,hit,received⟩ :=
    Round321.covered_leaf_receipt node x h r l.instanceId t l.root b 0 event l valid leafMem
  have logged := Round321.commit_logged node x h r event t l v p c o hit
  rw [received] at logged
  exact logged

#print axioms step_save
#print axioms events_save
#print axioms visible_save
#print axioms saved_logged
end AspisRR.Round327
end
