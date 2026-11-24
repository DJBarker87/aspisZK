import AspisRRSalt88Occurrence

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt88
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.RoundSalt85

/-- A prefix decomposition selects the entry at the prefix length. -/
theorem lookup_decomposition {α : Type} (xs pre post : List α) (x : α)
    (eq : xs = pre ++ x :: post) : xs[pre.length]? = some x := by
  subst xs
  simp

attribute [local irreducible] RoundSalt82.visitStages stageLists stageEntry stageState appendShifted

/-- Same-identifier commit and marker occurrences have one stage offset. -/
theorem visit_commit_marker_offset {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ pre stage post,
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      let before := appendShifted [] pre
      before.length ≤ j ∧ before.length ≤ done ∧
      (stage.map (shiftEvent before.length))[j - before.length]? = some (.commit t l value p c o) ∧
      (stage.map (shiftEvent before.length))[done - before.length]? =
        some (.treeBuilt l.instanceId family height rootEvent root) := by
  have h1 : (appendShifted [] (RoundSalt82.visitStages D tape K v))[j]? = some (.commit t l value p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hc
  have h2 : (appendShifted [] (RoundSalt82.visitStages D tape K v))[done]? = some (.treeBuilt l.instanceId family height rootEvent root) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hm
  obtain ⟨pre,a,post,ea,la,ua,ca⟩ := indexed_occurrence [] _ j _ (by simp) h1
  obtain ⟨pre',b,post',eb,lb,ub,mb⟩ := indexed_occurrence [] _ done _ (by simp) h2
  have ha := lookup_decomposition _ pre post a ea
  have hb := lookup_decomposition _ pre' post' b eb
  have ia : pre.length < 3 * nAttempts D tape v.history := by
    have h : pre.length < (RoundSalt82.visitStages D tape K v).length := by rw [ea]; simp
    simpa [RoundSalt82.visitStages, RoundSalt86.stageLists_length] using h
  have ib : pre'.length < 3 * nAttempts D tape v.history := by
    have h : pre'.length < (RoundSalt82.visitStages D tape K v).length := by rw [eb]; simp
    simpa [RoundSalt82.visitStages, RoundSalt86.stageLists_length] using h
  have eqA := stageLists_lookup D tape v.history K 18 pre.length _ ⟨0,0,0,[]⟩ ia
  have eqB := stageLists_lookup D tape v.history K 18 pre'.length _ ⟨0,0,0,[]⟩ ib
  unfold RoundSalt82.visitStages at ha hb
  rw [ha] at eqA
  rw [hb] at eqB
  have ae := Option.some.inj eqA
  have be := Option.some.inj eqB
  have ca' := RoundSalt87.unshift_commit a (appendShifted [] pre).length t l value p c o (List.mem_of_getElem? ca)
  obtain ⟨e, mb'⟩ := RoundSalt87.unshift_marker b (appendShifted [] pre').length l.instanceId family height rootEvent root (List.mem_of_getElem? mb)
  rw [ae] at ca'
  rw [be] at mb'
  have pos := RoundSalt86.commit_marker_stage_unique D tape v.history K 18 pre.length pre'.length ⟨0,0,0,[]⟩ t l value p c o family height e root ca' mb'
  have preeq : pre = pre' := by
    have h := congrArg (List.take pre.length) (ea.symm.trans eb)
    simpa [← pos] using h
  subst pre'
  have ab : a = b := ae.trans be.symm
  rw [← ab] at mb
  exact ⟨pre,a,post,ea,la,lb,ca,mb⟩

#print axioms lookup_decomposition
#print axioms visit_commit_marker_offset
end AspisRR.RoundSalt88
end
