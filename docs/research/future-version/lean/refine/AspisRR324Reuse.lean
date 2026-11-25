import AspisRR324Boundary

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round324
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- The prefix before a specified submission index is unique. -/
theorem submission_prefix_unique (pre post pre' post' : List KBlk)
    (L V L' V' : List (Bytes × State)) (inp inp' : Input) (ok ok' : Bool)
    (he : pre ++ KBlk.sub L inp ok V :: post = pre' ++ KBlk.sub L' inp' ok' V' :: post')
    (hi : (pre.filter KBlk.isSub).length = (pre'.filter KBlk.isSub).length) :
    pre = pre' ∧ inp = inp' := by
  induction pre generalizing pre' with
  | nil =>
      cases pre' with
      | nil =>
          simp only [List.nil_append,List.cons.injEq,KBlk.sub.injEq] at he
          exact ⟨rfl,he.1.2.1⟩
      | cons b rest =>
          simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
          have hb := he.1
          subst b
          simp only [List.filter_nil,List.length_nil,fs_sub,List.length_cons] at hi
          omega
  | cons b pre ih =>
      cases pre' with
      | nil =>
          simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
          have hb := he.1
          subst b
          simp only [List.filter_nil,List.length_nil,fs_sub,List.length_cons] at hi
          omega
      | cons b' rest =>
          simp only [List.cons_append,List.cons.injEq] at he
          obtain ⟨rfl,he⟩ := he
          have hi' : (pre.filter KBlk.isSub).length = (rest.filter KBlk.isSub).length := by
            cases b <;> simp only [fs_adv,fs_call,fs_sub,List.length_cons] at hi <;> omega
          obtain ⟨hp,hp'⟩ := ih rest he hi'
          exact ⟨congrArg (List.cons b) hp,hp'⟩

/-- Reuse depends only on the selected input and the preceding actual visits. -/
def reused (roots : DrawsObserver SRun) (visits : List (Invocation SRun)) (inp : Input) : Prop :=
  ∃ p, AspisOneTx.parseSummed inp.stored = some p ∧
    ∃ kind < 3, ∃ w ∈ visits,
      OraclePortBatchDraft.committedRoot p kind ∈ (roots w.publicInput w.history w.call).roots

/-- Exact non-reuse transport for the retained selectedFreshScore observable. -/
theorem reusedK_selected (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    Round243.ReusedK (pre ++ KBlk.sub L inp ok V :: post) (pre.filter KBlk.isSub).length ↔
      reused Round47.drawn (pre.flatMap KBlk.vis) inp := by
  constructor
  · rintro ⟨pre',post',L',V',inp',ok',he,hi,hr⟩
    obtain ⟨hp,hinp⟩ := submission_prefix_unique pre post pre' post' L V L' V' inp inp' ok ok'
      he hi.symm
    subst pre'; subst inp'
    exact hr
  · intro hr
    exact ⟨pre,post,L,V,inp,ok,rfl,rfl,hr⟩

/-- Failure and non-reuse at an entry; the extractor and observer are explicit parameters. -/
def freshEntry {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (visits : List (Invocation SRun))
    (r : RunView) (coins : Coins) : Prop := fails r coins ∧ ¬ reused roots visits r.2.1

/-- The raw extractor failure appearing in the unchanged round-281 score. -/
def rawFails (r : RunView) (coins : HonestIdeal.Coins) : Prop :=
  (view r).2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract (view r) coins = none

/-- On an exact prefix the old score is exactly the entry event, including non-reuse. -/
theorem selectedFresh_iff_entry (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (coins : HonestIdeal.Coins) :
    Round281.selectedFresh pre (KBlk.sub L inp ok V) coins ↔
      freshEntry Round47.drawn rawFails (pre.flatMap KBlk.vis)
        (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) coins := by
  rw [Round306.selectedFresh_entry]
  simp only [freshEntry,rawFails,reusedK_selected,and_assoc]

#print axioms submission_prefix_unique
#print axioms reusedK_selected
#print axioms selectedFresh_iff_entry
end AspisRR.Round324
end
