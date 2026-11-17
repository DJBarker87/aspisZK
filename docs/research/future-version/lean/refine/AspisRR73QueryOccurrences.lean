import AspisRR72PriorCutAudit

/-! Indexed attachment of every actual read occurrence. This does not select
an instance from a challenge address or move terminal coverage to a prior cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round73
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4
variable {O : Type}
attribute [local instance] Classical.propDecidable

/-- Index, rather than address membership, preserves repeated/cache reads. -/
theorem indexed_cut (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H T log calls)[i]? = some f) :
    f.beforeLog.length = log.length + i ∧ f.answer = H f.address ∧
      (VisitTrace.run H T).1[i]? = some (f.address,f.answer) ∧
      (VisitTrace.run H T).2.2.1[i]? = some f.origin := by
  induction T generalizing log calls i with
  | done o => simp [Round72.cuts] at atCut
  | ask origin a next ih =>
    cases i with
    | zero =>
      have eq : f = ⟨origin,a,H a,log,calls⟩ := by
        simpa [Round72.cuts] using atCut.symm
      subst f
      simp [VisitTrace.run]
    | succ i =>
      have tail : (Round72.cuts H (next (H a)) (log ++ [(a,H a)]) calls)[i]? = some f := by
        simpa only [Round72.cuts,List.getElem?_cons_succ] using atCut
      obtain ⟨len,ans,read,source⟩ := ih (H a) _ calls i tail
      exact ⟨by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len,
        ans,read,source⟩
  | visit x h c next ih =>
    change (Round72.cuts H next log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]))[i]? = some f at atCut
    exact ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]) i atCut

/-- Every log index has its own strict pre-answer cut, for ALL origins. -/
theorem read_attachment (H : Bytes → State) (T : Trace SRun O)
    (i : Nat) (a : Bytes) (v : State)
    (read : (VisitTrace.run H T).1[i]? = some (a,v)) :
    ∃ f, (Round72.cuts H T [] [])[i]? = some f ∧
      f.address = a ∧ f.answer = v ∧ f.beforeLog.length = i ∧
      (VisitTrace.run H T).2.2.1[i]? = some f.origin ∧
      (∃ suffix, (VisitTrace.run H T).1 = f.beforeLog ++ (a,v) :: suffix) ∧
      (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  have mapped := congrArg (fun xs : List (Bytes × State) => xs[i]?)
    (Round72.cuts_log H T [] [])
  rw [List.getElem?_map,read] at mapped
  cases eq : (Round72.cuts H T [] [])[i]? with
  | none => simp [eq] at mapped
  | some f =>
    have pair : (f.address,f.answer) = (a,v) := by simpa [eq] using mapped
    have info := indexed_cut H T [] [] i f eq
    have member := List.mem_of_getElem? eq
    have pref := Round72.cut_prefix H T [] [] f member
    exact ⟨f,rfl,congrArg Prod.fst pair,congrArg Prod.snd pair,
      by simpa using info.1,info.2.2.2,
      by simpa [pair] using pref.1,by simpa using pref.2⟩

/-- Exact carrier-shaped prior inventory. Root here retains the historical
instance AND accepted kind; choosing it before the draw is still required. -/
def opened (f : Round72.QueryCut) (root : CommitmentId × Nat) : Finset Round70.Raw :=
  Round70.pullback root.2
    (Round69.openedPositions f.beforeCalls f.beforeCalls.length root.1)

theorem opened_cap (H : Bytes → State) (T : Trace SRun O)
    (i : Nat) (f : Round72.QueryCut)
    (atCut : (Round72.cuts H T [] [])[i]? = some f)
    (budget : ∀ v ∈ (VisitTrace.run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
    (root : CommitmentId × Nat) :
    (opened f root).card ≤ 264 * Round71.k f.beforeCalls f.beforeCalls.length root.1 :=
  Round72.prior_cap H T f (List.mem_of_getElem? atCut) budget root.1 root.2

#print axioms indexed_cut
#print axioms read_attachment
#print axioms opened_cap
end AspisRR.Round73
end
