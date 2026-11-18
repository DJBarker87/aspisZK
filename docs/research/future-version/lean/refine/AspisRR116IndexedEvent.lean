import AspisRR116IndexedScanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Boolean observer of exactly the same selected cut and suffix event. -/
def cutTest (iv : State) (Q : Nat) (f : Round72.QueryCut)
    (suffix : List (Bytes × State)) : Bool :=
  match Round110.selector (Round105.prefixOfCut f) with
  | none => false
  | some s => decide (EarliestEligible (Round105.prefixOfCut f) s ∧
      Round115.OriginGate f.origin ∧
      Round102.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
        (Round113.selectedAbsorb (Round105.prefixOfCut f) s)
        (Round102.RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val))) (suffix,()))

theorem scanAt_eval {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat) (log : List (Bytes × State))
    (calls : List (Invocation SRun)) :
    (eval H (scanAt iv Q j T log (calls.map Round57.invocationData))).2 =
      match (Round72.cuts H T log calls)[j]? with
      | none => false
      | some f => cutTest iv Q f ((run H T).1.drop j) := by
  induction T generalizing j log calls with
  | done o => simp only [scanAt,eval,Round72.cuts,List.getElem?_nil]
  | visit x h call next ih =>
    simpa only [scanAt,Round72.cuts,run,List.map_append,List.map_cons,List.map_nil,
      Round57.invocationData] using ih j log (calls ++ [⟨x,h,call,(run H next).1⟩])
  | ask origin a next ih =>
    cases j with
    | succ j =>
      simpa only [scanAt,eval,Round72.cuts,List.getElem?_cons_succ,run,List.drop_succ_cons]
        using ih (H a) j (log ++ [(a,H a)]) calls
    | zero =>
      let f : Round72.QueryCut := ⟨origin,a,H a,log,calls⟩
      change (eval H (scanAt iv Q 0 (.ask origin a next) log
        (calls.map Round57.invocationData))).2 = cutTest iv Q f ((run H (.ask origin a next)).1)
      cases selected : Round110.selector (Round105.prefixOfCut f) with
      | none =>
        simp only [scanAt,show Round110.selector ⟨origin,a,log,calls.map Round57.invocationData⟩ = none from selected,
          eval,cutTest,selected]
      | some s =>
        simp only [scanAt,show Round110.selector ⟨origin,a,log,calls.map Round57.invocationData⟩ = some s from selected,
          eval_bind,Round104.materialize_eval,eval,cutTest,selected]
        rw [prefixOpened_cut]
        rfl

/-- No event or game premise: the stopped observer recognizes E_j exactly,
for every oracle and every chronological index, including absent indices. -/
theorem scanAt_iff (H : Bytes → State) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) :
    (eval H (scanAt iv Q j T [] [])).2 = true ↔ E_j iv Q H T j := by
  rw [show (eval H (scanAt iv Q j T [] [])).2 =
    (match (Round72.cuts H T [] [])[j]? with
      | none => false
      | some f => cutTest iv Q f ((run H T).1.drop j)) from scanAt_eval H iv Q T j [] []]
  cases atCut : (Round72.cuts H T [] [])[j]? with
  | none =>
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨f,s,hit,_⟩
    rw [atCut] at hit
    contradiction
  | some f =>
    have len : f.beforeLog.length = j := by
      simpa only [List.length_nil,Nat.zero_add] using (Round73.indexed_cut H T [] [] j f atCut).1
    unfold cutTest
    cases chosen : Round110.selector (Round105.prefixOfCut f) with
    | none =>
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨g,s,hit,_,selected,_⟩
      have eq : g = f := Option.some.inj (hit.symm.trans atCut)
      subst g
      rw [chosen] at selected
      contradiction
    | some s =>
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨earliest,origin,event⟩
        exact ⟨f,s,atCut,len,chosen,earliest,origin,event⟩
      · rintro ⟨g,t,hit,_,selected,earliest,origin,event⟩
        have eq : g = f := Option.some.inj (hit.symm.trans atCut)
        subst g
        have st : t = s := Option.some.inj (selected.symm.trans chosen)
        subst t
        exact ⟨earliest,origin,event⟩

#print axioms scanAt_eval
#print axioms scanAt_iff
end AspisRR.Round116
end
