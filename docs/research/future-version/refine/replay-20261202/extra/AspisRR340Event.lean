import AspisRR340Scanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round340
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round320 AspisRR.Round325
attribute [local instance] Classical.propDecidable


/-- Node-parametric chronological event on any trace, in particular OutcomeK campaigns. -/
def E_j {O : Type} (node : NodeAddress) (iv : State) (Q : Nat) (H : Bytes → State)
    (T : Trace SRun O) (j : Nat) : Prop :=
  ∃ (f : Round72.QueryCut) (s : Selection), (Round72.cuts H T [] [])[j]? = some f ∧
    selector node (Round105.prefixOfCut f) = some s ∧
    Round116.CachedScanner.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
      s.absorb (Round102.RawScannerInside (inventory (Round105.prefixOfCut f) s))
      ((run H T).1.drop j,())

def cutTest (node : NodeAddress) (iv : State) (Q : Nat) (f : Round72.QueryCut)
    (suffix : List (Bytes × State)) : Bool :=
  match selector node (Round105.prefixOfCut f) with
  | none => false
  | some s => decide (Round116.CachedScanner.ChainScannerEvent iv Q f.beforeLog
      (Round113.prefixTable f.beforeLog) s.absorb
      (Round102.RawScannerInside (inventory (Round105.prefixOfCut f) s)) (suffix,()))

theorem scanAt_eval {O : Type} (H : Bytes → State) (node : NodeAddress) (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat) (log : List (Bytes × State))
    (calls : List (Invocation SRun)) :
    (eval H (scanAt node iv Q j T log (calls.map Round57.invocationData))).2 =
      match (Round72.cuts H T log calls)[j]? with
      | none => false
      | some f => cutTest node iv Q f ((run H T).1.drop j) := by
  induction T generalizing j log calls with
  | done o => simp only [scanAt,eval,Round72.cuts,List.getElem?_nil]
  | visit x h call next ih =>
    have eq := ih j log (calls ++ [⟨x,h,call,(run H next).1⟩])
    rw [List.map_append] at eq
    exact eq
  | ask origin a next ih =>
    cases j with
    | succ j =>
      simpa only [scanAt,eval,Round72.cuts,List.getElem?_cons_succ,run,List.drop_succ_cons]
        using ih (H a) j (log ++ [(a,H a)]) calls
    | zero =>
      let f : Round72.QueryCut := ⟨origin,a,H a,log,calls⟩
      change (eval H (scanAt node iv Q 0 (.ask origin a next) log
        (calls.map Round57.invocationData))).2 = cutTest node iv Q f ((run H (.ask origin a next)).1)
      cases selected : selector node (Round105.prefixOfCut f) with
      | none =>
        simp only [scanAt,show selector node ⟨origin,a,log,calls.map Round57.invocationData⟩ = none from selected,
          eval,cutTest,selected]
      | some s =>
        simp only [scanAt,show selector node ⟨origin,a,log,calls.map Round57.invocationData⟩ = some s from selected,
          eval_bind,Round104.materialize_eval,eval,cutTest,selected]
        rfl


theorem scanAt_iff {O : Type} (node : NodeAddress) (H : Bytes → State) (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat) :
    (eval H (scanAt node iv Q j T [] [])).2 = true ↔ E_j node iv Q H T j := by
  rw [show (eval H (scanAt node iv Q j T [] [])).2 =
    (match (Round72.cuts H T [] [])[j]? with
      | none => false
      | some f => cutTest node iv Q f ((run H T).1.drop j)) from
        scanAt_eval H node iv Q T j [] []]
  cases atCut : (Round72.cuts H T [] [])[j]? with
  | none =>
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨f,s,hit,_⟩
    rw [atCut] at hit
    contradiction
  | some f =>
    unfold cutTest
    cases chosen : selector node (Round105.prefixOfCut f) with
    | none =>
      simp only [chosen,Bool.false_eq_true,false_iff]
      rintro ⟨g,s,hit,selected,_⟩
      have eq : g = f := Option.some.inj (hit.symm.trans atCut)
      subst g
      rw [chosen] at selected
      contradiction
    | some s =>
      simp only [chosen]
      rw [decide_eq_true_eq]
      constructor
      · intro event
        exact ⟨f,s,atCut,chosen,event⟩
      · rintro ⟨g,t,hit,selected,event⟩
        have eq : g = f := Option.some.inj (hit.symm.trans atCut)
        subst g
        have st : t = s := Option.some.inj (selected.symm.trans chosen)
        subst t
        exact event

theorem scanAt_agrees {O : Type} (H J : Bytes → State) (node : NodeAddress) (iv : State) (Q : Nat)
    (T : Trace SRun O) (agree : ∀ av ∈ (run H T).1, J av.1 = av.2)
    (j : Nat) (log : List (Bytes × State)) (past : Round96.Past) :
    (eval J (scanAt node iv Q j T log past)).2 = (eval H (scanAt node iv Q j T log past)).2 := by
  induction T generalizing j log past with
  | done o => rfl
  | visit x h call next ih => exact ih agree j log (past ++ [(x,h,call)])
  | ask origin a next ih =>
    have head : J a = H a := agree (a,H a) (List.mem_cons_self)
    cases j with
    | succ j =>
      simpa only [scanAt,eval,head] using ih (H a)
        (fun av mem => agree av (List.mem_cons_of_mem _ mem)) j (log ++ [(a,H a)]) past
    | zero =>
      have same := Round37.run_agrees (.ask origin a next) H J agree
      simp only [scanAt]
      cases chosen : selector node ⟨origin,a,log,past⟩ with
      | none => rfl
      | some s => simp only [eval_bind,Round104.materialize_eval,eval,same]


def oracle {O : Type} (z : Round104.Observation O) : Bytes → State :=
  OracleProgramReplay.oracleOf z.1

theorem replay_agrees {O : Type} (H : Bytes → State) (T : Trace SRun O) :
    ∀ av ∈ (run H T).1, oracle (run H T) av.1 = av.2 := by
  intro av mem
  have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H _
  exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
    (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm

/-- The same E_j is measured under the original trace's materialized law. -/
theorem observed_event_mass {O : Type} (node : NodeAddress) (iv : State) (Q : Nat)
    (T : Trace SRun O) (j : Nat) :
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if E_j node iv Q (oracle r.2) T j then (1:ℚ) else 0) =
    lazyMean (scanAt node iv Q j T [] []) emptyTable (fun r => if r.2 then (1:ℚ) else 0) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [Round104.materialize_eval]
  rw [← scanAt_iff node (oracle (run H T)) iv Q T j,
    scanAt_agrees H (oracle (run H T)) node iv Q T (replay_agrees H T) j [] []]
  by_cases hit : (eval H (scanAt node iv Q j T [] [])).2 = true <;>
    simp only [hit,ite_true,ite_false]

#print axioms scanAt_eval
#print axioms scanAt_iff
#print axioms scanAt_agrees
#print axioms replay_agrees
#print axioms observed_event_mass
end AspisRR.Round340
end
