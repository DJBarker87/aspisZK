import AspisRR96MatchedSelector

/-! Exact continuation transport. Invocation.after is extended, never
identified across a game and its experiment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round97
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
variable {O R : Type}

def extendCall (tail : List (Bytes × State)) (v : Invocation SRun) : Invocation SRun :=
  ⟨v.publicInput,v.history,v.call,v.after ++ tail⟩

def extendCut (tail : List (Bytes × State)) (f : Round72.QueryCut) : Round72.QueryCut :=
  ⟨f.origin,f.address,f.answer,f.beforeLog,f.beforeCalls.map (extendCall tail)⟩

theorem run_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R) :
    run H (VisitTrace.seq P k) =
      ((run H P).1 ++ (run H (k (run H P).2.1)).1,
       (run H (k (run H P).2.1)).2.1,
       (run H P).2.2.1 ++ (run H (k (run H P).2.1)).2.2.1,
       ((run H P).2.2.2.map (extendCall (run H (k (run H P).2.1)).1)) ++
         (run H (k (run H P).2.1)).2.2.2) := by
  induction P with
  | done o => rfl
  | ask source a next ih => simp only [VisitTrace.seq,run,ih,List.cons_append]
  | visit x h call next ih => simp only [VisitTrace.seq,run,ih,List.map_cons,List.cons_append,extendCall]

/-- Full cuts equation, including the verifier suffix and the exact changed
call records in every prefix. -/
theorem cuts_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    let tail := (run H (k (run H P).2.1)).1
    Round72.cuts H (VisitTrace.seq P k) log (calls.map (extendCall tail)) =
      (Round72.cuts H P log calls).map (extendCut tail) ++
      Round72.cuts H (k (run H P).2.1) (log ++ (run H P).1)
        ((calls ++ (run H P).2.2.2).map (extendCall tail)) := by
  induction P generalizing log calls with
  | done o => simp [VisitTrace.seq,run,Round72.cuts]
  | ask source a next ih =>
      simpa only [VisitTrace.seq,run,Round72.cuts,List.map_cons,List.cons_append,
        extendCut,List.append_assoc,List.singleton_append,List.nil_append] using
        congrArg (List.cons (extendCut (run H (k (run H (next (H a))).2.1)).1
          ⟨source,a,H a,log,calls⟩)) (ih (H a) (log ++ [(a,H a)]) calls)
  | visit x h call next ih =>
      simp only [VisitTrace.seq,run,Round72.cuts,run_seq]
      have step := ih log (calls ++ [⟨x,h,call,(run H next).1⟩])
      dsimp only at step
      simp only [List.map_append,List.map_cons,List.map_nil,extendCall,List.append_assoc,
        List.singleton_append] at step
      simpa only [List.map_append,List.map_cons,extendCall] using step

theorem prefix_cut (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R)
    (i : Nat) (f : Round72.QueryCut)
    (hit : (Round72.cuts H P [] [])[i]? = some f) :
    let tail := (run H (k (run H P).2.1)).1
    (Round72.cuts H (VisitTrace.seq P k) [] [])[i]? = some (extendCut tail f) := by
  intro tail
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have eq := cuts_seq H P k [] []
  simp only [List.map_nil,List.nil_append] at eq
  rw [eq,List.getElem?_append]
  simp only [List.length_map,bound,ite_true,List.getElem?_map,hit,Option.map_some]
  rfl

/-- Both selector inputs and literal indexed call data are unchanged. -/
theorem prefix_data (tail : List (Bytes × State)) (f : Round72.QueryCut) :
    (extendCut tail f).beforeCalls.map Round57.invocationData =
      f.beforeCalls.map Round57.invocationData ∧
    Round96.selector ((extendCut tail f).beforeCalls.map Round57.invocationData)
      (extendCut tail f).address =
      Round96.selector (f.beforeCalls.map Round57.invocationData) f.address := by
  have data : (extendCut tail f).beforeCalls.map Round57.invocationData =
      f.beforeCalls.map Round57.invocationData := by
    simp only [extendCut,List.map_map]
    rfl
  exact ⟨data,by rw [data]; rfl⟩

#print axioms run_seq
#print axioms cuts_seq
#print axioms prefix_cut
#print axioms prefix_data
end AspisRR.Round97
end
