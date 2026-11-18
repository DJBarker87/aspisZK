import AspisRR157Submission

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

variable {O R : Type}

theorem cuts_lift_seq (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → Trace SRun R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    Round72.cuts H (seq (lift origin P) k) log calls =
      Round72.cuts H (lift origin P) log calls ++
        Round72.cuts H (k (eval H P).2) (log ++ (eval H P).1) calls := by
  induction P generalizing log with
  | done o => simp only [lift,seq,eval,Round72.cuts,List.nil_append,List.append_nil]
  | ask a next ih =>
    simp only [lift,seq,Round72.cuts,eval,List.cons_append]
    simpa only [List.append_assoc,List.singleton_append] using
      congrArg (List.cons ⟨origin,a,H a,log,calls⟩) (ih (H a) (log ++ [(a,H a)]))

def prefixLog (H : Bytes → State) : List (Bytes × State) :=
  ([],H []) :: (firstTrack H).1 ++ ([],H []) :: (secondTrack H).1 ++ [(probe,H probe)]

def terminalTrace (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :=
  Round154.Toy.finish (outcome (secondTrack H).2.1) (terminal D H)

theorem terminal_cut (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace D H) (prefixLog H)
      (run H (campaign D)).2.2.2) :
    f ∈ Round72.cuts H (campaign D) [] [] ∧ f.origin = .verifier ∧
      f.beforeCalls = (run H (campaign D)).2.2.2 ∧
      ∀ av ∈ (secondTrack H).1, av ∈ f.beforeLog := by
  have props := Round154.Toy.finish_cuts H (outcome (secondTrack H).2.1) (terminal D H)
    (prefixLog H) (run H (campaign D)).2.2.2 f mem
  refine ⟨?_,props.2,props.1,?_⟩
  · rw [shape]
    simp only [Round72.cuts,List.mem_cons,cuts_lift_seq,List.mem_append]
    right; right; right; right; right
    have same := mem
    rw [(actual D H).2.2] at same
    simpa only [firstHistory,firstTrack,nextHistory,secondTrack,prefixLog,terminalTrace,
      Round155.run_lift,Round154.Toy.finish_properties,List.nil_append,List.append_assoc,
      List.singleton_append,run,Round97.run_seq,List.cons_append] using same
  · intro av hav
    obtain ⟨tail,split⟩ := (Round72.cut_prefix H (terminalTrace D H) (prefixLog H)
      (run H (campaign D)).2.2.2 f mem).1
    have before : (prefixLog H).IsPrefix f.beforeLog := by
      have cutlen : (prefixLog H).length ≤ f.beforeLog.length := by
        obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
        have len := (Round73.indexed_cut H (terminalTrace D H) (prefixLog H)
          (run H (campaign D)).2.2.2 j f hit).1
        omega
      have takes := congrArg (fun xs : List (Bytes × State) => xs.take (prefixLog H).length) split
      simp only [List.take_append_of_le_length (le_refl (prefixLog H).length),List.take_length,
        List.take_append_of_le_length cutlen] at takes
      exact List.isPrefix_iff_eq_take.mpr (by simpa using takes.symm)
    apply before.sublist.subset
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hav)))

/-- A received node answer belongs to the unchanged all-query observer. -/
theorem received_query_mem (x : Public) (s : Acc) (before after : List Event)
    (frame : OwnFrame) (v : State) (p c : Bool) (o : State × List Bytes) :
    ((before.foldl (PVSim.Round23.step x) s).table (frameAddress x frame)).getD v ∈
      receivedRoots x s (before ++ .query frame v p c o :: after) := by
  induction before generalizing s with
  | nil => exact List.mem_cons_self
  | cons e es ih =>
    have tail := ih (PVSim.Round23.step x s e)
    cases e <;> simp only [List.cons_append,List.foldl_cons,receivedRoots] at tail ⊢
    all_goals first | exact tail | exact List.mem_cons_of_mem _ tail

theorem node_drawn (x : Public) (h : History) (r : SRun) (j : Nat)
    (id : CommitmentId) (t : Tree) (level index le re : Nat) (a b v : State)
    (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt j = some (.buildNode id t level index le re a b v p c o)) :
    Round50.receivedAt x h r j (Fixed.nodeAddress a b) v ∈
      (Round47.drawn x h (Round47.replay x h r)).roots := by
  obtain ⟨before,after,split,len⟩ := Round50.eventAt_split r j _ hit
  have take : r.events.take j = before := by rw [split,← len]; simp
  change _ ∈ receivedRoots x ⟨h.table,[],[],[],false⟩ r.erase.events
  rw [Round50.receivedAt,take]
  simp only [SRun.erase,split,List.flatMap_append,List.flatMap_cons,SEvent.erase]
  exact received_query_mem x ⟨h.table,[],[],[],false⟩ (before.flatMap SEvent.erase)
    (after.flatMap SEvent.erase) (.node a b) v p c o

#print axioms cuts_lift_seq
#print axioms terminal_cut
#print axioms received_query_mem
#print axioms node_drawn
end AspisRR.Round157
end
