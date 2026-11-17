import AspisRR56ExperimentAttachment

/-! Chronological occurrence DATA of the unchanged operational trace.
Simulator asks are represented by their completed structured call, exactly once.
All other asks, including sampler and verifier cache hits, are outside occurrences.
No source conformance or semantic first-definer classification is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round57
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
variable {O R : Type}
attribute [local instance] Classical.propDecidable

inductive Cell where
  | outside (source : VisitTrace.Origin) (address : Bytes) (answer : State)
  | call (publicInput : Public) (history : History) (call : JointCall SRun)

/-- The original Provenance constructor and original absolute event list. -/
def Cell.occurrence : Cell → Occurrence
  | .outside _ a v => .outside a v
  | .call _ _ c => .call c.privateRun

/-- x0 is unused for outside reads. Each call uses its own actual public input. -/
def Cell.publicInput (x0 : Public) : Cell → Public
  | .outside _ _ _ => x0
  | .call x _ _ => x

def scan (H : Bytes → State) : Trace SRun O → List Cell
  | .done _ => []
  | .ask source a next =>
      if source = .simulator then scan H (next (H a))
      else .outside source a (H a) :: scan H (next (H a))
  | .visit x h c next => .call x h c :: scan H next

def stream (H : Bytes → State) (T : Trace SRun O) : List Occurrence :=
  (scan H T).map Cell.occurrence

def drive (x0 : Public) : Nat → PrefixState → List Cell → PrefixState
  | _, s, [] => s
  | k, s, e :: es => drive x0 (k+1) (advance (e.publicInput x0) k s e.occurrence) es

def raw : List Cell → List (Bytes × State) := List.flatMap fun e =>
  match e with | .outside _ a v => [(a,v)] | .call _ _ c => c.log

def calls : List Cell → List (Public × History × JointCall SRun) :=
  List.filterMap fun e => match e with | .outside _ _ _ => none | .call x h c => some (x,h,c)

def invocationData (v : Invocation SRun) : Public × History × JointCall SRun :=
  (v.publicInput,v.history,v.call)

/-- Local invocation-list coordinate to ALL-occurrence coordinate. -/
def coordinate : List Cell → Nat → Option Nat
  | [], _ => none
  | .outside _ _ _ :: es, k => (coordinate es k).map (·+1)
  | .call _ _ _ :: _, 0 => some 0
  | .call _ _ _ :: es, k+1 => (coordinate es k).map (·+1)

theorem calls_scan (H : Bytes → State) (T : Trace SRun O) :
    calls (scan H T) = (VisitTrace.run H T).2.2.2.map invocationData := by
  induction T with
  | done o => rfl
  | ask source a next ih =>
    simp only [scan,VisitTrace.run]
    split <;> simpa [calls] using ih (H a)
  | visit x h c next ih => simpa [scan,calls,VisitTrace.run,invocationData] using congrArg (List.cons (x,h,c)) ih

theorem coordinate_spec (es : List Cell) (k : Nat)
    (v : Public × History × JointCall SRun) (atCall : (calls es)[k]? = some v) :
    ∃ m before after, coordinate es k = some m ∧
      es = before ++ Cell.call v.1 v.2.1 v.2.2 :: after ∧
      before.length = m ∧ (calls before).length = k := by
  induction es generalizing k with
  | nil => simp [calls] at atCall
  | cons e es ih =>
    cases e with
    | outside source a w =>
      obtain ⟨m,before,after,coord,eq,len,count⟩ := ih k (by simpa [calls] using atCall)
      refine ⟨m+1,.outside source a w :: before,after,?_,by simp [eq],by simp [len],?_⟩
      · simp [coordinate,coord]
      · simpa [calls] using count
    | call x h c =>
      cases k with
      | zero =>
        have eq : (x,h,c) = v := by simpa [calls] using atCall
        cases eq
        exact ⟨0,[],es,rfl,rfl,rfl,rfl⟩
      | succ k =>
        obtain ⟨m,before,after,coord,eq,len,count⟩ := ih k (by simpa [calls] using atCall)
        refine ⟨m+1,.call x h c :: before,after,?_,by simp [eq],by simp [len],?_⟩
        · simp [coordinate,coord]
        · simpa only [calls,List.filterMap_cons,List.length_cons,Nat.add_right_cancel_iff] using congrArg (·+1) count

/-- Every original absolute structured-event index survives unchanged. -/
theorem invocation_embedding (H : Bytes → State) (T : Trace SRun O)
    (k : Nat) (v : Invocation SRun) (atCall : (VisitTrace.run H T).2.2.2[k]? = some v) :
    ∃ m before after, coordinate (scan H T) k = some m ∧
      scan H T = before ++ Cell.call v.publicInput v.history v.call :: after ∧
      before.length = m ∧ (calls before).length = k ∧
      stream H T = before.map Cell.occurrence ++ .call v.call.privateRun :: after.map Cell.occurrence ∧
      ∀ j, v.call.privateRun.eventAt j =
        (match (stream H T)[m]? with | some (.call r) => r.eventAt j | _ => none) := by
  have atData : (calls (scan H T))[k]? = some (invocationData v) := by
    rw [calls_scan,List.getElem?_map,atCall]; rfl
  obtain ⟨m,before,after,coord,eq,len,count⟩ := coordinate_spec _ k _ atData
  refine ⟨m,before,after,coord,eq,len,count,?_,?_⟩
  · simp [stream,eq,Cell.occurrence,invocationData]
  · intro j
    simp [stream,eq,← len,Cell.occurrence,invocationData]

theorem scan_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R) :
    scan H (VisitTrace.seq P k) = scan H P ++ scan H (k (eval H (VisitTrace.erase P)).2) := by
  induction P with
  | done o => rfl
  | ask source a next ih =>
    simp only [VisitTrace.seq,scan,VisitTrace.erase,eval]
    split <;> simp_all
  | visit x h c next ih => simpa [VisitTrace.seq,scan,VisitTrace.erase] using congrArg (List.cons (.call x h c)) ih

theorem scan_lift_simulator (H : Bytes → State) (P : Program Bytes State O) :
    scan H (VisitTrace.lift (Tape := SRun) .simulator P) = [] := by
  induction P with
  | done o => rfl
  | ask a next ih => simpa [VisitTrace.lift,scan] using ih (H a)

theorem scan_lift_outside (H : Bytes → State) (source : VisitTrace.Origin)
    (outside : source ≠ .simulator) (P : Program Bytes State O) :
    scan H (VisitTrace.lift (Tape := SRun) source P) =
      (eval H P).1.map (fun av => Cell.outside source av.1 av.2) := by
  induction P with
  | done o => rfl
  | ask a next ih => simp [VisitTrace.lift,scan,outside,eval,ih (H a)]

theorem trace_log_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R) :
    (VisitTrace.run H (VisitTrace.seq P k)).1 =
      (VisitTrace.run H P).1 ++ (VisitTrace.run H (k (eval H (VisitTrace.erase P)).2)).1 := by
  rw [congrArg Prod.fst (VisitTrace.run_projection H _),VisitTrace.erase_seq,eval_bind]
  dsimp only
  rw [← congrArg Prod.fst (VisitTrace.run_projection H P),← congrArg Prod.fst (VisitTrace.run_projection H _)]

theorem drive_append (x0 : Public) (k : Nat) (s : PrefixState) (a b : List Cell) :
    drive x0 k s (a ++ b) = drive x0 (k+a.length) (drive x0 k s a) b := by
  induction a generalizing k s with
  | nil => simp [drive]
  | cons e es ih => simp [drive,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

#print axioms calls_scan
#print axioms coordinate_spec
#print axioms invocation_embedding
#print axioms scan_seq
#print axioms scan_lift_simulator
#print axioms scan_lift_outside
#print axioms trace_log_seq
#print axioms drive_append
end AspisRR.Round57
end
