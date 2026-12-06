import AspisRR71AcceptedCap
import AspisRR28SemanticPaid

/-! Chronological candidate-charge sites on the unchanged operational trace.
These are query occurrences, not a transcript decoder or a Q22 law. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round72
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4
variable {O : Type}
attribute [local instance] Classical.propDecidable

/-- DATA only. The prefix excludes the current answer and every later call. -/
structure QueryCut where
  origin : VisitTrace.Origin
  address : Bytes
  answer : State
  beforeLog : List (Bytes × State)
  beforeCalls : List (Invocation SRun)

def cuts (H : Bytes → State) : Trace SRun O →
    List (Bytes × State) → List (Invocation SRun) → List QueryCut
  | .done _, _, _ => []
  | .ask origin a next, log, calls =>
      ⟨origin,a,H a,log,calls⟩ :: cuts H (next (H a)) (log ++ [(a,H a)]) calls
  | .visit x h c next, log, calls =>
      cuts H next log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩])

/-- Retain even duplicate/cached adversary asks as separate occurrences. -/
def paid (H : Bytes → State) (T : Trace SRun O) : List QueryCut :=
  (cuts H T [] []).filter (fun f => f.origin = .adversary)

/-- The last index is the unqueried final submission; earlier indices are
actual adversary query occurrences. No challenge decoding is asserted. -/
def family (H : Bytes → State) (T : Trace SRun O) : Finset Nat :=
  Finset.range ((paid H T).length + 1)

theorem cuts_log (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    (cuts H T log calls).map (fun f => (f.address,f.answer)) = (VisitTrace.run H T).1 := by
  induction T generalizing log calls with
  | done o => rfl
  | ask origin a next ih =>
      simpa [cuts,VisitTrace.run] using
        (congrArg (List.cons (a,H a)) (ih (H a) (log ++ [(a,H a)]) calls))
  | visit x h c next ih => exact ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩])

/-- All origins remain in the log; payment filters only the charge sites. -/
theorem paid_length (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ((cuts H T log calls).filter (fun f => f.origin = .adversary)).length =
      AspisRR.MarkedMass.work H (mark (choose .adversary) T) := by
  induction T generalizing log calls with
  | done o => rfl
  | ask origin a next ih =>
      simp only [cuts,mark,AspisRR.MarkedMass.work]
      by_cases eq : origin = .adversary <;>
        simp [List.filter,eq,choose,ih,Nat.add_comm]
  | visit x h c next ih => exact ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩])

/-- Exact pre-answer prefix, with no public/private-log identification. -/
theorem cut_prefix (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (f : QueryCut) (member : f ∈ cuts H T log calls) :
    (∃ suffix, log ++ (VisitTrace.run H T).1 =
      f.beforeLog ++ (f.address,f.answer) :: suffix) ∧
    (∃ suffix, calls ++ (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  induction T generalizing log calls with
  | done o => cases member
  | ask origin a next ih =>
      rcases List.mem_cons.mp member with eq | tail
      · subst f
        exact ⟨⟨(VisitTrace.run H (next (H a))).1,rfl⟩,
          ⟨(VisitTrace.run H (next (H a))).2.2.2,rfl⟩⟩
      · obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := ih (H a) (log ++ [(a,H a)]) calls tail
        exact ⟨⟨s,by simpa [VisitTrace.run,List.append_assoc] using hs⟩,⟨t,ht⟩⟩
  | visit x h c next ih =>
      change f ∈ cuts H next log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]) at member
      obtain ⟨hs,⟨t,ht⟩⟩ := ih log (calls ++ [⟨x,h,c,(VisitTrace.run H next).1⟩]) member
      exact ⟨hs,⟨t,by simpa [VisitTrace.run,List.append_assoc] using ht⟩⟩

/-- Every charged slot has its original actual query and chronological cuts. -/
theorem charged_slot (H : Bytes → State) (T : Trace SRun O) (i : Nat)
    (hi : i < (paid H T).length) :
    i ∈ family H T ∧ ∃ f, (paid H T)[i]? = some f ∧ f.origin = .adversary ∧
      (∃ suffix, (VisitTrace.run H T).1 =
        f.beforeLog ++ (f.address,f.answer) :: suffix) ∧
      (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  let f := (paid H T)[i]
  have member : f ∈ paid H T := List.getElem_mem hi
  obtain ⟨all,origin⟩ := List.mem_filter.mp member
  have pref := cut_prefix H T [] [] f all
  exact ⟨Finset.mem_range.mpr (by omega),f,List.getElem?_eq_getElem hi,
    by simpa using origin,by simpa using pref⟩

theorem final_slot (H : Bytes → State) (T : Trace SRun O) :
    (paid H T).length ∈ family H T := Finset.mem_range.mpr (by omega)

/-- Runtime accounting, including preprocessing and repeated adversary asks.
Honest/sampler/verifier queries stay in T and its prefix logs, without being
silently reclassified as paid work. -/
theorem operational_count {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (family H T).card = (eval H (VisitTrace.erase T)).2.1.hashCalls + 1 := by
  intro T
  simp only [family,Finset.card_range,paid]
  rw [paid_length,paid_work_counter]

/-- The intended pointwise adversary query budget supplies the count. -/
theorem experiment_count {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H →
      (family H T).card ≤ Q_H+1 := by
  intro T budget
  have count : (family H T).card = (eval H (VisitTrace.erase T)).2.1.hashCalls + 1 :=
    operational_count H sample code nc pc adv D d
  omega

#print axioms cuts_log
#print axioms paid_length
#print axioms cut_prefix
#print axioms charged_slot
#print axioms final_slot
#print axioms operational_count
#print axioms experiment_count
end AspisRR.Round72
end
