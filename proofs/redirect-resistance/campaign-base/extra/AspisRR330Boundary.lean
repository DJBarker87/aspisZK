import AspisRR330Prediction

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round330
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

open AspisRR.Round327

/-- An actual trace stopped before read i. Visits already completed at the
boundary are retained; no answer at i or later read is executed. -/
def stopBefore {O : Type} : Nat → Trace SRun O → Trace SRun Unit
  | _, .done _ => .done ()
  | 0, .ask _ _ _ => .done ()
  | i+1, .ask origin a next => .ask origin a (fun answer => stopBefore i (next answer))
  | i, .visit x h c next => .visit x h c (stopBefore i next)

/-- Read and origin prefixes are exact, including cache hits. -/
theorem stopBefore_prefix {O : Type} (H : Bytes → State) (T : Trace SRun O) (i : Nat) :
    (run H (stopBefore i T)).1 = (run H T).1.take i ∧
    (run H (stopBefore i T)).2.2.1 = (run H T).2.2.1.take i := by
  induction T generalizing i with
  | done o => simp [stopBefore,run]
  | ask origin a next ih =>
    cases i with
    | zero => simp [stopBefore,run]
    | succ i =>
      obtain ⟨log,tags⟩ := ih (H a) i
      exact ⟨congrArg (List.cons (a,H a)) log,congrArg (List.cons origin) tags⟩
  | visit x h c next ih => exact ih i

/-- Only the suffix field changes when a visit is truncated. Invocation data
used by the root observer is identical to the cut's actual completed calls. -/
theorem stopBefore_roots {O : Type} (node : NodeAddress)
    (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T log calls)[i]? = some f) :
    f.beforeCalls.flatMap (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) =
      calls.flatMap (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) ++
      (run H (stopBefore i T)).2.2.2.flatMap
        (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) := by
  induction T generalizing log calls i with
  | done o => simp [Round72.cuts] at cut
  | ask origin a next ih =>
    cases i with
    | zero =>
      have eq := Option.some.inj cut
      cases eq
      simp [stopBefore,run]
    | succ i => exact ih (H a) _ calls i cut
  | visit x h c next ih =>
    change (Round72.cuts H next log (calls ++ [⟨x,h,c,(run H next).1⟩]))[i]? = some f at cut
    have result := ih log (calls ++ [⟨x,h,c,(run H next).1⟩]) i cut
    simpa only [stopBefore,run,List.flatMap_cons,List.flatMap_append,List.flatMap_singleton,
      List.flatMap_nil,List.nil_append,List.append_assoc] using result

/-- The stopped prefix has a conventional outcome solely to use the stable
observer interface. Its source queries and completed calls are the actual
campaign prefix; the terminal adapter performs no oracle work. -/
def cutTrace (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (i : Nat) (outcome : Outcome × Bool) : Trace SRun (Outcome × Bool) :=
  seq (stopBefore i (genNK node tape C D decision)) (fun _ => .done outcome)

/-- Same-boundary observer identity at a real campaign cut. The observer is
evaluated on this stopped execution's own complete log, never on a free T. -/
theorem genNK_cut_own (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (outcome : Outcome × Bool)
    (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f) :
    Round321.own node (cutTrace node tape C D decision i outcome)
      (eval H (erase (cutTrace node tape C D decision i outcome))) =
      f.beforeCalls.flatMap (fun v => (Round321.drawn node v.publicInput v.history v.call).roots) := by
  rw [Round321.own,Round37.produced_at]
  have roots := stopBefore_roots node H (genNK node tape C D decision) [] [] i f cut
  simp only [List.flatMap_nil,List.nil_append] at roots
  rw [cutTrace,Round97.run_seq]
  simpa only [run,List.flatMap_map,Function.comp_def,Round97.extendCall,List.append_nil] using roots.symm

/-- Case (a) supplies a root to the stable observer of the actual stopped
execution. Availability is proved from completion, not supplied as an equality. -/
theorem genNK_completed_owner_observed (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (outcome : Outcome × Bool)
    (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (completed : v.history.log.length + v.call.log.length ≤ i)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    root ∈ Round321.own node (cutTrace node tape C D decision i outcome)
      (eval H (erase (cutTrace node tape C D decision i outcome))) := by
  rw [genNK_cut_own node tape C D decision H i outcome f cut]
  exact (genNK_completed_owner node tape C D decision H i f cut v member completed root owns).2

#print axioms stopBefore_prefix
#print axioms stopBefore_roots
#print axioms genNK_cut_own
#print axioms genNK_completed_owner_observed
end AspisRR.Round330
end
