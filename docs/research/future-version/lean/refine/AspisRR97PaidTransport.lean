import AspisRR97InventoryTransport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round97
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
open OraclePortStoredExperimentC4
variable {O R : Type}
attribute [local instance] Classical.propDecidable

def paidOrigin (f : Round72.QueryCut) : Bool :=
  decide (f.origin = .adversary ∨ f.origin = .sampler)

theorem filter_extend (xs : List Round72.QueryCut) (tail : List (Bytes × State)) :
    ((xs.map (extendCut tail)).filter paidOrigin) =
      (xs.filter paidOrigin).map (extendCut tail) := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
      by_cases paid : f.origin = .adversary ∨ f.origin = .sampler <;>
        simp [List.filter,paidOrigin,extendCut,paid,ih]

theorem verifier_unpaid (H : Bytes → State) (P : Program Bytes State O) (k : O → R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    (Round72.cuts H (VisitTrace.seq (VisitTrace.lift .verifier P) (fun o => .done (k o)))
      log calls).filter paidOrigin = [] := by
  induction P generalizing log calls with
  | done o => rfl
  | ask a next ih =>
      simpa only [VisitTrace.lift,VisitTrace.seq,Round72.cuts,List.filter_cons,
        paidOrigin,reduceCtorEq,or_self,decide_false,Bool.false_eq_true,ite_false]
        using ih (H a) (log ++ [(a,H a)]) calls

/-- Exact paid-list equality. Appending the verifier neither inserts a paid
site nor changes a paid index; duplicate/cache occurrences remain distinct. -/
theorem paid_experiment (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let tail := (eval H (AspisR33.HitMass.verifier D d (run H G).2.1.forgery)).1
    Round75.paid H (VisitTrace.experiment D d G) =
      (Round75.paid H G).map (extendCut tail) := by
  intro tail
  unfold Round75.paid VisitTrace.experiment
  change (Round72.cuts H (VisitTrace.seq G _) [] []).filter paidOrigin = _
  have eq := cuts_seq H G (fun o => VisitTrace.seq
    (VisitTrace.lift .verifier (AspisR33.HitMass.verifier D d o.forgery))
    (fun ok => .done (o,ok))) [] []
  simp only [List.map_nil,List.nil_append] at eq
  rw [eq,List.filter_append,verifier_unpaid,List.append_nil,filter_extend]
  have projection := congrArg Prod.fst (run_projection H
    (VisitTrace.seq (VisitTrace.lift (Tape := SRun) .verifier
      (AspisR33.HitMass.verifier D d (run H G).2.1.forgery))
      (fun ok => .done ((run H G).2.1,ok))))
  simp only [erase_seq,erase_lift,erase,eval_bind,eval,List.append_nil] at projection
  rw [projection]
  rfl

/-- Specialization to a paid index, rather than address membership. -/
theorem paid_index (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) (f : Round72.QueryCut)
    (hit : (Round75.paid H G)[i]? = some f) :
    let tail := (eval H (AspisR33.HitMass.verifier D d (run H G).2.1.forgery)).1
    (Round75.paid H (VisitTrace.experiment D d G))[i]? = some (extendCut tail f) := by
  intro tail
  rw [paid_experiment,List.getElem?_map,hit]
  rfl

/-- The extra final-submission slot has the same index in both executions. -/
theorem family_experiment (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    Round75.family H (VisitTrace.experiment D d G) = Round75.family H G ∧
    (Round75.paid H G).length ∈ Round75.family H (VisitTrace.experiment D d G) := by
  have eq : Round75.family H (VisitTrace.experiment D d G) = Round75.family H G := by
    simp only [Round75.family,paid_experiment,List.length_map]
  exact ⟨eq,by rw [eq]; exact Finset.mem_range.mpr (by omega)⟩

#print axioms filter_extend
#print axioms verifier_unpaid
#print axioms paid_experiment
#print axioms paid_index
#print axioms family_experiment
end AspisRR.Round97
end
