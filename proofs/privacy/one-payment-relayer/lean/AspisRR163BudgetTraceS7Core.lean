import AspisRR163CampaignS7Core

/-! Budget arithmetic over variable traces and programs. The concrete height-18
call program never appears in these proof terms. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163BudgetTraceS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem budget_of_trace (H : Bytes → State) (P : Trace SRun (Outcome × Bool))
    (s0 c0 s1 c1 v : List (Bytes × State)) (q : Bytes × State) (count len : Nat)
    (hr : (run H P).1 = s0 ++ c0 ++ s1 ++ c1 ++ q :: v)
    (hs0 : s0.length = len+1) (hs1 : s1.length = len+1)
    (hc0 : c0.length ≤ count+75) (hc1 : c1.length ≤ count+75)
    (hv : v.length ≤ 1111) :
    firstReads emptyTable (eval H (erase P)).1 ≤ 2*count+1264+2*len := by
  apply (VerifierCallBudget.firstReads_le_length _ _).trans
  rw [← run_projection,hr]
  simp only [List.length_append,List.length_cons]
  omega

theorem sampler_of_two_calls
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (V : Input → Program Bytes State Bool)
    (initial : History) (probe : Bytes) (fallback f : Input)
    (H : Bytes → State) (X : Public)
    (sampleLog : Nat → List (Bytes × State)) (sampled : Nat → History → History)
    (sampled_eval : ∀ a h, eval H (track (sample a 0) h) =
      (sampleLog a,(X,sampled a h))) (len : Nat)
    (sample_length : ∀ a, (sampleLog a).length = len+1) :
    Round75.samplerReads H
      (Round163CampaignS7Core.twoCallTrace sample callCode V initial probe fallback f) =
      2*(len+1) := by
  rw [Round163CampaignS7Core.shape]
  unfold Round75.samplerReads
  simp only [Round155.sampler_count,sampled_eval,
    show VisitTrace.Origin.sampler = .sampler from rfl,ite_true,
    show VisitTrace.Origin.simulator ≠ .sampler from by decide,ite_false,
    Round72.cuts,List.filter_cons,
    show VisitTrace.Origin.adversary ≠ .sampler from by decide,
    decide_false,Bool.false_eq_true,ite_false,Round155.finish_sampler,
    List.length_nil,Nat.zero_add,Nat.add_zero,sample_length]
  omega

#print axioms budget_of_trace
#print axioms sampler_of_two_calls
end AspisRR.Round163BudgetTraceS7Core
end
