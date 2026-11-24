import AspisRRSalt106Visit
import AspisRRSalt5Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt106
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt74

/-- Adding the terminal verifier preserves the existence of a call visit. -/
theorem experiment_has_visit (dec : LiteralByteProtocol.Decoder) (d : Decision)
    (K : Bytes → State) (P : Trace SRun Outcome)
    (h : (run K P).2.2.2 ≠ []) :
    (run K (VisitTrace.experiment dec d P)).2.2.2 ≠ [] := by
  simp only [VisitTrace.experiment, Round97.run_seq, Round155.run_lift, run,
    List.map_nil, List.append_nil]
  intro eq
  apply h
  cases hv : (run K P).2.2.2 with
  | nil => rfl
  | cons x xs => simp only [hv, List.map_cons, List.cons_ne_nil] at eq

/-- An honest call creates a visit in the generic operational game. -/
theorem game_has_visit (sample : Nat → Fin 1 → Program Bytes State Public)
    (code : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    (run K (VisitTrace.game sample code Round155.tape Round155.tape
      (.prove_h 0 (fun _ => Round188.advOf Pr)) 0 [] [] 0 Round168.Fixed.initial)).2.2.2 ≠ [] := by
  obtain ⟨p,h,c,h',_,_,_,_,eq⟩ := game_call_named sample code Round155.tape Round155.tape
    0 (fun _ => Round188.advOf Pr) 0 [] [] 0 Round168.Fixed.initial K
  rw [eq]
  exact List.cons_ne_nil _ _

#print axioms game_has_visit
#print axioms experiment_has_visit
end AspisRR.RoundSalt106
end
