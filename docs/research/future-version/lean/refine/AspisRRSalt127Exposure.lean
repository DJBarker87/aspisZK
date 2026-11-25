import AspisRRSalt127Coupling

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt127Exposure
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt11

/-- The arbitrary public-reply callback can distinguish two renamed internal
logs. This is a property of the model callback, not of the pinned prover. -/
theorem public_callback_distinguishes (m k : Nat) (seeds : CallSeeds)
    (input : Input) (a b : Bytes) (v : State) (hne : a ≠ b) :
    ∃ F : Nat → CallSeeds → Nat → List (Bytes × State) → AspisRR.Reply,
      F m seeds k [(a,v)] ≠ F m seeds k [(b,v)] := by
  classical
  refine ⟨fun _ _ _ log => if log = [(a,v)] then none else some input, ?_⟩
  have h : [(b,v)] ≠ [(a,v)] := by
    intro eq
    have e := congrArg (fun xs : List (Bytes × State) => xs.head?) eq
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at e
    exact hne e.1.symm
  simp [h]

/-- The actual finalization function permits different replies for two logs,
provided the call is not exhausted. -/
theorem finC_distinguishes_logs (D : R3Data) (tape : RTape) (x : AspisRR.Public)
    (h : AspisRR.History) (K : Bytes → State) (input : Input)
    (a b : Bytes) (v : State) (hne : a ≠ b)
    (active : ¬ exhaustedR D.P D.acc tape h) :
    ∃ D' : R3Data, D'.P = D.P ∧ D'.acc = D.acc ∧
      (eval K (finC D' tape x h ⟨0, 0, 0, [(a,v)]⟩)).2.reply ≠
      (eval K (finC D' tape x h ⟨0, 0, 0, [(b,v)]⟩)).2.reply := by
  classical
  obtain ⟨F, hF⟩ := public_callback_distinguishes h.replies.length
    (accIdx D.P D.acc h.replies.length (tape h.replies.length) h)
    (tape h.replies.length) input a b v hne
  refine ⟨{ D with pubF := F }, rfl, rfl, ?_⟩
  simpa [finC, active, eval, Round47.replay, PVSim.Round23.replay,
    SRun.erase] using hF

#print axioms public_callback_distinguishes
#print axioms finC_distinguishes_logs
end AspisRR.RoundSalt127Exposure
end
