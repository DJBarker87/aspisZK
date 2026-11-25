import AspisRRSalt146Replay

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt145

/-- Recovery from the ordered log is pure; it issues no extra oracle read. -/
def replayFromView {Private : Type} (D : OrderedData Private) (shown : ShowPlan)
    (m : Nat) (s : CallSeeds) (v : View Bytes State Exit) : Option AttemptReplay :=
  publicReplay shown m (eval (Round89.replayOracle v.1) (enrichedCall D m s)).2

private theorem eval_agree {O : Type} (p : Program Bytes State O) (H K : Bytes → State)
    (agree : ∀ a v, (a,v) ∈ (eval H p).1 → K a = H a) : eval K p = eval H p := by
  induction p with
  | done o => rfl
  | ask a next ih =>
    have ha := agree a (H a) (by simp only [eval, List.mem_cons, true_or])
    have tail := ih (H a) (fun b v hv => agree b v (List.mem_cons_of_mem _ hv))
    simp only [eval, ha, tail]

private theorem recover {O : Type} (p : Program Bytes State O) (H : Bytes → State) :
    eval (Round89.replayOracle (eval H p).1) p = eval H p := by
  apply eval_agree
  exact Round89.replayOracle_eq H _ (FS.eval_consistent H p)

/-- The replay on the old callback's domain equals the retained public data. -/
theorem replay_from_view_actual {Private : Type} (D : OrderedData Private) (shown : ShowPlan)
    (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    replayFromView D shown m s (eval H (call D m s)) =
      publicReplay shown m (eval H (enrichedCall D m s)).2 := by
  have logs := congrArg Prod.fst (call_projection D m s H)
  dsimp only [projectCallView] at logs
  unfold replayFromView
  rw [← logs, recover]

/-- Structural obligation on honest code: the full-view callback factors
through the defined replay, with one public function independent of seeds/logs.
No swap-invariance or probability conclusion occurs in this definition. -/
def PublishFactors {Private : Type} (D : OrderedData Private) (shown : ShowPlan) : Prop :=
  ∃ g : Nat → Option AttemptReplay → Input,
    ∀ m s v, D.publish m s v = g m (replayFromView D shown m s v)

/-- The supplied private input is fixed separately from the salt tape. Payload
formation factors through that input and the preceding roots/received squeezes,
exactly as enforced by OrderedData.pay's executable argument type. -/
def payloadReplay {Private : Type} (D : OrderedData Private)
    (m k f : Nat) (receivedPrefix : List State) : Nat → Bytes :=
  D.pay m k (D.privateInput m k) f receivedPrefix

theorem payload_factorisation {Private : Type} (D : OrderedData Private)
    (m k f : Nat) (receivedPrefix : List State) :
    D.pay m k (D.privateInput m k) f receivedPrefix = payloadReplay D m k f receivedPrefix := rfl

/-- Conditional factorisation of the executed publication, on its original
callback domain. The structural premise is an instance obligation. -/
theorem publication_factorisation {Private : Type} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown) :
    ∃ g : Nat → Option AttemptReplay → Input, ∀ m s H,
      D.publish m s (eval H (call D m s)) =
        g m (publicReplay shown m (eval H (enrichedCall D m s)).2) := by
  obtain ⟨g,hg⟩ := factors
  refine ⟨g,fun m s H => ?_⟩
  rw [hg, replay_from_view_actual]

#print axioms replay_from_view_actual
#print axioms payload_factorisation
#print axioms publication_factorisation
end AspisRR.RoundSalt146
end
