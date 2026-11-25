import AspisRRSalt146Attempt

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt145

structure CallTrace where
  exit : Exit
  attempts : List (Nat × AttemptTrace)

def finish (k : Nat) (t : AttemptTrace) (rest : CallTrace) : CallTrace :=
  ⟨rest.exit,(k,t) :: rest.attempts⟩

def stop (k : Nat) (t : AttemptTrace) : CallTrace :=
  ⟨match t.verdict with
    | none => .terminal k
    | some true => .accepted k
    | some false => .exhausted, [(k,t)]⟩

/-- Retain every executed attempt; no failed suffix is discarded or reordered. -/
def loop (a : Nat → Program Bytes State AttemptTrace) :
    Nat → Nat → Program Bytes State CallTrace
  | k, 0 => bind (a k) fun t => .done (stop k t)
  | k, r+1 => bind (a k) fun t =>
      match t.verdict with
      | some false => bind (loop a (k+1) r) fun rest => .done (finish k t rest)
      | _ => .done (stop k t)

def projectCallView (v : View Bytes State CallTrace) : View Bytes State Exit :=
  (v.1,v.2.exit)

private theorem loop_projection (H : Bytes → State)
    (a : Nat → Program Bytes State AttemptTrace)
    (plain : Nat → Program Bytes State (Option Bool))
    (ha : ∀ k, projectAttemptView (eval H (a k)) = eval H (plain k)) :
    ∀ r k, projectCallView (eval H (loop a k r)) = eval H (orderedLoop plain k r) := by
  have logs (k) := congrArg Prod.fst (ha k)
  have verdict (k) := congrArg Prod.snd (ha k)
  dsimp only [projectAttemptView] at logs verdict
  intro r
  induction r with
  | zero =>
    intro k
    simp only [loop, orderedLoop, eval_bind, eval, projectCallView, stop, logs, verdict,
      List.append_nil]
    rfl
  | succ r ih =>
    intro k
    have il (j) := congrArg Prod.fst (ih j)
    have ie (j) := congrArg Prod.snd (ih j)
    dsimp only [projectCallView] at il ie
    cases hv : (eval H (plain k)).2 with
    | none =>
      simp only [loop, orderedLoop, eval_bind, projectCallView, verdict, hv, eval,
        stop, logs, List.append_nil]
    | some b =>
      cases b <;>
        simp only [loop, orderedLoop, eval_bind, projectCallView, verdict, hv, eval,
          stop, finish, logs, List.append_nil, il, ie]

def enrichedCall {Private : Type} (D : OrderedData Private) (m : Nat) (s : CallSeeds) :=
  loop (attempt D m s) 0 7

theorem call_projection {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    projectCallView (eval H (enrichedCall D m s)) = eval H (call D m s) :=
  loop_projection H _ _ (fun k => attempt_projection D m s k H) 7 0

/-- Failed calls publish bottom. Only the accepted attempt is replayed. -/
def publicReplay (shown : ShowPlan) (m : Nat) (t : CallTrace) : Option AttemptReplay :=
  match t.exit with
  | .accepted k => ((t.attempts.find? (fun kt => kt.1 == k)).map fun kt =>
      attemptReplay shown m k kt.2)
  | _ => none

/-- A serialiser acts on public data only. Its result is the existing reply type. -/
def serialise (g : Nat → AttemptReplay → Input) (m : Nat)
    (r : Option AttemptReplay) : Reply := r.map (g m)

#print axioms call_projection
end AspisRR.RoundSalt146
end
