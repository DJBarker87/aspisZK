import ComposeFactor33P

/-! The quick model changes only the final public callback. The two existing
post-query guards retain their order and refusal tags. -/
noncomputable section
namespace PTOP.QuickProver
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.ComposeFactor33P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

def quickInputs {C D : Type} (s : CallInputs21 C D) : CallInputs21 C D :=
  {s with publicCheck := fun c => s.traceGuard c && s.guard4 c}

/-- The publicCheck branch is reached only after both guards pass. -/
def CheckReached {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7) : Prop :=
  s.traceGuard c = true ∧ s.guard4 c = true

/-- Pure, challenge-local obligation used by the transport below. -/
def GuardSufficient {C D : Type} (s : CallInputs21 C D) : Prop :=
  ∀ c, CheckReached s c → s.publicCheck c = true

theorem quick_check_at_reached {C D : Type} (s : CallInputs21 C D)
    (h : GuardSufficient s) (c : PublicChallenges7) (reach : CheckReached s c) :
    (quickInputs s).publicCheck c = s.publicCheck c := by
  rw [h c reach]
  exact Bool.and_eq_true.mpr reach

theorem postQuery_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (c : PublicChallenges7) (p : Publication) :
    postQuery21 (quickInputs s) c p = postQuery21 s c p := by
  by_cases ht : s.traceGuard c = true
  · by_cases hg : s.guard4 c = true
    · simp only [postQuery21, quickInputs, ht, hg, Bool.not_true,
        Bool.false_eq_true, ite_false, Bool.true_and, h c ⟨ht,hg⟩, ite_true]
    · have hg0 : s.guard4 c = false := Bool.eq_false_iff.mpr hg
      simp only [postQuery21,quickInputs,ht,hg0,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true]
  · have ht0 : s.traceGuard c = false := Bool.eq_false_iff.mpr ht
    simp only [postQuery21,quickInputs,ht0,Bool.not_false,ite_true]

theorem finish_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (d : AttemptData) (pad : PVSim.Semantic.Padding) (rs : List (Bytes × State))
    (o : Result6) :
    finishAttempt21 (quickInputs s) d pad rs o = finishAttempt21 s d pad rs o := by
  simp only [finishAttempt21, backbone21, quickInputs]
  congr 1
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exact postQuery_eq s h _ _

theorem attempt_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (k : Nat) (store : Store) :
    attemptCode21 (quickInputs s) k store = attemptCode21 s k store := by
  simp only [attemptCode21,backbone21,quickInputs,padding21]
  congr 1
  funext r
  congr 1
  funext q
  exact congrArg Program.done (finish_eq s h _ _ _ _)

theorem attempt33_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (k : Nat) (store : Store) :
    attempt33 (quickInputs s) k store = attempt33 s k store := by
  simp only [attempt33,backbone21,quickInputs,padding21]
  congr 1
  funext r
  congr 1
  funext q
  exact congrArg Program.done (finish_eq s h _ _ _ _)

theorem call_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (n k : Nat) (store : Store) :
    callCode21 (quickInputs s) n k store = callCode21 s n k store := by
  induction n generalizing k store with
  | zero => rfl
  | succ n ih =>
    simp only [callCode21,attempt_eq s h]
    congr 1
    funext r
    cases r.2.outcome <;> simp only [ih]

theorem call33_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (n k : Nat) (store : Store) :
    call33 (quickInputs s) n k store = call33 s n k store := by
  induction n generalizing k store with
  | zero => rfl
  | succ n ih =>
    simp only [call33,attempt33_eq s h]
    congr 1
    funext r
    cases r.2.outcome <;> simp only [ih]

/-- Equality of the complete trees retains every ask, refusal, retry and store. -/
theorem guarded_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (store : Store) :
    honestCallGuarded21 (quickInputs s) store = honestCallGuarded21 s store := by
  simp only [honestCallGuarded21,honestCall21,publicPrecheck21,precheckFailure21,
    quickInputs]
  split <;> first | exact call_eq s h 8 0 store | rfl

theorem guarded33_eq {C D : Type} (s : CallInputs21 C D) (h : GuardSufficient s)
    (store : Store) : guarded33 (quickInputs s) store = guarded33 s store := by
  simp only [guarded33,publicPrecheck21,precheckFailure21,quickInputs]
  split <;> first | exact call33_eq s h 8 0 store | rfl

#print axioms guarded_eq
#print axioms guarded33_eq
end PTOP.QuickProver
