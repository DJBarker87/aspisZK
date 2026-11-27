import ComposeFactor33P

/-! Quick prover: replace only publicCheck in the existing call input record.
All guards, samplers, arithmetic and publication callbacks stay in that record. -/
noncomputable section
namespace PTOP.QPC
open PVSim.Causal PVSim.Prelude
open AspisV8R19.OracleProgramOps AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.ComposeFactor33P
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def quickModel {C D : Type} (s : CallInputs21 C D) : CallInputs21 C D :=
  {s with publicCheck := fun c => s.traceGuard c && s.guard4 c}

/-- The old check is only reached after the two original guard decisions. -/
def CheckReached {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7) : Prop :=
  s.traceGuard c = true ∧ s.guard4 c = true

/-- Pointwise equality at every invocation of publicCheck, including refusals
by the old publicCheck. This uses sufficiency; a global converse is separate. -/
theorem reached_check_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true)
    (c : PublicChallenges7) (reached : CheckReached s c) :
    (quickModel s).publicCheck c = s.publicCheck c := by
  rw [sufficient c reached]
  exact Bool.and_eq_true.mpr reached

theorem post_query_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true) :
    postQuery21 (quickModel s) = postQuery21 s := by
  funext c p
  by_cases ht : s.traceGuard c = true
  · by_cases hg : s.guard4 c = true
    · simp only [postQuery21, quickModel, ht, hg, sufficient c ⟨ht,hg⟩,
        Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    · have hf : s.guard4 c = false := Bool.eq_false_iff.mpr hg
      simp only [postQuery21, quickModel, ht, hf, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
  · have hf : s.traceGuard c = false := Bool.eq_false_iff.mpr ht
    simp only [postQuery21, quickModel, hf, Bool.not_false, ↓reduceIte]

theorem finish_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true)
    (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) :
    finishAttempt21 (quickModel s) d pad rs o = finishAttempt21 s d pad rs o := by
  have hp := post_query_eq s sufficient
  simp only [quickModel] at hp
  simp only [finishAttempt21, backbone21, quickModel, hp]

theorem attempt_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true)
    (k : Nat) (store : Store) :
    attemptCode21 (quickModel s) k store = attemptCode21 s k store := by
  have hf := finish_eq s sufficient
  simp only [quickModel] at hf
  simp only [attemptCode21, backbone21, padding21, quickModel, hf]

theorem call_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true) :
    callCode21 (quickModel s) = callCode21 s := by
  funext n k store
  induction n generalizing k store with
  | zero => rfl
  | succ n ih => simp only [callCode21, attempt_eq s sufficient, ih]

theorem model_call_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true) :
    honestCallGuarded21 (quickModel s) = honestCallGuarded21 s := by
  funext store
  simp only [honestCallGuarded21, honestCall21, call_eq s sufficient,
    publicPrecheck21, precheckFailure21, quickModel]

/-- Equality also retains every occurrence label used by the native experiment. -/
theorem attempt_labelled_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true)
    (k : Nat) (store : Store) :
    attempt33 (quickModel s) k store = attempt33 s k store := by
  have hf := finish_eq s sufficient
  simp only [quickModel] at hf
  simp only [attempt33, backbone21, padding21, quickModel, hf]

theorem call_labelled_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true) :
    call33 (quickModel s) = call33 s := by
  funext n k store
  induction n generalizing k store with
  | zero => rfl
  | succ n ih => simp only [call33, attempt_labelled_eq s sufficient, ih]

theorem model_labelled_eq {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true) :
    guarded33 (quickModel s) = guarded33 s := by
  funext store
  simp only [guarded33, call_labelled_eq s sufficient,
    publicPrecheck21, precheckFailure21, quickModel]

/-- Any law of the complete program, with any input distribution and observer,
transports by equality. In particular, the oracle read tree is unchanged. -/
theorem output_law_eq {C D L : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true)
    (law : (Store → Program Bytes State CallResult21) → L) :
    law (honestCallGuarded21 (quickModel s)) = law (honestCallGuarded21 s) :=
  congrArg law (model_call_eq s sufficient)

#print axioms model_call_eq
#print axioms output_law_eq
end PTOP.QPC
