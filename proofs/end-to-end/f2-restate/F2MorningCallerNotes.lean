import F2MorningTapeSplit

/-! Note-generation call scheduling in the checked-in browser demo. This
does not change the native F2 campaign or its outer draw. The call
continuation carries the shared entropy position and any other state. -/
set_option autoImplicit false
namespace AspisE2E.F2Morning

inductive NoteRole where
  | recipient
  | draftInput
  | change
  deriving DecidableEq

inductive NoteMode where
  | suppliedOwner
  | nativeOutputKey
  deriving DecidableEq

structure CallerNote where
  role : NoteRole
  mode : NoteMode
  value : Nat
  deriving DecidableEq

def browserSelfNote (role : NoteRole) (value : Nat) : CallerNote :=
  ⟨role, if value = 0 then .nativeOutputKey else .suppliedOwner, value⟩

/-- The recipient call appears before the JSON construction, then input
and change are evaluated in their source order. Asset 77 is fixed in
these demo call sites. -/
def browserNotesPlan (value pay fee : Nat) : List CallerNote :=
  [⟨.recipient, .suppliedOwner, pay⟩,
    browserSelfNote .draftInput value, browserSelfNote .change (value - pay - fee)]

def browserWithdrawPlan (cachedValue : Option Nat) (value : Nat) : List CallerNote :=
  if cachedValue = some value then [] else [browserSelfNote .change value]

structure CallerNotesResult (S E N : Type) where
  attempted : List CallerNote
  state : S
  result : Except E (List N)

def runCallerNotes {S E N : Type} (generate : CallerNote → S → Except E N × S) :
    List CallerNote → S → CallerNotesResult S E N
  | [], state => ⟨[], state, .ok []⟩
  | call :: remaining, state =>
    match generate call state with
    | (.error err, next) => ⟨[call], next, .error err⟩
    | (.ok note, next) =>
      let out := runCallerNotes generate remaining next
      ⟨call :: out.attempted, out.state, out.result.map (note :: ·)⟩

def callerNotesReached {S E N : Type} (generate : CallerNote → S → Except E N × S)
    (test : CallerNote → S → Prop) : List CallerNote → S → Prop
  | [], _ => True
  | call :: remaining, state =>
    test call state ∧
      match generate call state with
      | (.error _, _) => True
      | (.ok _, next) => callerNotesReached generate test remaining next

/-- Agreement along reached calls preserves the complete trace and state.
The continuation never sees the suffix after an earlier failed call. -/
theorem runCallerNotes_congr_reached {S E N : Type}
    (generate reference : CallerNote → S → Except E N × S) (plan : List CallerNote) (state : S)
    (h : callerNotesReached generate (fun call pos => generate call pos = reference call pos) plan state) :
    runCallerNotes generate plan state = runCallerNotes reference plan state := by
  induction plan generalizing state with
  | nil => rfl
  | cons call remaining ih =>
    obtain ⟨hCall, hRest⟩ := h
    simp only [runCallerNotes, ← hCall]
    cases hg : generate call state with
    | mk out next =>
      cases out with
      | error err => rfl
      | ok note =>
        rw [hg] at hRest
        dsimp only at hRest ⊢
        rw [ih next hRest]

theorem runCallerNotes_attempted_prefix {S E N : Type}
    (generate : CallerNote → S → Except E N × S) (plan : List CallerNote) (state : S) :
    (runCallerNotes generate plan state).attempted.IsPrefix plan := by
  induction plan generalizing state with
  | nil => simp [runCallerNotes]
  | cons call remaining ih =>
    cases h : generate call state with
    | mk out next =>
      cases out with
      | error err =>
        simp only [runCallerNotes, h]
        exact ⟨remaining, rfl⟩
      | ok note =>
        simp only [runCallerNotes, h]
        obtain ⟨tail, ht⟩ := ih next
        exact ⟨tail, congrArg (call :: ·) ht⟩

theorem runCallerNotes_success_trace {S E N : Type}
    (generate : CallerNote → S → Except E N × S) (plan : List CallerNote)
    (state : S) (notes : List N)
    (h : (runCallerNotes generate plan state).result = .ok notes) :
    (runCallerNotes generate plan state).attempted = plan := by
  induction plan generalizing state notes with
  | nil => rfl
  | cons call remaining ih =>
    cases hg : generate call state with
    | mk out next =>
      cases out with
      | error err => simp [runCallerNotes, hg] at h
      | ok note =>
        cases hr : (runCallerNotes generate remaining next).result with
        | error err =>
          simp only [runCallerNotes, hg, hr] at h
          change Except.error err = Except.ok notes at h
          cases h
        | ok ready =>
          simp only [runCallerNotes, hg, ih next ready hr]

inductive BrowserNotesFailure (E : Type) where
  | total
  | generation (err : E)

def runBrowserNotes {S E N : Type} (generate : CallerNote → S → Except E N × S)
    (value pay fee : Nat) (state : S) : CallerNotesResult S (BrowserNotesFailure E) N :=
  if value < pay + fee then ⟨[], state, .error .total⟩
  else
    let out := runCallerNotes generate (browserNotesPlan value pay fee) state
    ⟨out.attempted, out.state, out.result.mapError .generation⟩

theorem browserNotes_bad_total {S E N : Type} (generate : CallerNote → S → Except E N × S)
    (value pay fee : Nat) (state : S) (h : value < pay + fee) :
    runBrowserNotes generate value pay fee state = ⟨[], state, .error .total⟩ := by
  rw [runBrowserNotes, ite_eq_left h]

theorem browserNotes_recipient_failure {S E N : Type} (generate : CallerNote → S → Except E N × S)
    (value pay fee : Nat) (state after : S) (err : E) (hValue : pay + fee ≤ value)
    (h : generate ⟨.recipient, .suppliedOwner, pay⟩ state = (.error err, after)) :
    runBrowserNotes generate value pay fee state =
      ⟨[⟨.recipient, .suppliedOwner, pay⟩], after, .error (.generation err)⟩ := by
  rw [runBrowserNotes, ite_eq_right (Nat.not_lt.mpr hValue)]
  simp only [browserNotesPlan, runCallerNotes, h]
  rfl

theorem browserNotes_second_failure {S E N : Type} (generate : CallerNote → S → Except E N × S)
    (value pay fee : Nat) (state first after : S) (recipient : N) (err : E)
    (hValue : pay + fee ≤ value)
    (hR : generate ⟨.recipient, .suppliedOwner, pay⟩ state = (.ok recipient, first))
    (hI : generate (browserSelfNote .draftInput value) first = (.error err, after)) :
    runBrowserNotes generate value pay fee state =
      ⟨[⟨.recipient, .suppliedOwner, pay⟩, browserSelfNote .draftInput value],
        after, .error (.generation err)⟩ := by
  rw [runBrowserNotes, ite_eq_right (Nat.not_lt.mpr hValue)]
  simp only [browserNotesPlan, runCallerNotes, hR, hI]
  rfl

theorem browserNotes_attempted_le_three {S E N : Type}
    (generate : CallerNote → S → Except E N × S) (value pay fee : Nat) (state : S) :
    (runBrowserNotes generate value pay fee state).attempted.length ≤ 3 := by
  unfold runBrowserNotes
  split
  · simp
  · exact List.IsPrefix.length_le (runCallerNotes_attempted_prefix generate _ state)

theorem browserNotes_completed_three {S E N : Type}
    (generate : CallerNote → S → Except E N × S) (value pay fee : Nat) (state : S) (notes : List N)
    (h : (runBrowserNotes generate value pay fee state).result = .ok notes) :
    (runBrowserNotes generate value pay fee state).attempted = browserNotesPlan value pay fee := by
  unfold runBrowserNotes at h ⊢
  split at h
  next => cases h
  next hAmount =>
    rw [ite_eq_right hAmount]
    cases hp : (runCallerNotes generate (browserNotesPlan value pay fee) state).result with
    | error err =>
      change (runCallerNotes generate (browserNotesPlan value pay fee) state).result.mapError
        BrowserNotesFailure.generation = Except.ok notes at h
      rw [hp] at h
      cases h
    | ok ready => exact runCallerNotes_success_trace generate _ state ready hp

/-- The worker selects its input from existing wallet inventory. It uses
the generated recipient and change even though flow_notes also paid for
a synthetic input. -/
def browserPaymentInputs {N : Type} (selected recipient _syntheticInput change : N) : N × N × N :=
  (selected, recipient, change)

theorem browserPaymentInputs_synthetic_erased {N : Type} (selected recipient i j change : N) :
    browserPaymentInputs selected recipient i change = browserPaymentInputs selected recipient j change := rfl

theorem browserWithdraw_cached_plan (value : Nat) : browserWithdrawPlan (some value) value = [] := by
  simp [browserWithdrawPlan]

theorem browserWithdraw_fresh_plan (cache : Option Nat) (value : Nat) (h : cache ≠ some value) :
    browserWithdrawPlan cache value = [browserSelfNote .change value] := by
  simp [browserWithdrawPlan, h]

theorem browserNotes_two_per_row_limit_fails :
    ((List.replicate (2^20) (browserNotesPlan 2 1 0)).flatten).length > 2^21 := by
  rw [List.length_flatten]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  change 2^21 < 2^20 * 3
  norm_num

#print axioms runCallerNotes_attempted_prefix
#print axioms runCallerNotes_congr_reached
#print axioms browserNotes_recipient_failure
#print axioms browserNotes_second_failure
#print axioms browserNotes_completed_three
#print axioms browserPaymentInputs_synthetic_erased
#print axioms browserWithdraw_cached_plan
#print axioms browserNotes_two_per_row_limit_fails
end AspisE2E.F2Morning
