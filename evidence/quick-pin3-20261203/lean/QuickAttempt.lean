import ComposeInterface21P

/-! One-attempt and retry-loop equivalence for the quick prover (`NonDegenerateCheck`).

Comparing:
- `quickNDModel s ndCheck := { s with publicCheck := ndCheck }` (the quick model prover,
  where `CoreCheck` / `specPassT` is replaced by `ndCheck`, e.g. `NonDegenerateCheck`),
- `defaultWithND s ndCheck := { s with guard4 := fun c => s.guard4 c && ndCheck c }`
  (the default model prover keeping `s.publicCheck`, with `ndCheck` folded into `guard4`).

Under `sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
s.publicCheck c = true` (discharged by `source_issued_guards_NonDegenerate_imply_specPassT`):
1. One attempt (`attemptCode21`): identical oracle read trace, identical updated store,
   and equivalent attempt outcome (`AttemptOutcomeEquiv`: equal unless both `.refused _`).
2. Retry loop (`callCode21`) and guarded call (`honestCallGuarded21`): identical oracle
   read trace, identical final store, and identical `CallOutcome21` pointwise for every
   oracle `H` and store. Zero error event and zero probability loss. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.Quick

open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Quick model prover: replaces `publicCheck` by `ndCheck` (e.g. `NonDegenerateCheck`). -/
def quickNDModel {C D : Type} (s : CallInputs21 C D) (ndCheck : PublicChallenges7 → Bool) :
    CallInputs21 C D :=
  { s with publicCheck := ndCheck }

/-- Default model prover with `ndCheck` folded into `guard4`, keeping `s.publicCheck`. -/
def defaultWithND {C D : Type} (s : CallInputs21 C D) (ndCheck : PublicChallenges7 → Bool) :
    CallInputs21 C D :=
  { s with guard4 := fun c => s.guard4 c && ndCheck c }

/-- Attempt-outcome equivalence: agrees on every terminal and published outcome, and
identifies all refusal reasons (which trigger identical retry behavior in `callCode21`). -/
def AttemptOutcomeEquiv : AttemptOutcome21 → AttemptOutcome21 → Prop
  | .refused _, .refused _ => True
  | .terminal t1, .terminal t2 => t1 = t2
  | .published p1, .published p2 => p1 = p2
  | _, _ => False

theorem AttemptOutcomeEquiv.refl (o : AttemptOutcome21) : AttemptOutcomeEquiv o o := by
  cases o <;> simp [AttemptOutcomeEquiv]

theorem postQuery21_quickND_equiv {C D : Type} (s : CallInputs21 C D)
    (ndCheck : PublicChallenges7 → Bool)
    (sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
      s.publicCheck c = true)
    (c : PublicChallenges7) (p : Publication) :
    AttemptOutcomeEquiv
      (postQuery21 (quickNDModel s ndCheck) c p)
      (postQuery21 (defaultWithND s ndCheck) c p) := by
  by_cases ht : s.traceGuard c = true
  · by_cases hg : s.guard4 c = true
    · by_cases hnd : ndCheck c = true
      · have hpc : s.publicCheck c = true := sufficient c ht hg hnd
        simp [postQuery21, quickNDModel, defaultWithND, ht, hg, hnd, hpc, AttemptOutcomeEquiv]
      · have hndf : ndCheck c = false := Bool.eq_false_iff.mpr hnd
        simp [postQuery21, quickNDModel, defaultWithND, ht, hg, hndf, AttemptOutcomeEquiv]
    · have hgf : s.guard4 c = false := Bool.eq_false_iff.mpr hg
      simp [postQuery21, quickNDModel, defaultWithND, ht, hgf, AttemptOutcomeEquiv]
  · have htf : s.traceGuard c = false := Bool.eq_false_iff.mpr ht
    simp [postQuery21, quickNDModel, defaultWithND, htf, AttemptOutcomeEquiv]

theorem finishAttempt21_quickND_store_eq {C D : Type} (s : CallInputs21 C D)
    (ndCheck : PublicChallenges7 → Bool)
    (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) :
    (finishAttempt21 (quickNDModel s ndCheck) d pad rs o).store =
      (finishAttempt21 (defaultWithND s ndCheck) d pad rs o).store := rfl

theorem finishAttempt21_quickND_outcome_equiv {C D : Type} (s : CallInputs21 C D)
    (ndCheck : PublicChallenges7 → Bool)
    (sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
      s.publicCheck c = true)
    (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) :
    AttemptOutcomeEquiv
      (finishAttempt21 (quickNDModel s ndCheck) d pad rs o).outcome
      (finishAttempt21 (defaultWithND s ndCheck) d pad rs o).outcome := by
  unfold finishAttempt21
  dsimp only [backbone21, quickNDModel, defaultWithND]
  split <;> try exact AttemptOutcomeEquiv.refl _
  split <;> try exact AttemptOutcomeEquiv.refl _
  split <;> try exact AttemptOutcomeEquiv.refl _
  split <;> try exact AttemptOutcomeEquiv.refl _
  split <;> try exact AttemptOutcomeEquiv.refl _
  split <;> try exact AttemptOutcomeEquiv.refl _
  split <;> try exact AttemptOutcomeEquiv.refl _
  exact postQuery21_quickND_equiv s ndCheck sufficient _ _

/-- One-attempt equivalence: identical oracle reads, identical store, equivalent outcome. -/
theorem attemptCode21_quickND_eval {C D : Type} (s : CallInputs21 C D)
    (ndCheck : PublicChallenges7 → Bool)
    (sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
      s.publicCheck c = true)
    (H : Hash) (k : Nat) (store : Store) :
    let r1 := eval H (attemptCode21 (quickNDModel s ndCheck) k store)
    let r2 := eval H (attemptCode21 (defaultWithND s ndCheck) k store)
    r1.1 = r2.1 ∧ r1.2.store = r2.2.store ∧ AttemptOutcomeEquiv r1.2.outcome r2.2.outcome := by
  dsimp only [attemptCode21, backbone21, padding21, quickNDModel, defaultWithND]
  simp only [eval_bind, record_eval, eval]
  refine ⟨rfl, rfl, ?_⟩
  exact finishAttempt21_quickND_outcome_equiv s ndCheck sufficient _ _ _ _

/-- Retry-loop equivalence: identical oracle reads, identical final store, and identical
`CallOutcome21` for every `n`, `k`, `store`, and oracle `H`. -/
theorem callCode21_quickND_eval {C D : Type} (s : CallInputs21 C D)
    (ndCheck : PublicChallenges7 → Bool)
    (sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
      s.publicCheck c = true)
    (H : Hash) (n k : Nat) (store : Store) :
    let z1 := eval H (callCode21 (quickNDModel s ndCheck) n k store)
    let z2 := eval H (callCode21 (defaultWithND s ndCheck) n k store)
    z1.1 = z2.1 ∧ z1.2.store = z2.2.store ∧ z1.2.outcome = z2.2.outcome := by
  induction n generalizing k store with
  | zero =>
    simp [callCode21, eval]
  | succ n ih =>
    simp only [callCode21, eval_bind, record_eval]
    have ha := attemptCode21_quickND_eval s ndCheck sufficient H k store
    rcases ha with ⟨hreads, hstore, hout⟩
    set r1 := eval H (attemptCode21 (quickNDModel s ndCheck) k store)
    set r2 := eval H (attemptCode21 (defaultWithND s ndCheck) k store)
    cases ho1 : r1.2.outcome with
    | refused ref1 =>
      rw [ho1] at hout
      cases ho2 : r2.2.outcome with
      | refused ref2 =>
        simp only [eval_bind, eval, prependAttempt21]
        have htail := ih (k + 1) r1.2.store
        rw [← hstore]
        exact ⟨by rw [hreads, htail.1], htail.2.1, htail.2.2⟩
      | terminal _ => rw [ho2] at hout; exact False.elim hout
      | published _ => rw [ho2] at hout; exact False.elim hout
    | terminal t1 =>
      rw [ho1] at hout
      cases ho2 : r2.2.outcome with
      | refused _ => rw [ho2] at hout; exact False.elim hout
      | terminal t2 =>
        rw [ho2] at hout
        subst hout
        simp only [eval, terminalCall21, terminalOutcome21, ho1, ho2, hreads, hstore, and_self]
      | published _ => rw [ho2] at hout; exact False.elim hout
    | published p1 =>
      rw [ho1] at hout
      cases ho2 : r2.2.outcome with
      | refused _ => rw [ho2] at hout; exact False.elim hout
      | terminal _ => rw [ho2] at hout; exact False.elim hout
      | published p2 =>
        rw [ho2] at hout
        subst hout
        simp only [eval, terminalCall21, terminalOutcome21, ho1, ho2, hreads, hstore, and_self]

/-- Guarded-call equivalence: identical oracle reads, final store, and `CallOutcome21`. -/
theorem honestCallGuarded21_quickND_eval {C D : Type} (s : CallInputs21 C D)
    (ndCheck : PublicChallenges7 → Bool)
    (sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
      s.publicCheck c = true)
    (H : Hash) (store : Store) :
    let z1 := eval H (honestCallGuarded21 (quickNDModel s ndCheck) store)
    let z2 := eval H (honestCallGuarded21 (defaultWithND s ndCheck) store)
    z1.1 = z2.1 ∧ z1.2.store = z2.2.store ∧ z1.2.outcome = z2.2.outcome := by
  unfold honestCallGuarded21 honestCall21
  change (let z1 := eval H (if publicPrecheck21 s then callCode21 (quickNDModel s ndCheck) 8 0 store
      else .done ⟨store, precheckFailure21 s, []⟩)
    let z2 := eval H (if publicPrecheck21 s then callCode21 (defaultWithND s ndCheck) 8 0 store
      else .done ⟨store, precheckFailure21 s, []⟩)
    z1.1 = z2.1 ∧ z1.2.store = z2.2.store ∧ z1.2.outcome = z2.2.outcome)
  by_cases hp : publicPrecheck21 s = true
  · simp only [hp, ↓reduceIte]
    exact callCode21_quickND_eval s ndCheck sufficient H 8 0 store
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, eval, and_self]

#print axioms postQuery21_quickND_equiv
#print axioms attemptCode21_quickND_eval
#print axioms callCode21_quickND_eval
#print axioms honestCallGuarded21_quickND_eval

end PTOP.Quick
end
