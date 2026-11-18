import AspisRR123SaltInputs

/-! An identical-until-bad theorem for an authored adaptive oracle program.
Logical salt cells are independent of the shared byte oracle. Lowering maps
those cells to the actual byte addresses. Both games STOP BEFORE a byte read
at any reserved salt address; this is the SeedGuess stopping game, not a
claim of independence after conditioning on the good event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round123
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I J A O : Type} [DecidableEq I] [DecidableEq J] [Fintype A] [Nonempty A]

def lower (f : I → J) : Program I A O → Program J A O
  | .done o => .done o
  | .ask i next => .ask (f i) (fun a => lower f (next a))

def lowerView (f : I → J) (r : View I A O) : View J A O :=
  (r.1.map (fun av => (f av.1,av.2)),r.2)

def Legal (allowed : I → Prop) : Program I A O → Prop
  | .done _ => True
  | .ask i next => allowed i ∧ ∀ a, Legal allowed (next a)

/-- Injectivity is needed only on queries the stopped game can make. -/
theorem lowering_law (f : I → J) (allowed : I → Prop)
    (injective : ∀ i j, allowed i → allowed j → f i = f j → i = j)
    (p : Program I A O) (legal : Legal allowed p)
    (t : Table I A) (u : Table J A)
    (related : ∀ i, allowed i → u (f i) = t i)
    (score : View J A O → ℚ) :
    lazyMean (lower f p) u score = lazyMean p t (fun r => score (lowerView f r)) := by
  induction p generalizing t u score with
  | done o => rfl
  | ask i next ih =>
    have here := related i legal.1
    have update : ∀ a j, allowed j → put u (f i) a (f j) = put t i a j := by
      intro a j hj
      by_cases eq : j = i
      · subst j; simp [put]
      · have neq : f j ≠ f i := fun h => eq (injective j i hj legal.1 h)
        simp [put,eq,neq,related j hj]
    cases hit : t i with
    | some a =>
      simp only [lower,lazyMean,here,hit]
      exact ih a (legal.2 a) t u related _
    | none =>
      simp only [lower,lazyMean,here,hit]
      apply mean_congr
      intro a
      exact ih a (legal.2 a) _ _ (update a) _

def stopped (bad : I → Prop) : Program I A O → Program I A (Option O)
  | .done o => .done (some o)
  | .ask i next => if bad i then .done none else .ask i (fun a => stopped bad (next a))

def stoppedView (bad : I → Prop) : View I A O → View I A (Option O)
  | ([],o) => ([],some o)
  | ((i,a)::tail,o) => if bad i then ([],none) else
      let r := stoppedView bad (tail,o)
      ((i,a)::r.1,r.2)

theorem stopped_legal (bad : I → Prop) (p : Program I A O) :
    Legal (fun i => ¬ bad i) (stopped bad p) := by
  induction p with
  | done o => trivial
  | ask i next ih =>
    by_cases h : bad i
    · simp [stopped,h,Legal]
    · simp only [stopped,if_neg h,Legal]
      exact ⟨h,ih⟩

theorem lazyMean_const (p : Program I A O) (t : Table I A) (c : ℚ) :
    lazyMean p t (fun _ => c) = c := by
  induction p generalizing t with
  | done o => rfl
  | ask i next ih =>
    cases hit : t i <;> simp [lazyMean,hit,ih,mean_const]

/-- Exact prefix and bad flag, under every complete-view test. No good-event
normalization, accepted-run restriction or discarded abort mass. -/
theorem stopping_law (bad : I → Prop) (p : Program I A O) (t : Table I A)
    (score : View I A (Option O) → ℚ) :
    lazyMean (stopped bad p) t score =
      lazyMean p t (fun r => score (stoppedView bad r)) := by
  induction p generalizing t score with
  | done o => rfl
  | ask i next ih =>
    by_cases h : bad i
    · simp only [stopped,if_pos h,lazyMean]
      cases hit : t i with
      | some a => simp [hit,stoppedView,h,lazyMean_const]
      | none => simp [hit,stoppedView,h,lazyMean_const,mean_const]
    · simp only [stopped,if_neg h,lazyMean]
      cases hit : t i with
      | some a => simpa only [hit,stoppedView,if_neg h] using ih a t
          (fun r => score ((i,a)::r.1,r.2))
      | none =>
        simp only [hit]
        apply mean_congr
        intro a
        simpa only [stoppedView,if_neg h] using ih a (put t i a)
          (fun r => score ((i,a)::r.1,r.2))

/-- Logical salt coordinate vs ordinary shared byte query. An honest other
read is also ordinary; frame separation proves it cannot trigger bad. -/
def physical {c : Nat} (address : Fin c → Bytes) : Sum (Fin c) Bytes → Bytes
  | .inl i => address i
  | .inr q => q

def GuessQuery {c : Nat} (address : Fin c → Bytes) : Sum (Fin c) Bytes → Prop
  | .inl _ => False
  | .inr q => ∃ i, address i = q

theorem physical_injective_off_guess {c : Nat} (address : Fin c → Bytes)
    (distinct : Function.Injective address) :
    ∀ i j, ¬ GuessQuery address i → ¬ GuessQuery address j →
      physical address i = physical address j → i = j := by
  intro i j hi hj eq
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (distinct eq)
    | inr q => exact False.elim (hj ⟨i,eq⟩)
  | inr q => cases j with
    | inl j => exact False.elim (hi ⟨j,eq.symm⟩)
    | inr r => exact congrArg Sum.inr eq

/-- Identical UNTIL SeedGuess. The ideal interpreter has independent uniform
salt cells (inl), with ordinary reads sharing one memoized byte table (inr).
The theorem allows adaptive choices, cache hits, retries and abort outputs.
Address inputs and code must be source-attached separately. -/
theorem identical_until_seedGuess {c : Nat} (address : Fin c → Bytes)
    (otherReads : List Bytes) (distinct : SaltInputsDistinct address otherReads)
    (p : Program (Sum (Fin c) Bytes) State O)
    (score : View Bytes State (Option O) → ℚ) :
    lazyMean (lower (physical address) (stopped (GuessQuery address) p))
      (fun _ => none) score =
    lazyMean (stopped (GuessQuery address) p) (fun _ => none)
      (fun r => score (lowerView (physical address) r)) := by
  exact lowering_law (physical address) (fun i => ¬ GuessQuery address i)
    (physical_injective_off_guess address distinct.1) _
    (stopped_legal _ p) _ _ (fun _ _ => rfl) score

/-- Stopping retains exactly the prefix before the first guessed address. -/
theorem stoppedView_bad_iff (bad : I → Prop) (r : View I A O) :
    (stoppedView bad r).2 = none ↔ ∃ av ∈ r.1, bad av.1 := by
  rcases r with ⟨log,o⟩
  induction log with
  | nil => simp [stoppedView]
  | cons av tail ih =>
    by_cases h : bad av.1 <;> simp [stoppedView,h,ih]

#print axioms lowering_law
#print axioms stopped_legal
#print axioms lazyMean_const
#print axioms stopping_law
#print axioms physical_injective_off_guess
#print axioms identical_until_seedGuess
#print axioms stoppedView_bad_iff
end AspisRR.Round123
end
