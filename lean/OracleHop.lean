import Mathlib.Tactic

/-! Authored finite counterexample to the proposed hidden-operand-only hop.
This is an obstacle record, not the requested oracle-hop bound.

At a fresh secret address s, the real lazy cache samples a fair bit b.
The ideal cache is programmed to a separately sampled fair bit c.
The same prover publishes (c, read(s)) in both experiments. Each individual
oracle answer is uniform. The seed s is independent of the whole public view.
There are no observer queries, prior queries, or pairs of prover operands.
Nevertheless the public event `first = second` distinguishes the experiments.

A valid identical-until-bad theorem needs a JOINT coupling of public output
and cache, preserving all observable output until bad. Hiddenness alone does
not supply that condition. This example does not instantiate the source game.
-/
noncomputable section
namespace PTOP.OracleHop
open scoped BigOperators

variable {Address : Type*} [DecidableEq Address]

def lazyRead (cache : Address → Option Bool) (a : Address) (fresh : Bool) :
    Bool × (Address → Option Bool) :=
  match cache a with
  | some b => (b, cache)
  | none => (fresh, Function.update cache a (some fresh))

theorem cached_answer_retained (cache : Address → Option Bool)
    (a : Address) (b fresh : Bool) (h : cache a = some b) :
    (lazyRead cache a fresh).1 = b := by
  simp [lazyRead, h]

theorem fresh_answer (a : Address) (b : Bool) :
    (lazyRead (fun _ => none) a b).1 = b := by
  simp [lazyRead]

/-- Both experiments run the same prover; only the fresh hidden cache answer
changes. c and b are independent fair bits. The address may have ANY positive
finite uniform domain, including Fin (2^k); its value never enters the view. -/
def realView (s : Address) (c b : Bool) : Bool × Bool :=
  (c, (lazyRead (fun _ => none) s b).1)
def idealView (s : Address) (c _b : Bool) : Bool × Bool :=
  (c, (lazyRead (fun _ => none) s c).1)

/-- Exact probability of equality under the four equiprobable coin pairs. -/
def eventMass (view : Bool → Bool → Bool × Bool) : ℚ :=
  ∑ c : Bool, ∑ b : Bool, if (view c b).1 = (view c b).2 then (1/4:ℚ) else 0

theorem seed_independent (s t : Address) :
    realView s = realView t ∧ idealView s = idealView t := by
  constructor <;> funext c b <;> simp [realView, idealView, lazyRead]

theorem real_event (s : Address) : eventMass (realView s) = 1/2 := by
  norm_num [eventMass, realView, lazyRead, Fintype.sum_bool]

theorem ideal_event (s : Address) : eventMass (idealView s) = 1 := by
  norm_num [eventMass, idealView, lazyRead, Fintype.sum_bool]

/-- This is an event-distance lower bound; no choice of TV convention is
needed. Any statistical distance bounding every event gap is at least 1/2. -/
theorem event_gap (s : Address) :
    |eventMass (realView s) - eventMass (idealView s)| = 1/2 := by
  rw [real_event, ideal_event]
  norm_num

/-- Empty observer tape, empty prior cache, and exactly one prover operand:
all three requested bad-event clauses are false. -/
def bad (_s : Address) (_c _b : Bool) : Prop := False

omit [DecidableEq Address] in
theorem no_bad (s : Address) (c b : Bool) : ¬bad s c b := by
  simp [bad]

/-- With Q=0, N_hidden=N=1 the requested counting numerator is zero,
for every k. This is not an entropy defect or a collision assumption. -/
theorem zero_budget (k : ℕ) :
    ((0 * 1 + Nat.choose 1 2 : ℕ) : ℚ) / (2:ℚ)^k = 0 := by
  simp

theorem hidden_answers_alone_insufficient (s : Address) :
    ¬ (|eventMass (realView s) - eventMass (idealView s)| ≤ (0:ℚ)) := by
  rw [event_gap]
  norm_num

#print axioms cached_answer_retained
#print axioms fresh_answer
#print axioms seed_independent
#print axioms real_event
#print axioms ideal_event
#print axioms event_gap
#print axioms no_bad
#print axioms zero_budget
#print axioms hidden_answers_alone_insufficient
end PTOP.OracleHop
