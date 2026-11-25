import Mathlib.Tactic

/-! Authored finite model. A sampled table is a deferred-sampling oracle with
consistent repeated reads. The split changes only the observer's table.
The last example isolates why non-reconstruction is weaker than conditional
unpredictability; it is not an instance of the inspected prover. -/
noncomputable section
namespace PTOP.OracleSplit
open scoped BigOperators

variable {A B : Type*}

def split (hid : A → Prop) [DecidablePred hid] (h fresh : A → B) : A → B :=
  fun a => if hid a then fresh a else h a

/-- The observer's next address can depend on every previous answer. -/
def answers (h : A → B) (next : List B → A) : ℕ → List B
  | 0 => []
  | n+1 => let t := answers h next n; t ++ [h (next t)]

/-- Fix the complete prover run first, including y and its retrospective hid.
No condition is imposed on how that run computed hid. This is the deterministic
adaptive trace lemma only; it does not identify a fresh-sampling G law. -/
theorem same_trace_off_hit (hid : A → Prop) [DecidablePred hid]
    (h fresh : A → B) (next : List B → A) (n : ℕ)
    (avoid : ∀ k < n, ¬hid (next (answers (split hid h fresh) next k))) :
    answers h next n = answers (split hid h fresh) next n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun k hk => avoid k (Nat.lt_succ_of_lt hk))
    simp only [answers, hp]
    rw [split, if_neg (avoid n (Nat.lt_succ_self n))]

/-- The public output is literally shared; it is never reprogrammed. -/
theorem same_joint_off_hit {Y : Type*} (y : Y) (hid : A → Prop)
    [DecidablePred hid] (h fresh : A → B) (next : List B → A) (n : ℕ)
    (avoid : ∀ k < n, ¬hid (next (answers (split hid h fresh) next k))) :
    (y, answers h next n) = (y, answers (split hid h fresh) next n) := by
  rw [same_trace_off_hit hid h fresh next n avoid]

/- A uniform two-bit operand s has publication y=s.1. Neither y value
reconstructs s. A single post-query (y,false) guesses s with probability 1/2,
not its unconditional maximum atom 1/4. There is one operand, no alias,
and the prover/publication is identical on both sides of the split. -/
def publication (s : Bool × Bool) : Bool := s.1
def guess (y : Bool) : Bool × Bool := (y, false)
def hitMass : ℚ :=
  ∑ a : Bool, ∑ b : Bool,
    if guess (publication (a,b)) = (a,b) then (1/4:ℚ) else 0

theorem not_reconstructible :
    ¬∃ recover : Bool → Bool × Bool, ∀ s, recover (publication s) = s := by
  rintro ⟨recover, hr⟩
  have h0 := hr (false, false)
  have h1 := hr (false, true)
  have he : (false, false) = (false, true) := h0.symm.trans h1
  cases he

theorem one_query_hit : hitMass = 1/2 := by
  norm_num [hitMass, guess, publication, Fintype.sum_bool]

theorem marginal_atom_bound_insufficient :
    ¬hitMass ≤ (1:ℚ) * 1 * (1/4) := by
  rw [one_query_hit]
  norm_num

#print axioms same_trace_off_hit
#print axioms same_joint_off_hit
#print axioms not_reconstructible
#print axioms one_query_hit
#print axioms marginal_atom_bound_insufficient
end PTOP.OracleSplit
