import AspisGenericGuessingView

/-! Fresh-tape DESIGN port, on the existing RR Program. No PrivacyGame import.
The complete run log is retained. No actual RR event inclusion is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round139
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type}

/-- Every ask advances the tape position; shared reads use H. Non-shared
reads NEVER consult a memo table, including a repeated input. -/
def fresh (shared : I → Prop) (H : I → A) (u : Nat → A) :
    Program I A O → Nat → View I A O
  | .done o, _ => ([],o)
  | .ask i next, j =>
      let a := if shared i then H i else u j
      let r := fresh shared H u (next a) (j+1)
      ((i,a)::r.1,r.2)

/-- Port to the existing memoised-program law: fresh coordinates have distinct
addresses even when the underlying honest input repeats. -/
def tapeProgram (shared : I → Prop) : Program I A O → Nat →
    Program (Sum I Nat) A (View I A O)
  | .done o, _ => .done ([],o)
  | .ask i next, j => .ask (if shared i then Sum.inl i else Sum.inr j)
      (fun a => prefix i a (tapeProgram shared (next a) (j+1)))
where
  prefix (i : I) (a : A) : Program (Sum I Nat) A (View I A O) →
      Program (Sum I Nat) A (View I A O)
    | .done r => .done ((i,a)::r.1,r.2)
    | .ask x k => .ask x (fun b => prefix i a (k b))

private theorem eval_prefix (i : I) (a : A) (p : Program (Sum I Nat) A (View I A O))
    (h : Sum I Nat → A) :
    (eval h (tapeProgram.prefix i a p)).2 =
      ((i,a)::(eval h p).2.1,(eval h p).2.2) := by
  induction p with
  | done r => rfl
  | ask x k ih => exact ih (h x)

theorem tape_execution (shared : I → Prop) (H : I → A) (u : Nat → A)
    (p : Program I A O) (j : Nat) :
    (eval (Sum.elim H u) (tapeProgram shared p j)).2 = fresh shared H u p j := by
  induction p generalizing j with
  | done o => rfl
  | ask i next ih =>
      simp only [tapeProgram,eval]
      rw [eval_prefix]
      by_cases hs : shared i <;> simp [hs,fresh,ih]

/-- H0 -> H1: exact lazy sampling for the WHOLE causal program, including
observer prefix, retained state and suffix when encoded in its output. -/
theorem hop01 [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
    (p : Program I A O) (test : View I A O → ℚ) :
    mean (fun H => test (eval H p)) = lazyMean p (fun _ => none) test :=
  empty_oracle_law p test

/-- Last-answer table reconstructed from the full fresh honest log. -/
def cache [DecidableEq I] (log : List (I × A)) : Table I A :=
  log.foldl (fun t r => put t r.1 r.2) (fun _ => none)

def Alias (shared : I → Prop) (log : List (I × A)) : Prop :=
  ¬(log.filter (fun r => ¬shared r.1)).map Prod.fst |>.Nodup

def PreAny (shared : I → Prop) (pre honest : List (I × A)) : Prop :=
  ∃ i a b, (i,a) ∈ honest ∧ ¬shared i ∧ (i,b) ∈ pre

/-- Restoring H, rather than a new independent oracle, is essential. -/
def removed (det : O → I → Option A) (pi : O) (c : Table I A) (H : I → A) : I → A :=
  fun i => if (det pi i).isSome then complete c H i else H i

def programmed (det : O → I → Option A) (pi : O) (H : I → A) : I → A :=
  fun i => (det pi i).getD (H i)

def Hidden (shared : I → Prop) (det : O → I → Option A)
    (pi : O) (c : Table I A) (i : I) : Prop :=
  ¬shared i ∧ c i ≠ none ∧ det pi i = none

def touched (bad : I → Prop) (H : I → A) : Program I A O → Prop
  | .done _ => False
  | .ask i next => bad i ∨ touched bad H (next (H i))

/-- The port's deterministic identical-until-bad engine. -/
theorem off_run (bad : I → Prop) (H K : I → A) (p : Program I A O)
    (agree : ∀ i, ¬bad i → H i = K i) (off : ¬touched bad H p) :
    eval H p = eval K p := by
  induction p with
  | done o => rfl
  | ask i next ih =>
      have hi := agree i (fun h => off (Or.inl h))
      have ht : ¬touched bad H (next (H i)) := fun h => off (Or.inr h)
      simpa only [eval,← hi] using congrArg
        (fun r : View I A O => ((i,H i)::r.1,r.2)) (ih (H i) ht)

/-- Exact last-hop special case with no programmed publication coordinates.
This retains D1's baseline correlation; it is NOT the general T1/B1 hop. -/
theorem hop34_empty (pi : O) (c : Table I A) (H : I → A)
    (suffix : Program I A O) :
    eval (removed (fun _ _ => none) pi c H) suffix =
      eval (programmed (fun _ _ => none) pi H) suffix := rfl

/-- A fresh independent block and an arbitrary independent blind public view.
No actual-game transport or full-cache coverage premise is needed here.
Attaching the actual fresh publication to this blind view remains separate. -/
theorem fresh_block_guessing {V : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype V] (weight : V → ℚ) (nonnegative : ∀ v, 0 ≤ weight v)
    (normalized : ∑ v, weight v = 1) (B W : Nat)
    (choose : V → List A → Option A) (range : W < Fintype.card A) :
    (∑ v, weight v * mean (fun u : Fin B → A =>
      if AspisGeneric.hits (choose v) u W = true then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(Fintype.card A-(W:ℚ)) :=
  AspisGeneric.adaptive_guessing_view weight nonnegative normalized B W choose range

#print axioms tape_execution
#print axioms hop01
#print axioms off_run
#print axioms hop34_empty
#print axioms fresh_block_guessing
end AspisRR.Round139
