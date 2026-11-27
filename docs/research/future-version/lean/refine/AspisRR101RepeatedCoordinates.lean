import AspisRR100EarliestAudit

/-! Statement audit for the round-101 generic claim. Freshness of every
reserved ADDRESS at its first read does not imply distinct COORDINATES.
This is a symbolic counterexample to the unrestricted family statement,
not a counterexample to the Q22 event intersected with no Coll. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round101
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Repaired
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Read all remaining coordinates, keeping the scanner's first two inputs. -/
def discard (n : Nat) (a : I) (out : O) : Program I A O :=
  match n with
  | 0 => .done out
  | n+1 => .ask a (fun _ => discard n a out)

theorem discard_mean (n : Nat) (a : I) (out : O) (t : Table I A)
    (score : O → ℚ) :
    lazyMean (discard n a out) t (fun r => score r.2) = score out := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [discard,lazyMean]
    split
    · exact ih _
    · simpa only [ih] using mean_const (score out)

/-- Eight fixed coordinates, all naming the same initially absent address.
The scanner emits its first two received answers. No adaptivity is needed. -/
def repeatedEight (a : I) : Program I A (A × A) :=
  .ask a (fun x => .ask a (fun y => discard 6 a (x,y)))

def addressFamily (a : I) : Fin 8 → I := fun _ => a

omit [DecidableEq I] [Fintype A] [Nonempty A] in
/-- Every address in the family is absent before its (shared) first read. -/
theorem family_fresh (a : I) (t : Table I A) (fresh : t a = none) :
    ∀ b, t (addressFamily a b) = none := fun _ => fresh

omit [DecidableEq I] [Fintype A] [Nonempty A] in
/-- There really are eight reads, and every answer is the oracle's one value. -/
theorem repeatedEight_trace (a : I) (H : I → A) :
    (eval H (repeatedEight a)).1 = List.replicate 8 (a,H a) ∧
    (eval H (repeatedEight a)).2 = (H a,H a) := by
  simp [repeatedEight,discard,eval,List.replicate]

/-- Under the actual lazy interpreter the equality scanner succeeds surely.
This proof uses only one fresh step and cached-read semantics. -/
theorem repeated_mass (a : I) (t : Table I A) (fresh : t a = none) :
    lazyMean (repeatedEight a) t
      (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) = 1 := by
  simp only [repeatedEight,lazyMean,fresh]
  have step : ∀ x : A, lazyMean (discard 6 a (x,x)) (put t a x)
      (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) = 1 := by
    intro x
    simpa using discard_mean 6 a (x,x) (put t a x)
      (fun p => if p.1 = p.2 then (1 : ℚ) else 0)
  simpa [put,step] using (mean_const (X := A) (1 : ℚ))

/-- With independent coordinates, the same scanner has mass 1/card(A).
The unused six coordinates integrate to one. No finite enumeration occurs. -/
theorem independent_mass :
    mean (fun x : A => mean (fun y : A =>
      if x = y then (1 : ℚ) else 0)) = 1 / (Fintype.card A : ℚ) := by
  have inner : ∀ x : A, mean (fun y : A =>
      if x = y then (1 : ℚ) else 0) = 1 / (Fintype.card A : ℚ) := by
    intro x
    simp [mean]
  simp only [inner,mean_const]

/-- The actual eight-coordinate i.i.d. product law has the same mass.
Both resamplings are symbolic finite-oracle bijections. -/
theorem independent_eight_mass :
    mean (fun v : Fin 8 → A =>
      if v 0 = v 1 then (1 : ℚ) else 0) = 1 / (Fintype.card A : ℚ) := by
  calc
    _ = mean (fun x : A => mean (fun H : Fin 8 → A =>
        if x = H 1 then (1 : ℚ) else 0)) := by
      rw [resample_cell (0 : Fin 8)]
      apply mean_congr
      intro x
      apply mean_congr
      intro H
      simp
    _ = mean (fun x : A => mean (fun y : A => mean (fun _ : Fin 8 → A =>
        if x = y then (1 : ℚ) else 0))) := by
      apply mean_congr
      intro x
      rw [resample_cell (1 : Fin 8)]
      apply mean_congr
      intro y
      apply mean_congr
      intro H
      simp
    _ = _ := by simpa only [mean_const] using (independent_mass (A := A))

/-- Strict failure of domination for any nontrivial finite answer carrier.
Freshness is exactly an initially absent address, not a cached initial value.
The finite containment set can be {true}: the scanner returns equality. -/
theorem unrestricted_family_domination_false (a : I) (t : Table I A)
    (fresh : t a = none) (nontrivial : 1 < Fintype.card A) :
    ¬ (lazyMean (repeatedEight a) t
      (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) ≤
      mean (fun v : Fin 8 → A =>
        if v 0 = v 1 then (1 : ℚ) else 0)) := by
  rw [repeated_mass a t fresh,independent_eight_mass]
  have card : (1 : ℚ) < Fintype.card A := by exact_mod_cast nontrivial
  exact not_le_of_gt ((div_lt_one (lt_trans zero_lt_one card)).mpr card)

/-- The existing conditional honest-call law is satisfiable simultaneously
with this counterexample in adversary-continuation semantics. It cannot
repair coordinate aliasing by imposing an adversary query-order restriction. -/
theorem law_and_counterexample (a : I) (nontrivial : 1 < Fintype.card A) :
    ConditionalTableLawFixed (abortSimulator ()) 1 (abortCode ()) ∧
    ¬ (lazyMean (repeatedEight (A := A) a) (fun _ => none)
      (fun r => if r.2.1 = r.2.2 then (1 : ℚ) else 0) ≤
      mean (fun v : Fin 8 → A =>
        if v 0 = v 1 then (1 : ℚ) else 0)) :=
  ⟨abort_joint_law (),unrestricted_family_domination_false a _ rfl nontrivial⟩

/-- A closed, satisfiable two-answer witness; no Prop hypothesis remains. -/
theorem two_answer_counterexample :
    ConditionalTableLawFixed (abortSimulator ()) 1 (abortCode ()) ∧
    ¬ (lazyMean (repeatedEight (A := Fin 2) ()) (fun _ => none)
      (fun r => @ite ℚ (r.2.1 = r.2.2) (Classical.propDecidable _) 1 0) ≤
      mean (fun v : Fin 8 → Fin 2 =>
        @ite ℚ (v 0 = v 1) (Classical.propDecidable _) 1 0)) :=
  law_and_counterexample (I := Unit) (A := Fin 2) ()
    (by simp only [Fintype.card_fin]; omega)

/-- Candidate missing structural condition, stated only as a Prop.
Not assumed by a theorem claiming the requested domination. -/
def DistinctReservedCoordinates (address : Fin 8 → I) : Prop :=
  Function.Injective address

omit [DecidableEq I] in
theorem repeated_not_distinct (a : I) :
    ¬ DistinctReservedCoordinates (addressFamily a) := by
  intro distinct
  have impossible : (0 : Fin 8) = 1 := distinct rfl
  have := congrArg Fin.val impossible
  omega

#print axioms discard_mean
#print axioms family_fresh
#print axioms repeatedEight_trace
#print axioms repeated_mass
#print axioms independent_mass
#print axioms independent_eight_mass
#print axioms unrestricted_family_domination_false
#print axioms law_and_counterexample
#print axioms two_answer_counterexample
#print axioms repeated_not_distinct
end AspisRR.Round101
end
