import F2MorningCommonOrdinal

/-! Realize each bounded finite draw from a common tape. The tape source
is fixed before the challenged key or any selected row is known. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisE2E.F2Morning.Probe.FiniteDraw

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler

variable {A : Type}

/-- A symbolic common multiple for every response type in a draw
tree. No large support or cardinal is reduced by the proof. -/
def demand : {n : Nat} → FiniteDraw A n → Nat
  | _, .returnValue _ => 1
  | _, .uniform S finite _ k =>
    letI := finite
    Fintype.card S * ∏ x : S, demand (k x)

theorem demand_pos {n : Nat} (p : FiniteDraw A n) : 0 < demand p := by
  induction p with
  | returnValue => exact Nat.zero_lt_succ 0
  | uniform S finite someValue k ih =>
    letI := finite
    letI := someValue
    exact Nat.mul_pos Fintype.card_pos (Finset.prod_pos (fun x _ => ih x))

def Covered (D : Nat) : {n : Nat} → FiniteDraw A n → Prop
  | _, .returnValue _ => True
  | _, .uniform S finite _ k =>
    letI := finite
    Fintype.card S ∣ D ∧ ∀ x, Covered D (k x)

theorem covered_of_demand_dvd {D n : Nat} (p : FiniteDraw A n) (h : demand p ∣ D) : p.Covered D := by
  induction p with
  | returnValue => exact trivial
  | uniform S finite someValue k ih =>
    letI := finite
    letI := someValue
    refine ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) h, fun x => ih x ?_⟩
    apply Nat.dvd_trans _ h
    exact Nat.dvd_trans (Finset.dvd_prod_of_mem (fun y : S => demand (k y)) (Finset.mem_univ x))
      (Nat.dvd_mul_left _ _)

/-- Use one common ordinal per uniform request, after selecting its
conditional response domain. -/
def fromOrdinals (D : Nat) :
    {n : Nat} → (p : FiniteDraw A n) → p.Covered D → (Fin n → Fin D) → A
  | _, .returnValue a, _, _ => a
  | _, .uniform S finite _ k, h, tape =>
    letI := finite
    let x := ordinalUniform S h.1 (tape 0)
    fromOrdinals D (k x) (h.2 x) (Fin.tail tape)

theorem fromOrdinals_expectation (D : Nat) [Nonempty (Fin D)] {n : Nat}
    (p : FiniteDraw A n) (h : p.Covered D) (test : A → ℚ) :
    expectation (tapeLaw (uniformLaw (Fin D)) n) (fun t => test (fromOrdinals D p h t)) =
      expectation (eval p) test := by
  induction p with
  | returnValue => rfl
  | uniform S finite someValue k ih =>
    letI := finite
    letI := someValue
    simp only [tapeLaw, expectation_bind, expectation_push, fromOrdinals, Fin.cons_zero, Fin.tail_cons]
    calc
      _ = expectation (uniformLaw (Fin D)) (fun r =>
          expectation (eval (k (ordinalUniform S h.1 r))) test) := by
        congr 1
        funext r
        exact ih (ordinalUniform S h.1 r) (h.2 _)
      _ = expectation (uniformLaw S) (fun x => expectation (eval (k x)) test) :=
        ordinalUniform_expectation S D h.1 (fun x => expectation (eval (k x)) test)
      _ = _ := by simp only [eval, expectation_bind]

/-- A single public finite domain suffices for a whole finite menu
of possible row descriptions. No menu index goes into the draw. -/
def menuDemand {m n : Nat} {Row : Fin m → Type} (menu : ∀ j, FiniteDraw (Row j) n) : Nat :=
  ∏ j, demand (menu j)

theorem menuDemand_pos {m n : Nat} {Row : Fin m → Type} (menu : ∀ j, FiniteDraw (Row j) n) :
    0 < menuDemand menu :=
  Finset.prod_pos (fun j _ => demand_pos (menu j))

theorem menuDemand_covers {m n : Nat} {Row : Fin m → Type} (menu : ∀ j, FiniteDraw (Row j) n) (j : Fin m) :
    (menu j).Covered (menuDemand menu) :=
  covered_of_demand_dvd (menu j)
    (Finset.dvd_prod_of_mem (fun k => demand (menu k)) (Finset.mem_univ j))

#print axioms fromOrdinals_expectation
#print axioms menuDemand_covers
end AspisE2E.F2Morning.Probe.FiniteDraw
