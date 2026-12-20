import F2MorningLazyRowTape

/-! A bounded description of the simulator's dependent finite draws.
The counter measures exact uniform draws on named finite types. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler

/-- Every branch performs the number of finite uniform requests in the
index. Dependent fibres are chosen only after the preceding reply. -/
inductive FiniteDraw (A : Type) : Nat → Type 1
  | returnValue (a : A) : FiniteDraw A 0
  | uniform {n : Nat} (S : Type) (finite : Fintype S) (someValue : Nonempty S)
      (next : S → FiniteDraw A n) : FiniteDraw A (n + 1)

namespace FiniteDraw

variable {A B : Type}

def eval : {n : Nat} → FiniteDraw A n → Law A
  | _, .returnValue a => point a
  | _, .uniform S finite someValue next =>
    bind (@uniformLaw S finite someValue) (fun a => eval (next a))

def thenDraw {m : Nat} (next : A → FiniteDraw B m) :
    {n : Nat} → FiniteDraw A n → FiniteDraw B (m + n)
  | _, .returnValue a => next a
  | _, .uniform S finite someValue k => .uniform S finite someValue (fun a => thenDraw next (k a))

theorem expectation_thenDraw {m n : Nat} (first : FiniteDraw A n) (next : A → FiniteDraw B m)
    (test : B → ℚ) :
    expectation (eval (thenDraw next first)) test =
      expectation (eval first) (fun a => expectation (eval (next a)) test) := by
  induction first with
  | returnValue a =>
    simp only [thenDraw, eval, expectation_point]
  | uniform S finite someValue k ih =>
    simp only [thenDraw, eval, expectation_bind, ih]

def dependent {T J : Type} {R F : T → Type}
    [Fintype T] [Fintype J] [∀ t, Fintype (R t)] [∀ t, Fintype (F t)]
    [Nonempty T] [Nonempty J] [∀ t, Nonempty (R t)] [∀ t, Nonempty (F t)] :
    FiniteDraw (DependentSeed T J R F) 4 :=
  .uniform T inferInstance inferInstance fun t =>
    .uniform (R t) inferInstance inferInstance fun r =>
      .uniform J inferInstance inferInstance fun j =>
        .uniform (F t) inferInstance inferInstance fun f =>
          .returnValue ⟨t,r,j,f⟩

theorem expectation_dependent {T J : Type} {R F : T → Type}
    [Fintype T] [Fintype J] [∀ t, Fintype (R t)] [∀ t, Fintype (F t)]
    [Nonempty T] [Nonempty J] [∀ t, Nonempty (R t)] [∀ t, Nonempty (F t)]
    (test : DependentSeed T J R F → ℚ) :
    expectation (eval dependent) test = expectation dependentLaw test := by
  simp only [dependent, eval, dependentLaw, expectation_bind, expectation_point, expectation_push]

def map (f : A → B) : {n : Nat} → FiniteDraw A n → FiniteDraw B n
  | _, .returnValue a => .returnValue (f a)
  | _, .uniform S finite someValue k => .uniform S finite someValue (fun a => map f (k a))

theorem expectation_map {n : Nat} (first : FiniteDraw A n) (f : A → B) (test : B → ℚ) :
    expectation (eval (map f first)) test = expectation (eval first) (fun a => test (f a)) := by
  induction first with
  | returnValue a =>
    simp only [map, eval, expectation_point]
  | uniform S finite someValue k ih =>
    simp only [map, eval, expectation_bind, ih]

def attempts (draw : FiniteDraw A 4) : (n : Nat) → FiniteDraw (Fin n → A) (4*n)
  | 0 => .returnValue Fin.elim0
  | n+1 => thenDraw (m := 4*n) (fun a => map (Fin.cons a) (attempts draw n)) draw

theorem expectation_attempts (draw : FiniteDraw A 4) (n : Nat) (test : (Fin n → A) → ℚ) :
    expectation (eval (attempts draw n)) test = expectation (tapeLaw (eval draw) n) test := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [attempts, expectation_thenDraw, expectation_map, tapeLaw, expectation_bind,
      expectation_push, ih]

end FiniteDraw

#print axioms FiniteDraw.expectation_dependent
#print axioms FiniteDraw.expectation_attempts
end AspisE2E.F2Morning.Probe
