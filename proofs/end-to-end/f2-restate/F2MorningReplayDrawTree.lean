import F2MorningPublicRowDraw

/-! A counted replay with explicit KDF, refusal and selected-row nodes.
An eager tape supplies one full sample per call ordinal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend
open AspisE2E.F2Count
open AspisE2E.WitnessHardnessN1 (Key)

inductive DrawTree {m : Nat} (Coin : Type) (T : Fin m → Type) (R : Type) where
  | done : R → DrawTree Coin T R
  | skip : DrawTree Coin T R → DrawTree Coin T R
  | call : (j : Fin m) → (Coin → T j → DrawTree Coin T R) → DrawTree Coin T R
  | kdf : Point → (Key → DrawTree Coin T R) → DrawTree Coin T R

namespace DrawTree
variable {m : Nat} {Coin R S : Type} {T : Fin m → Type}

def map (f : R → S) : DrawTree Coin T R → DrawTree Coin T S
  | .done r => .done (f r)
  | .skip q => .skip (map f q)
  | .call j k => .call j fun c t => map f (k c t)
  | .kdf x k => .kdf x fun y => map f (k y)

/-- Every call ordinal counts, including a refusal. -/
def Fits (F : Point → Key) : DrawTree Coin T R → Nat → Prop
  | .done _, _ => True
  | .skip q, n => 0 < n ∧ Fits F q (n-1)
  | .call _ k, n => 0 < n ∧ ∀ c t, Fits F (k c t) (n-1)
  | .kdf q k, n => Fits F (k (F q)) n

abbrev CoinRow (Coin : Type) (T : Fin m → Type) := Coin × (∀ j, T j)

def eagerSeeds (wallet : Law Coin) (tape : ∀ j, Law (T j)) :
    Law (CoinRow Coin T) :=
  bind wallet (fun c => push (Multi.piLaw m T tape) (fun ts => (c,ts)))

/-- Replay consumes the chosen coordinate of an eager tape. A fallback
gives total semantics even when the caller supplies too few ordinals. -/
def eager (F : Point → Key) (fallback : CoinRow Coin T) :
    DrawTree Coin T R → (n : Nat) → (Fin n → CoinRow Coin T) → R × List Point
  | .done r, _, _ => (r,[])
  | .skip q, 0, t => eager F fallback q 0 t
  | .skip q, n+1, t => eager F fallback q n (Fin.tail t)
  | .call j k, 0, t => eager F fallback (k fallback.1 (fallback.2 j)) 0 t
  | .call j k, n+1, t => eager F fallback (k (t 0).1 ((t 0).2 j)) n (Fin.tail t)
  | .kdf q k, n, t =>
    let z := eager F fallback (k (F q)) n t
    (z.1,q :: z.2)

/-- Sample only when the actual driver reaches an allowed call.
The KDF trace records all explicit KDF nodes in their original order. -/
def selected (F : Point → Key) (wallet : Law Coin) (tape : ∀ j, Law (T j)) :
    DrawTree Coin T R → Law (R × List Point)
  | .done r => point (r,[])
  | .skip q => selected F wallet tape q
  | .call j k => bind wallet (fun c => bind (tape j) (fun t => selected F wallet tape (k c t)))
  | .kdf q k => push (selected F wallet tape (k (F q))) (fun z => (z.1,q :: z.2))

/-- Exact distribution of the replay result and its KDF trace.
The comparison uses no assumption on the KDF answering function. -/
theorem eager_expectation (F : Point → Key) (fallback : CoinRow Coin T)
    (wallet : Law Coin) (tape : ∀ j, Law (T j)) (p : DrawTree Coin T R)
    (n : Nat) (h : p.Fits F n) (test : R × List Point → ℚ) :
    expectation (tapeLaw (eagerSeeds wallet tape) n) (fun t => test (eager F fallback p n t)) =
      expectation (selected F wallet tape p) test := by
  induction p generalizing n test with
  | done r =>
    rw [show (fun t => test (eager F fallback (.done r) n t)) = (fun _ => test (r,[])) from rfl]
    simp only [expectation_const, selected, expectation_point]
  | skip q ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ h.1).elim
    | succ n =>
      simp only [tapeLaw, expectation_bind, expectation_push, eager, Fin.tail_cons, selected]
      simp only [ih n h.2, expectation_const]
  | call j k ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ h.1).elim
    | succ n =>
      simp only [tapeLaw, eagerSeeds, expectation_bind, expectation_push, eager,
        Fin.cons_zero, Fin.tail_cons, selected]
      apply congrArg (expectation wallet)
      funext c
      refine Eq.trans ?_ (Multi.piLaw_coordinate m T tape j
        (fun t => expectation (selected F wallet tape (k c t)) test))
      apply congrArg (expectation (Multi.piLaw m T tape))
      funext t
      exact ih c (t j) n (h.2 c (t j)) test
  | kdf q k ih =>
    simp only [eager, selected, expectation_push]
    exact ih (F q) n h (fun z => test (z.1,q :: z.2))

end DrawTree

#print axioms DrawTree.eager_expectation
end AspisE2E.F2Morning.Probe
