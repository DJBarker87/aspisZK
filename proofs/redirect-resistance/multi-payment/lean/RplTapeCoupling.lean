import RplLawSelection
import PublicTapeSelected

/-! Lift an oracle/one-seed coupling to an independent attempt tape. All other
attempts are retained, and every test remains joint with the oracle. -/
noncomputable section
namespace ManySpend.RplTape
open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open Classical
set_option autoImplicit false
variable {O S : Type}

def liftOne {n : Nat} (move : O × S → O × S) (k : Fin n)
    (z : O × (Fin n → S)) : O × (Fin n → S) :=
  let m := move (z.1,z.2 k)
  (m.1, replaceSeed z.2 k m.2)

private theorem replaceSeed_twice {n : Nat} (t : Fin n → S) (k : Fin n) (a b : S) :
    replaceSeed (replaceSeed t k a) k b = replaceSeed t k b := by
  funext j
  by_cases h : j = k <;> simp [replaceSeed,h]

theorem liftOne_other {n : Nat} (move : O × S → O × S) (k j : Fin n)
    (other : j ≠ k) (z : O × (Fin n → S)) : (liftOne move k z).2 j = z.2 j :=
  replaceSeed_other _ _ _ _ other

/-- The redundant coordinate in tapeLaw_selected is never read. -/
theorem liftOne_mass (olaw : Law O) (slaw : Law S) (n : Nat) (k : Fin n)
    (move : O × S → O × S)
    (mass : ∀ test : O × S → ℚ,
      expectation olaw (fun o => expectation slaw (fun s => test (move (o,s)))) =
        expectation olaw (fun o => expectation slaw (fun s => test (o,s))))
    (test : O × (Fin n → S) → ℚ) :
    expectation olaw (fun o => expectation (tapeLaw slaw n)
      (fun t => test (liftOne move k (o,t)))) =
    expectation olaw (fun o => expectation (tapeLaw slaw n) (fun t => test (o,t))) := by
  have resample (o : O) (f : O × (Fin n → S) → ℚ) :=
    tapeLaw_selected slaw n k (fun t => f (o,t))
  calc
    _ = expectation olaw (fun o => expectation (tapeLaw slaw n) (fun rest =>
      expectation slaw (fun s =>
        test ((move (o,s)).1, replaceSeed rest k (move (o,s)).2)))) := by
      apply congrArg (expectation olaw)
      funext o
      rw [tapeLaw_selected slaw n k]
      simp only [liftOne, replaceSeed_at, replaceSeed_twice]
    _ = expectation (tapeLaw slaw n) (fun rest => expectation olaw (fun o =>
      expectation slaw (fun s => test ((move (o,s)).1, replaceSeed rest k (move (o,s)).2)))) :=
      expectation_comm olaw (tapeLaw slaw n) _
    _ = expectation (tapeLaw slaw n) (fun rest => expectation olaw (fun o =>
      expectation slaw (fun s => test (o,replaceSeed rest k s)))) := by
      apply congrArg (expectation (tapeLaw slaw n))
      funext rest
      exact mass (fun z => test (z.1, replaceSeed rest k z.2))
    _ = expectation olaw (fun o => expectation (tapeLaw slaw n) (fun rest =>
      expectation slaw (fun s => test (o,replaceSeed rest k s)))) :=
      expectation_comm (tapeLaw slaw n) olaw _
    _ = _ := by
      apply congrArg (expectation olaw)
      funext o
      exact (resample o test).symm

end ManySpend.RplTape
end
#print axioms ManySpend.RplTape.liftOne_other
#print axioms ManySpend.RplTape.liftOne_mass
