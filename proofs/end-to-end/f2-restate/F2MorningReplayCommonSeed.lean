import F2MorningRandomizedDriverLaw
import F2MorningFiniteDrawOrdinal

/-! The randomness furnished to the counted algorithm can be common
across protocol tags. Only the selected law must have its exact marginal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend
open AspisE2E.F2Count AspisE2E.WitnessHardnessN1
open PTOP.AspisPrivacyCertificate50P (PC50)
open V1Close (PublicProtocol)

namespace DrawTree
variable {m : Nat} {Coin R : Type} {T : Fin m → Type}

/-- A tape whose rows may be coupled is enough. Independence across
ordinals is retained, and each ordinal reads at most one row. -/
theorem eager_coins_expectation (F : Point → Key) (fallback : CoinRow Coin T)
    (wallet : Law Coin) (tape : ∀ j, Law (T j)) (coins : Law (CoinRow Coin T))
    (hCoin : ∀ j (test : Coin → T j → ℚ),
      expectation coins (fun z => test z.1 (z.2 j)) =
        expectation wallet (fun c => expectation (tape j) (test c)))
    (p : DrawTree Coin T R) (n : Nat) (h : p.Fits F n) (test : R × List Point → ℚ) :
    expectation (tapeLaw coins n) (fun t => test (eager F fallback p n t)) =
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
      simp only [tapeLaw, expectation_bind, expectation_push, eager,
        Fin.cons_zero, Fin.tail_cons, selected]
      calc
        _ = expectation coins (fun z => expectation (selected F wallet tape (k z.1 (z.2 j))) test) := by
          congr 1
          funext z
          exact ih z.1 (z.2 j) n (h.2 _ _) test
        _ = _ := hCoin j (fun c r => expectation (selected F wallet tape (k c r)) test)
  | kdf q k ih =>
    simp only [eager, selected, expectation_push]
    exact ih (F q) n h (fun z => test (z.1,q :: z.2))
end DrawTree

def commonOrdinalLaw (D : Nat) [Nonempty (Fin D)] (wallet : Law PC50) :
    Law (PC50 × (Fin (4 * PTOP.CallLawPivot.K) → Fin D)) :=
  bind wallet (fun c => push (tapeLaw (uniformLaw (Fin D)) (4 * PTOP.CallLawPivot.K)) (Prod.mk c))

def fromCommonOrdinals {D m : Nat} {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} (P : Fin m → PublicProtocol pivot K E)
    (cover : ∀ j, (rowDraw (P j)).Covered D)
    (r : PC50 × (Fin (4 * PTOP.CallLawPivot.K) → Fin D)) : ReplayCoin P :=
  (r.1, fun j => FiniteDraw.fromOrdinals D (rowDraw (P j)) (cover j) r.2)

theorem commonOrdinal_coordinate {D m : Nat} [Nonempty (Fin D)]
    {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} (P : Fin m → PublicProtocol pivot K E)
    (cover : ∀ j, (rowDraw (P j)).Covered D)
    (wallet : Law PC50) (j : Fin m) (test : PC50 → Multi.TapeFor P j → ℚ) :
    expectation (push (commonOrdinalLaw D wallet) (fromCommonOrdinals P cover))
      (fun z => test z.1 (z.2 j)) =
    expectation wallet (fun c => expectation (Multi.rowTapeLaw P j) (test c)) := by
  simp only [commonOrdinalLaw, fromCommonOrdinals, expectation_push, expectation_bind]
  apply congrArg (expectation wallet)
  funext c
  rw [FiniteDraw.fromOrdinals_expectation, rowDraw_expectation]

#print axioms DrawTree.eager_coins_expectation
#print axioms commonOrdinal_coordinate
end AspisE2E.F2Morning.Probe
