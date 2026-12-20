import F2NightEncoderClose

/-! Materialize each metered distance-filter lane once and retain the exact bank. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower AspisRRFastDec
open CompPoly CompPoly.GuruswamiSudan
open scoped BigOperators

attribute [local irreducible] countEncoderClose countClose rootLane materializeRootBank

def packEncoderCloseBank (W : Fin 29 → InitialWord WideExact) (out : RootBank) :
    CloseBank × Nat :=
  let lanes := fun lane => countEncoderClose (W lane) ((rootLane out lane).1.getD [])
  (⟨Array.ofFn (fun lane => (lanes lane).1), Array.size_ofFn⟩,
    ∑ lane : Fin 29, (lanes lane).2)

theorem packEncoderCloseBank_result (W : Fin 29 → InitialWord WideExact) (out : RootBank) :
    (packEncoderCloseBank W out).1 = materializeCloseBank W out := by
  simp only [packEncoderCloseBank, materializeCloseBank, countEncoderClose_lane]

theorem packEncoderCloseBank_visits_le (W : Fin 29 → InitialWord WideExact) (out : RootBank) :
    (packEncoderCloseBank W out).2 ≤ (closeBankTotals (some (materializeCloseBank W out))).2 * 1025 := by
  simp only [packEncoderCloseBank, closeBankTotals, closeLane_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => countEncoderClose_visits_le _ _

def materializeEncoderCloseBank (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    Option (CloseBank × Nat) :=
  (materializeRootBank interp hok W coins).map (packEncoderCloseBank W)

def distanceVisits (bank : Option (CloseBank × Nat)) : Nat :=
  (bank.map Prod.snd).getD 0

theorem materializeEncoderCloseBank_result
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (materializeEncoderCloseBank interp hok W coins).map Prod.fst =
      (materializeRootBank interp hok W coins).map (materializeCloseBank W) := by
  simp only [materializeEncoderCloseBank, Option.map_map, Function.comp_def,
    packEncoderCloseBank_result]

private theorem distanceVisits_le (W : Fin 29 → InitialWord WideExact) (out : Option RootBank) :
    distanceVisits (out.map (packEncoderCloseBank W)) ≤
      (closeBankTotals (out.map (materializeCloseBank W))).2 * 1025 := by
  cases out with
  | none => exact Nat.zero_le _
  | some root => exact packEncoderCloseBank_visits_le W root

theorem materializeEncoderCloseBank_visits_le
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    distanceVisits (materializeEncoderCloseBank interp hok W coins) ≤ 3490919219200 :=
  (distanceVisits_le W _).trans (Nat.mul_le_mul_right 1025 (materialized_close_work interp hok W coins).2)

#print axioms packEncoderCloseBank_result
#print axioms packEncoderCloseBank_visits_le
#print axioms materializeEncoderCloseBank_result
#print axioms materializeEncoderCloseBank_visits_le

end AspisE2E.F2Night
