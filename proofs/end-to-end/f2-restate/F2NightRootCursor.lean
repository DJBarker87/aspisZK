import F2NightBankCost

/-! Preserve the cursor returned by the actual root-recovery call in each
materialized lane, with its existing interpolation result and tape. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteReceivedWordPoints
open AspisR1 AspisR1.GSDecoderTapeReindex AspisRRFastDec
open M31RetryOutputFiber M31AcceptFiber
open AspisR1.GSFixedInputDecoderFamily
open scoped BigOperators
open AspisE2E.F2CountExt (literalExtractQ)
open AspisV8R15.ExactTowerBase (M31Exact)

abbrev LaneRecovery := Option (List (List WideExact)) × Nat

attribute [local irreducible] RRFixedTapeRecovery.recover

def recoverLane (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : InitialWord WideExact) (H : InitialTape WideExact 149) :
    LaneRecovery :=
  let points := initialPoints W
  ((interp points).pbind fun Q hr =>
    let hc := interp_state_contract interp hok points (initialPoints_size W)
      (initialPoints_distinct W) Q hr
    RRFixedTapeRecovery.recover 112 (P31^8) 149 1025 (GSConcreteInterpolation.initialState Q)
      hc.2.1 hc.2.2 H).getD (none, 0)

theorem recoverLane_result (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : InitialWord WideExact) (H : InitialTape WideExact 149) :
    (recoverLane interp hok W H).1 =
      Roots.initial interp hok (P31^8) 149 (initialPoints W)
        (initialPoints_size W) (initialPoints_distinct W) H := by
  cases hr : interp (initialPoints W) with
  | none => simp only [recoverLane, Roots.initial, hr, Option.pbind_none, Option.getD_none]
  | some Q =>
    rw [Roots.initial_eq_recovery interp hok _ _ _ _ _ Q hr H]
    simp only [recoverLane, Option.pbind_some' hr, Option.getD_some]

theorem recoverLane_cursor (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : InitialWord WideExact) (H : InitialTape WideExact 149) :
    (recoverLane interp hok W H).2 ≤ 1025 * 112 := by
  cases hr : interp (initialPoints W) with
  | none => simp only [recoverLane, hr, Option.pbind_none, Option.getD_none, Nat.zero_le]
  | some Q =>
    simp only [recoverLane, Option.pbind_some' hr, Option.getD_some]
    exact RRFixedTapeRecovery.recover_cursor_le 112 (P31^8) 149 1025 _ _ _
      GSConcreteByteDecoderBank.field_card H

abbrev RootBank := {out : Array LaneRecovery // out.size = 29}

def materializeRootBank (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    Option RootBank :=
  (actualWidePairSamplerTape 21377328 coins).map fun H =>
    let initialTape := (flatBank WideExact (1025*112) (256*112) 149 H).1
    ⟨Array.ofFn (fun lane => recoverLane interp hok (W lane) initialTape), Array.size_ofFn⟩

def rootLane (out : RootBank) (lane : Fin 29) : LaneRecovery :=
  out.val[lane.val]'(by rw [out.property]; exact lane.isLt)

theorem materializeRootBank_results
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (materializeRootBank interp hok W coins).map (fun out lane => (rootLane out lane).1) =
      Bank.run interp hok W coins := by
  unfold materializeRootBank Bank.run
  generalize actualWidePairSamplerTape 21377328 coins = tape
  cases tape with
  | none => rfl
  | some H =>
    simp only [Option.map_some, Option.some.injEq]
    funext lane
    simp only [rootLane, Array.getElem_ofFn, recoverLane_result, Bank.runTape]

attribute [local irreducible] materializeRootBank Bank.run literalExtractQ

theorem materializeRootBank_scan
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins)
    (decoded : R0P.Public M31Exact) :
    (materializeRootBank interp hok W coins).map (fun out =>
      literalExtractQ decoded W (Bank.decodedLists W (fun lane => (rootLane out lane).1))) =
    (Bank.run interp hok W coins).map (fun out => literalExtractQ decoded W (Bank.decodedLists W out)) := by
  have h := congrArg (Option.map (fun out => literalExtractQ decoded W (Bank.decodedLists W out)))
    (materializeRootBank_results interp hok W coins)
  simpa only [Option.map_map, Function.comp_def] using h

theorem materializeRootBank_exists
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) :
    ∃ coins : Bank.Coins, (materializeRootBank interp hok W coins).isSome = true := by
  obtain ⟨coins, h⟩ := acceptedBankCoins_exists
  exact ⟨coins, by simpa only [materializeRootBank, Option.isSome_map] using h⟩

/-- Count successive tape requests made during root recovery, including
requests on a path that aborts. Each lane has its own cursor on the shared tape. -/
def rootBankBlocks (out : Option RootBank) : Nat :=
  match out with
  | none => 0
  | some bank => ∑ lane : Fin 29, (rootLane bank lane).2

theorem materializeRootBank_cursor
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    rootBankBlocks (materializeRootBank interp hok W coins) ≤ 29 * (1025 * 112) := by
  unfold materializeRootBank
  generalize actualWidePairSamplerTape 21377328 coins = tape
  cases tape with
  | none => exact Nat.zero_le _
  | some H =>
    simp only [Option.map_some, rootBankBlocks, rootLane, Array.getElem_ofFn]
    calc
      _ ≤ ∑ _ : Fin 29, 1025 * 112 := Finset.sum_le_sum (fun lane _ => recoverLane_cursor _ _ (W lane) _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

#print axioms recoverLane_result
#print axioms recoverLane_cursor
#print axioms materializeRootBank_results
#print axioms materializeRootBank_cursor
#print axioms materializeRootBank_scan
#print axioms materializeRootBank_exists

end AspisE2E.F2Night
