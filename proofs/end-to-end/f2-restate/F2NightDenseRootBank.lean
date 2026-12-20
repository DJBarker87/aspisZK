import F2NightRootCursor
import F2NightDenseInitialMeter

/-! Attach interpolation counters to every materialized lane. A lane
refusal retains its interpolation charge. It schedules no root recovery. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
namespace AspisE2E.F2Night

open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteReceivedWordPoints
open AspisR1 AspisR1.GSDecoderTapeReindex AspisRRFastDec
open M31RetryOutputFiber M31AcceptFiber
open AspisR1.GSFixedInputDecoderFamily
open scoped BigOperators

abbrev MeteredInterp := Array (WideExact × WideExact) →
  Option (CBivariate WideExact) × InterpolationWork

def interpValue (meter : MeteredInterp) (pts : Array (WideExact × WideExact)) :
    Option (CBivariate WideExact) := (meter pts).1

attribute [local irreducible] RRFixedTapeRecovery.recover

def meterLane (meter : MeteredInterp) (hok : InterpOK (interpValue meter))
    (W : InitialWord WideExact) (H : InitialTape WideExact 149) :
    LaneRecovery × InterpolationWork :=
  let points := initialPoints W
  let measured := meter points
  let result := measured.1.pbind fun Q hr =>
    let hc := interp_state_contract (interpValue meter) hok points (initialPoints_size W)
      (initialPoints_distinct W) Q hr
    RRFixedTapeRecovery.recover 112 (P31^8) 149 1025 (GSConcreteInterpolation.initialState Q)
      hc.2.1 hc.2.2 H
  (result.getD (none, 0), measured.2)

theorem meterLane_projections (meter : MeteredInterp) (hok : InterpOK (interpValue meter))
    (W : InitialWord WideExact) (H : InitialTape WideExact 149) :
    (meterLane meter hok W H).1 = recoverLane (interpValue meter) hok W H ∧
    (meterLane meter hok W H).2 = (meter (initialPoints W)).2 :=
  ⟨rfl, rfl⟩

theorem meterLane_refusal (meter : MeteredInterp) (hok : InterpOK (interpValue meter))
    (W : InitialWord WideExact) (H : InitialTape WideExact 149)
    (h : (meter (initialPoints W)).1 = none) :
    meterLane meter hok W H = ((none, 0), (meter (initialPoints W)).2) := by
  apply Prod.ext
  · rw [(meterLane_projections meter hok W H).1]
    have hz : interpValue meter (initialPoints W) = none := h
    simp only [recoverLane, hz, Option.pbind_none, Option.getD_none]
  · exact (meterLane_projections meter hok W H).2

-- Use a single materialized array of values and charges after tape acceptance.
def storeMeteredBank {Tape : Type} (tape : Option Tape)
    (lane : Tape → Fin 29 → LaneRecovery × InterpolationWork) :
    Option RootBank × InterpolationWork :=
  match tape with
  | none => (none, fun _ => 0)
  | some H =>
    let lanes := Array.ofFn (lane H)
    have hs : lanes.size = 29 := Array.size_ofFn
    let bank : RootBank := ⟨lanes.map Prod.fst, Array.size_map.trans hs⟩
    (some bank, fun op => ∑ i : Fin 29, (lanes[i.val]'(hs.symm ▸ i.isLt)).2 op)

def tapeBankCharge {Tape : Type} (tape : Option Tape) (charges : Fin 29 → Nat) : Nat :=
  match tape with
  | none => 0
  | some _ => ∑ i : Fin 29, charges i

private theorem storeMeteredBank_spec {Tape : Type} (tape : Option Tape)
    (lane : Tape → Fin 29 → LaneRecovery × InterpolationWork)
    (plain : Tape → Fin 29 → LaneRecovery) (charges : Fin 29 → InterpolationWork)
    (hv : ∀ H i, (lane H i).1 = plain H i) (hc : ∀ H i, (lane H i).2 = charges i) :
    let out := storeMeteredBank tape lane
    out.1 = tape.map (fun H => ⟨Array.ofFn (plain H), Array.size_ofFn⟩) ∧
      out.2 = (fun op => tapeBankCharge tape (fun i => charges i op)) := by
  cases tape with
  | none => exact ⟨rfl, rfl⟩
  | some H =>
    refine ⟨?_, ?_⟩
    · apply congrArg some
      apply Subtype.ext
      change (Array.ofFn (lane H)).map Prod.fst = Array.ofFn (plain H)
      simp only [Array.map_ofFn, Function.comp_def, hv]
    · funext op
      simp only [storeMeteredBank, tapeBankCharge, Array.getElem_ofFn, hc]

def meterRootBank (meter : MeteredInterp) (hok : InterpOK (interpValue meter))
    (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    Option RootBank × InterpolationWork :=
  storeMeteredBank (actualWidePairSamplerTape 21377328 coins)
    (fun H i => meterLane meter hok (W i) (flatBank WideExact (1025 * 112) (256 * 112) 149 H).1)

attribute [local irreducible] storeMeteredBank meterLane interpValue actualWidePairSamplerTape flatBank

theorem meterRootBank_result (meter : MeteredInterp) (hok : InterpOK (interpValue meter))
    (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (meterRootBank meter hok W coins).1 = materializeRootBank (interpValue meter) hok W coins := by
  unfold meterRootBank materializeRootBank
  let init (H : ActualWidePairOutputTape 21377328) :=
    (flatBank WideExact (1025 * 112) (256 * 112) 149 H).1
  exact (storeMeteredBank_spec (actualWidePairSamplerTape 21377328 coins)
    (fun H i => meterLane meter hok (W i) (init H))
    (fun H i => recoverLane (interpValue meter) hok (W i) (init H))
    (fun i => (meter (initialPoints (W i))).2)
    (fun H i => (meterLane_projections meter hok (W i) (init H)).1)
    (fun H i => (meterLane_projections meter hok (W i) (init H)).2)).1

theorem meterRootBank_charge (meter : MeteredInterp) (hok : InterpOK (interpValue meter))
    (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (meterRootBank meter hok W coins).2 =
      (fun op => tapeBankCharge (actualWidePairSamplerTape 21377328 coins)
        (fun i => (meter (initialPoints (W i))).2 op)) := by
  unfold meterRootBank
  let init (H : ActualWidePairOutputTape 21377328) :=
    (flatBank WideExact (1025 * 112) (256 * 112) 149 H).1
  exact (storeMeteredBank_spec (actualWidePairSamplerTape 21377328 coins)
    (fun H i => meterLane meter hok (W i) (init H))
    (fun H i => recoverLane (interpValue meter) hok (W i) (init H))
    (fun i => (meter (initialPoints (W i))).2)
    (fun H i => (meterLane_projections meter hok (W i) (init H)).1)
    (fun H i => (meterLane_projections meter hok (W i) (init H)).2)).2

open AspisR1.GSConcreteInterpolation (initial)

theorem denseInterpValue_eq : interpValue initialMetered = initial (K := WideExact) :=
  funext (fun points => by rw [interpValue]; exact initialMetered_result points)

theorem denseMetered_ok : InterpOK (interpValue initialMetered) :=
  denseInterpValue_eq.symm ▸ denseInitial_interpOK

def concreteMeteredBank := meterRootBank initialMetered denseMetered_ok

attribute [local irreducible] meterRootBank materializeRootBank initialDenseMatrix
  InterpolationOp.cap meterDenseMatrix

private theorem materializeRootBank_congr (f g : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hf : InterpOK f) (hg : InterpOK g) (h : f = g)
    (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    materializeRootBank f hf W coins = materializeRootBank g hg W coins := by
  subst g
  rfl

theorem concreteMeteredBank_result (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (concreteMeteredBank W coins).1 = materializeRootBank initial denseInitial_interpOK W coins := by
  refine (meterRootBank_result initialMetered denseMetered_ok W coins).trans ?_
  exact materializeRootBank_congr _ _ denseMetered_ok denseInitial_interpOK denseInterpValue_eq W coins

theorem concreteMeteredBank_charge (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (concreteMeteredBank W coins).2 =
      (fun op => tapeBankCharge (actualWidePairSamplerTape 21377328 coins)
        (fun i => (initialMetered (initialPoints (W i))).2 op)) :=
  meterRootBank_charge initialMetered denseMetered_ok W coins

theorem tapeBankCharge_le {Tape : Type} (tape : Option Tape) (charges : Fin 29 → Nat)
    (cap : Nat) (h : ∀ i, charges i ≤ cap) :
    tapeBankCharge tape charges ≤ 29 * cap := by
  cases tape with
  | none => exact Nat.zero_le _
  | some _ =>
    unfold tapeBankCharge
    calc
      _ ≤ ∑ _ : Fin 29, cap := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

#print axioms meterLane_projections
#print axioms meterLane_refusal
#print axioms meterRootBank_result
#print axioms meterRootBank_charge
#print axioms concreteMeteredBank_result
#print axioms concreteMeteredBank_charge
#print axioms tapeBankCharge_le

end AspisE2E.F2Night
