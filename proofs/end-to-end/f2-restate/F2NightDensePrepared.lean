import F2NightDenseRootBank
import F2NightPreparedScan

/-! Reuse the exact prepared scan continuation on the metered bank. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower CompPoly CompPoly.GuruswamiSudan
open AspisRRFastDec AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisR1.GSConcreteInterpolation (initial)

def readPreparedBank (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact) (bank : Option RootBank) :
    PreparedScan :=
  checkedPrepared charge sym (some parsed) W (fun _ => bank)

theorem readPreparedBank_eq (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact) (bank : Option RootBank) :
    readPreparedBank charge sym parsed W bank =
      checkedPrepared charge sym (some parsed) W (fun _ => bank) :=
  rfl

def densePreparedAt (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) : PreparedScan × InterpolationWork × Nat :=
  match parsed with
  | none => (⟨.ret none, 0, 0, 0, 0, 0⟩, fun _ => 0, 0)
  | some decoded =>
    let measured := concreteMeteredBank W coins
    (readPreparedBank charge sym decoded W measured.1, measured.2, rootBankBlocks measured.1)

attribute [local irreducible] readPreparedBank checkedPrepared concreteMeteredBank materializeRootBank
  rootBankBlocks

theorem readPreparedBank_metered (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    readPreparedBank charge sym parsed W (concreteMeteredBank W coins).1 =
      readPreparedBank charge sym parsed W (materializeRootBank initial denseInitial_interpOK W coins) :=
  congrArg (readPreparedBank charge sym parsed W) (concreteMeteredBank_result W coins)

theorem densePreparedAt_value (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (densePreparedAt charge sym parsed W coins).1 =
      checkedPrepared charge sym parsed W (fun _ => materializeRootBank initial denseInitial_interpOK W coins) := by
  cases parsed with
  | none => unfold densePreparedAt checkedPrepared; rfl
  | some decoded =>
    simp only [densePreparedAt, ← readPreparedBank_eq]
    exact readPreparedBank_metered charge sym decoded W coins

theorem densePreparedAt_queries (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins)
    (F : PState → PState) :
    qs F (densePreparedAt charge sym parsed W coins).1.tree =
      qs F (checkedPrepared charge sym parsed W
        (fun _ => materializeRootBank initial denseInitial_interpOK W coins)).tree :=
  congrArg (fun out : PreparedScan => qs F out.tree) (densePreparedAt_value charge sym parsed W coins)

theorem densePreparedAt_cursor (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (densePreparedAt charge sym parsed W coins).2.2 ≤ 29 * (1025 * 112) := by
  cases parsed with
  | none => exact Nat.zero_le _
  | some _ =>
    unfold densePreparedAt
    exact (congrArg rootBankBlocks (concreteMeteredBank_result W coins)).le.trans
      (materializeRootBank_cursor initial denseInitial_interpOK W coins)

theorem densePreparedAt_none (charge : BasisCharge) (sym : EncoderCharge)
    (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    densePreparedAt charge sym none W coins = (⟨.ret none, 0, 0, 0, 0, 0⟩, fun _ => 0, 0) :=
  rfl

theorem densePreparedAt_some (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    let measured := concreteMeteredBank W coins
    densePreparedAt charge sym (some parsed) W coins =
      (readPreparedBank charge sym parsed W measured.1, measured.2, rootBankBlocks measured.1) :=
  rfl

#print axioms readPreparedBank_metered
#print axioms densePreparedAt_value
#print axioms densePreparedAt_queries
#print axioms densePreparedAt_cursor
#print axioms densePreparedAt_none
#print axioms densePreparedAt_some

end AspisE2E.F2Night
