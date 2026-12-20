import F2NightSamplerTape
import F2NightDensePrepared

/-! Feed the stored accepted pairs to the dense bank at the existing parse gate. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
namespace AspisE2E.F2Night

open CompPoly CompPoly.GuruswamiSudan AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisR1 AspisR1.GSDecoderTapeReindex AspisRRFastDec M31RetryOutputFiber
open AspisV8R15.ExactTowerBase (M31Exact)

def denseFromPairTape (W : Fin 29 → InitialWord WideExact)
    (tape : Option (ActualWidePairOutputTape 21377328)) :
    Option RootBank × InterpolationWork :=
  storeMeteredBank tape (fun H i => meterLane initialMetered denseMetered_ok (W i)
    (flatBank WideExact (1025 * 112) (256 * 112) 149 H).1)

attribute [local irreducible] storeMeteredBank meterLane flatBank
  actualWidePairSamplerTape meteredPairTape readPreparedBank rootBankBlocks

theorem denseFromPairTape_original (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    denseFromPairTape W (meteredPairTape 21377328 coins).1 = concreteMeteredBank W coins := by
  rw [(meteredPairTape_spec 21377328 coins).1]
  rfl

abbrev DensePreparedOutput := PreparedScan × InterpolationWork × Nat

def samplerPreparedSome (charge : BasisCharge) (sym : EncoderCharge)
    (decoded : R0P.Public M31Exact) (W : Fin 29 → InitialWord WideExact)
    (tape : Option (ActualWidePairOutputTape 21377328)) : DensePreparedOutput :=
  let measured := denseFromPairTape W tape
  (readPreparedBank charge sym decoded W measured.1, measured.2, rootBankBlocks measured.1)

def samplerPreparedAt (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) : DensePreparedOutput × Nat :=
  match parsed with
  | none => ((⟨.ret none, 0, 0, 0, 0, 0⟩, fun _ => 0, 0), 0)
  | some decoded =>
    let tape := meteredPairTape 21377328 coins
    (samplerPreparedSome charge sym decoded W tape.1, tape.2)

attribute [local irreducible] densePreparedAt samplerPreparedSome

theorem samplerPreparedAt_value (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) :
    (samplerPreparedAt charge sym parsed W coins).1 = densePreparedAt charge sym parsed W coins := by
  cases parsed with
  | none => exact (densePreparedAt_none charge sym W coins).symm
  | some decoded =>
    simp only [samplerPreparedAt, densePreparedAt_some]
    unfold samplerPreparedSome
    rw [denseFromPairTape_original]

theorem samplerPreparedAt_draws (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) :
    (samplerPreparedAt charge sym parsed W coins).2 =
      if parsed.isSome then (meteredPairTape 21377328 coins).2 else 0 := by
  cases parsed <;> rfl

theorem samplerPreparedAt_cap (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) :
    (samplerPreparedAt charge sym parsed W coins).2 ≤ 21377328 := by
  rw [samplerPreparedAt_draws]
  split
  · exact meteredPairTape_le 21377328 coins
  · exact Nat.zero_le _

#print axioms denseFromPairTape_original
#print axioms samplerPreparedAt_value
#print axioms samplerPreparedAt_draws
#print axioms samplerPreparedAt_cap

end AspisE2E.F2Night
