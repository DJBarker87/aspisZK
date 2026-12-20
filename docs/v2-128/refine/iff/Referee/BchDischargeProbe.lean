import iff.NonVacuity
import BCHLink.Proximity

/-!
# Independent Referee Scratch Probe: Discharging `BCH25_Theorem_4_6 G` on `iff/*` Bounds

Check 3 of `gm-v2iffref`: verifies that `V2.Sound.Geom.v2_proximity` (from `bchlink`,
`REFEREE-BCHLINK` ACCEPT) discharges the `BCH25_Theorem_4_6 G` hypothesis of every soundness
bound in `iff/TopIff.lean` and `iff/NonVacuity.lean` with:
1. Exact `pp.all` binder type equality between `V2.Sound.Geom.v2_proximity` and each bound's
   `bch : BCH25_Theorem_4_6 G` premise.
2. Exact `pp.all` equality between the remaining signature + conclusion after stripping the
   `bch` binder and the discharged `*_proved` declaration (unchanged conclusions).
3. Zero occurrences of `V2.Sound.BCH25_Theorem_4_6` anywhere in the discharged theorem types.
4. Only `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError,
   alloc.vec.Vec.try_reserve_exact]` in `#print axioms` (zero `solana_hash` axioms, zero `sorryAx`).
-/

open Lean Meta
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Iff.Referee

open Aeneas Aeneas.Std AspisV2
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.Rev V2.Refine.Iff V2.Refine.Iff.Fixture

theorem iff_soundness_bound_proved (pay : Payment.Public) (env : Envelope)
    (alloc : VerifierAllocations) (u : Exchange.User) (Q : ℕ) :
    prob (V2.Sound.event fun y : Words Q =>
        VerifierWireFailure pay env Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q :=
  iff_soundness_bound pay env alloc u v2_proximity Q

theorem iff_adaptive_soundness_bound_proved (pay : Payment.Public)
    (alloc : VerifierAllocations) (u : Exchange.User) (Q : ℕ) :
    prob (V2.Sound.event fun y : Words Q =>
        AdaptiveIffFailure pay Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q :=
  iff_adaptive_soundness_bound pay alloc u v2_proximity Q

theorem iff_soundness_bound_at_2_96_proved (pay : Payment.Public) (env : Envelope)
    (alloc : VerifierAllocations) (u : Exchange.User) :
    prob (V2.Sound.event fun y : Words (2 ^ 96) =>
        VerifierWireFailure pay env (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  iff_soundness_bound_at_2_96 pay env alloc u v2_proximity

theorem iff_soundness_bound_at_2_127_proved (pay : Payment.Public) (env : Envelope)
    (alloc : VerifierAllocations) (u : Exchange.User) :
    prob (V2.Sound.event fun y : Words (2 ^ 127) =>
        VerifierWireFailure pay env (2 ^ 127) (byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  iff_soundness_bound_at_2_127 pay env alloc u v2_proximity

theorem iff_adaptive_soundness_bound_at_2_96_proved (pay : Payment.Public)
    (alloc : VerifierAllocations) (u : Exchange.User) :
    prob (V2.Sound.event fun y : Words (2 ^ 96) =>
        AdaptiveIffFailure pay (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  iff_adaptive_soundness_bound_at_2_96 pay alloc u v2_proximity

theorem iff_adaptive_soundness_bound_at_2_127_proved (pay : Payment.Public)
    (alloc : VerifierAllocations) (u : Exchange.User) :
    prob (V2.Sound.event fun y : Words (2 ^ 127) =>
        AdaptiveIffFailure pay (2 ^ 127) (byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  iff_adaptive_soundness_bound_at_2_127 pay alloc u v2_proximity

theorem fixture_soundness_bound_at_2_96_proved (alloc : VerifierAllocations)
    (u : Exchange.User) :
    prob (V2.Sound.event fun y : Words (2 ^ 96) =>
        VerifierWireFailure fixturePay fixtureEnv (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  fixture_soundness_bound_at_2_96 alloc u v2_proximity

theorem fixture_soundness_bound_at_2_127_proved (alloc : VerifierAllocations)
    (u : Exchange.User) :
    prob (V2.Sound.event fun y : Words (2 ^ 127) =>
        VerifierWireFailure fixturePay fixtureEnv (2 ^ 127) (byteRun u (2 ^ 127) [] y)) <
      2 / 5 :=
  fixture_soundness_bound_at_2_127 alloc u v2_proximity

private def checkDischarge (old new : Name) (proved : Expr) : MetaM Unit := do
  let original := (← getConstInfo old).type
  let linked := (← getConstInfo new).type
  if linked.getUsedConstants.contains ``V2.Sound.BCH25_Theorem_4_6 then
    throwError "BCH25_Theorem_4_6 still appears in {new}"
  forallTelescope original fun xs conclusion => do
    let matchesBCH ← xs.filterM fun x => do
      return (← inferType x).isAppOf ``V2.Sound.BCH25_Theorem_4_6
    let #[parameter] := matchesBCH | throwError "expected exactly one BCH premise in {old}"
    let used ← inferType parameter
    unless used == proved do
      throwError "proximity binder type mismatch in {old}"
    let expected ← mkForallFVars (xs.filter (· != parameter)) conclusion
    unless expected == linked do
      throwError "conclusion or remaining binders changed in {new}"
    let sExp := (← ppExpr expected).pretty 120
    let sLnk := (← ppExpr linked).pretty 120
    unless sExp == sLnk do
      throwError "pp.all rendering mismatch in {new}"
    logInfo m!"BCH DISCHARGE EXACT MATCH: {old} -> {new} (pp.all bytes={sLnk.utf8ByteSize})"

set_option pp.all true in
run_meta do
  let proved := (← getConstInfo ``V2.Sound.Geom.v2_proximity).type
  let pairs : List (Name × Name) := [
    (``V2.Refine.Iff.iff_soundness_bound, ``iff_soundness_bound_proved),
    (``V2.Refine.Iff.iff_adaptive_soundness_bound, ``iff_adaptive_soundness_bound_proved),
    (``V2.Refine.Iff.iff_soundness_bound_at_2_96, ``iff_soundness_bound_at_2_96_proved),
    (``V2.Refine.Iff.iff_soundness_bound_at_2_127, ``iff_soundness_bound_at_2_127_proved),
    (``V2.Refine.Iff.iff_adaptive_soundness_bound_at_2_96, ``iff_adaptive_soundness_bound_at_2_96_proved),
    (``V2.Refine.Iff.iff_adaptive_soundness_bound_at_2_127, ``iff_adaptive_soundness_bound_at_2_127_proved),
    (``V2.Refine.Iff.Fixture.fixture_soundness_bound_at_2_96, ``fixture_soundness_bound_at_2_96_proved),
    (``V2.Refine.Iff.Fixture.fixture_soundness_bound_at_2_127, ``fixture_soundness_bound_at_2_127_proved)
  ]
  for (old, new) in pairs do
    checkDischarge old new proved

#print axioms iff_soundness_bound_proved
#print axioms iff_adaptive_soundness_bound_proved
#print axioms iff_soundness_bound_at_2_96_proved
#print axioms iff_soundness_bound_at_2_127_proved
#print axioms iff_adaptive_soundness_bound_at_2_96_proved
#print axioms iff_adaptive_soundness_bound_at_2_127_proved
#print axioms fixture_soundness_bound_at_2_96_proved
#print axioms fixture_soundness_bound_at_2_127_proved

end V2.Refine.Iff.Referee
end
