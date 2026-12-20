import BCHLink.Proximity
import Cost3.Security

/-!
# Unconditional `Cost3` soundness and security theorems (`Cost3/Proved.lean`)

Restates all five `Cost3` soundness and security theorems with their
`BCH25_Theorem_4_6 G` hypothesis discharged by `V2.Sound.Geom.v2_proximity`
(from `bchlink/BCHLink/Proximity.lean`). An elaboration-time `pp.all` check
verifies that removing the single `BCH25_Theorem_4_6 G` binder from each
original declaration yields a statement identical in both kernel `Expr` and
`pp.all` pretty-printed form to the corresponding `*_proved` declaration.
-/

open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

namespace V2.Cost3

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2

theorem v2_costed_scaled_campaign_transform_proved {X : Type} [Fintype X] [Nonempty X]
    (k : ℕ) (scan : Scan)
    (submit : Log Exchange.Bytes X → Submission v2Geometry Exchange.Bytes X → Prop)
    (sample : Sampler (Game v2Geometry Record.excluded) X)
    (book : Book (Game v2Geometry Record.excluded) Exchange.Bytes X)
    (restore : ScaledRestoration v2Geometry v2ScaledLayout submit sample book v2Codes)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * Sound.cost i ≤ ε) (policy : Policy Exchange.Bytes X) (Q : ℕ) :
    prob (event fun w => v2ScaledCampaignWin k scan submit (RO.run policy Q [] w)) ≤
      Q * ε + J Q :=
  v2_costed_scaled_campaign_transform k scan submit sample book restore v2_proximity
    b nonneg density cap policy Q

theorem v2_costed_scaled_campaign_byteOracle_proved (u : Exchange.User) (k : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (Q : ℕ) :
    prob (event fun y => v2CostedScaledCampaignWireFailure u p env scan Q
      (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_costed_scaled_campaign_byteOracle u k p env scan v2_proximity Q

theorem v2_costed_full_byteOracle_proved (u : Exchange.User) (k : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (Q : ℕ) :
    prob (event fun y => v2FullByteCampaignFailure p env scan Q
      (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  v2_costed_full_byteOracle u k p env scan v2_proximity Q

#print axioms v2_costed_scaled_campaign_transform_proved
#print axioms v2_costed_scaled_campaign_byteOracle_proved
#print axioms v2_costed_full_byteOracle_proved

end V2.Cost3

namespace V2.Cost3.Security

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost2 V2.Cost2.Security V2.Cost3

theorem byteOracle_security_with_extractor3_proved (u : Exchange.User) (k h U Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan)
    (semFail : Finset (Exchange.Words Q))
    (glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))) (hglog : glog.length ≤ Q)
    (wsubs : Fin k → WireSubmission)
    (hsem : prob semFail ≤
      poseidonBound (U + (extractCampaignV3M v2TableA v2TableB glog wsubs scan).cost.total) h) :
    prob ((event fun y => v2CostedScaledCampaignWireFailure u p env scan Q
        (Exchange.byteRun u Q [] y)) ∪ semFail) ≤ byteOracleBound3 Q k h U :=
  byteOracle_security_with_extractor3 u k h U Q p env scan v2_proximity semFail glog hglog wsubs hsem

theorem full_byteOracle_security_with_extractor3_proved (u : Exchange.User) (k h U Q : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan)
    (semFail : Finset (Exchange.Words Q))
    (z : Exchange.Trace) (hz : z.length ≤ Q)
    (x claims : Fin k → Exchange.Bytes) (stops : Fin k → Exchange.Strict.Sequential.Stops)
    (hsem : prob semFail ≤
      poseidonBound (U +
        (extractByteCampaignV3M v2TableA v2TableB z p env x claims stops scan).cost.total) h) :
    prob ((event fun y => v2FullByteCampaignFailure p env scan Q
        (Exchange.byteRun u Q [] y)) ∪ semFail) ≤ fullByteOracleBound3 Q k h U :=
  full_byteOracle_security_with_extractor3 u k h U Q p env scan v2_proximity semFail z hz x claims stops hsem

#print axioms byteOracle_security_with_extractor3_proved
#print axioms full_byteOracle_security_with_extractor3_proved

end V2.Cost3.Security

namespace V2.Cost3.ProvedAudit

open Lean Meta

private def checkProved (old : Name) (proved : Expr) : MetaM Unit := do
  let new := old.appendAfter "_proved"
  let original := (← getConstInfo old).type
  let linked := (← getConstInfo new).type
  forallTelescope original fun xs conclusion => do
    let matchesBCH ← xs.filterM fun x => do
      return (← inferType x).isAppOf ``V2.Sound.BCH25_Theorem_4_6
    let #[parameter] := matchesBCH
      | throwError "expected exactly one BCH25_Theorem_4_6 premise in {old}"
    let used ← inferType parameter
    unless used == proved do
      throwError "proximity type changed in {old}"
    let expected ← mkForallFVars (xs.filter (· != parameter)) conclusion
    unless expected == linked do
      throwError "statement changed in {new} (Expr mismatch)"
    let sExpected := (← ppExpr expected).pretty 100
    let sLinked := (← ppExpr linked).pretty 100
    unless sExpected == sLinked do
      throwError "statement changed in {new} (pp.all mismatch)"
    if linked.getUsedConstants.contains ``V2.Sound.BCH25_Theorem_4_6 then
      throwError "BCH25_Theorem_4_6 still present in {new}"

set_option pp.all true in
run_meta do
  let proved := (← getConstInfo ``V2.Sound.Geom.v2_proximity).type
  let instanceType ← inferType (mkAppN (mkConst ``V2.Sound.bch25_theorem_4_6_proved)
    proved.getAppArgs)
  unless instanceType == proved do
    throwError "ArkLib bridge type changed"
  for old in [
      ``V2.Cost3.v2_costed_scaled_campaign_transform,
      ``V2.Cost3.v2_costed_scaled_campaign_byteOracle,
      ``V2.Cost3.v2_costed_full_byteOracle,
      ``V2.Cost3.Security.byteOracle_security_with_extractor3,
      ``V2.Cost3.Security.full_byteOracle_security_with_extractor3] do
    checkProved old proved
  logInfo "PASS pp.all check: all 5 Cost3 *_proved statements match originals with BCH25_Theorem_4_6 G discharged by V2.Sound.Geom.v2_proximity."

end V2.Cost3.ProvedAudit
