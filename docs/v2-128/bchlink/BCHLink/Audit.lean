import BCHLink.Soundness
import BCHLink.Cost
import BCHLink.Refinement

open Lean Meta

namespace BCHLink

private def render (p : Expr) : MetaM String := do
  let label ← ppExpr p
  let body ← ppExpr (← unfoldDefinition p)
  return label.pretty 100 ++ "\n\n" ++ body.pretty 100 ++ "\n"

/-- Compare the actual binder with the theorem type. Preserve every other binder
and check the entire remaining proposition against the new declaration. -/
private def compareBound (old : Name) (proved : Expr) : MetaM Unit := do
  let new := old.appendAfter "_proved"
  let original := (← getConstInfo old).type
  let linked := (← getConstInfo new).type
  forallTelescope original fun xs conclusion => do
    let matchesBCH ← xs.filterM fun x => do
      return (← inferType x).isAppOf ``V2.Sound.BCH25_Theorem_4_6
    let #[parameter] := matchesBCH | throwError "expected exactly one BCH premise in {old}"
    let used ← inferType parameter
    unless used == proved do throwError "proximity type changed in {old}"
    let expected ← mkForallFVars (xs.filter (· != parameter)) conclusion
    unless expected == linked do throwError "statement changed in {new}"
    IO.FS.writeFile s!"statements/{old}.used" (← render used)
    IO.FS.writeFile s!"statements/{old}.before" ((← ppExpr expected).pretty 100 ++ "\n")
    IO.FS.writeFile s!"statements/{old}.after" ((← ppExpr linked).pretty 100 ++ "\n")

set_option pp.all true in
run_meta do
  IO.FS.createDirAll "statements"
  let proved := (← getConstInfo ``V2.Sound.Geom.v2_proximity).type
  let instanceType ← inferType (mkAppN (mkConst ``V2.Sound.bch25_theorem_4_6_proved)
    proved.getAppArgs)
  unless instanceType == proved do throwError "ArkLib bridge type changed"
  IO.FS.writeFile "statements/BCH.proved" (← render instanceType)
  for old in [
      ``V2.Sound.Geom.v2_record_bound,
      ``V2.Sound.Geom.v2_exact_registered,
      ``V2.Sound.Geom.v2_payment_interactive,
      ``V2.Sound.Geom.v2_sequential_paymentBound,
      ``V2.Sound.Geom.v2_sequential_byteOracle,
      ``V2.Sound.Geom.v2_run_byteOracle,
      ``V2.Sound.Geom.v2_online_byteOracle,
      ``V2.Sound.Geom.v2_online_byteOracle_at_2_96,
      ``V2.Sound.Geom.v2_online_byteOracle_at_2_127,
      ``V2.Sound.GeomDec.v2_scaled_sequential_paymentBound,
      ``V2.Sound.GeomDec.v2_scaled_sequential_byteOracle,
      ``V2.Sound.GeomDec.v2_scaled_run_byteOracle,
      ``V2.Sound.GeomDec.v2_scaled_online_byteOracle,
      ``V2.Sound.GeomDec.v2_scaled_online_byteOracle_at_2_96,
      ``V2.Sound.GeomDec.v2_scaled_online_byteOracle_at_2_127,
      ``V2.Sound.GeomDec.v2_dec_sequential_paymentBound,
      ``V2.Sound.GeomDec.v2_dec_sequential_byteOracle,
      ``V2.Sound.GeomDec.v2_dec_run_byteOracle,
      ``V2.Sound.GeomDec.v2_dec_online_byteOracle,
      ``V2.Cost2.v2_costed_campaign_transform,
      ``V2.Cost2.v2_costed_transform,
      ``V2.Cost2.v2_costed_campaign_byteOracle,
      ``V2.Cost2.v2_costed_byteOracle,
      ``V2.Cost2.Security.byteOracle_security_with_extractor,
      ``V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle,
      ``V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_96,
      ``V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle_at_2_127,
      ``V2.Refine.Fwd8.forward_failure_bound,
      ``V2.Refine.Fwd8.forward_failure_bound_at_2_96,
      ``V2.Refine.Fwd8.adaptive_failure_bound,
      ``V2.Refine.Fwd8.interleaved_failure_bound,
      ``V2.Refine.Fwd8.withdrawal_failure_bound,
      ``V2.Refine.Rev.v2_online_byteOracle_scanOrder,
      ``V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_96,
      ``V2.Refine.Rev.v2_online_byteOracle_scanOrder_at_2_127,
      ``V2.Refine.Rev.wire_bound] do
    compareBound old proved

end BCHLink
