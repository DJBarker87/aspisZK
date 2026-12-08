import AspisRRPageOut3Final7Num
import AspisRRPageOut3Final7
import Lean

open Lean

#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_table
#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled
#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_averaged_public_aux
#print axioms AspisRRPageOut3Final7Num.walletTotalError7_001_le_two_pow_neg100
#print axioms AspisRRPageOut3Final7Num.walletTotalError7_002p20_le

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in [`AspisRRPageOut3Final7.redirect_resistance_wallet7_table,
            `AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled,
            `AspisRRPageOut3Final7.redirect_resistance_wallet7_averaged_public_aux,
            `AspisRRPageOut3Final7Num.walletTotalError7_001_le_two_pow_neg100,
            `AspisRRPageOut3Final7Num.walletTotalError7_002p20_le] do
    let ax ← liftCoreM (collectAxioms n)
    let std := [`propext, `Classical.choice, `Quot.sound]
    let nonstd := ax.filter fun a => !(std.contains a)
    logInfo m!"AXSUMMARY {n}: total {ax.size}, nonstandard {nonstd.size}, first nonstandard {nonstd.toList.take 5}"
  let mods := env.header.moduleNames
  logInfo m!"imported modules: {mods.size}"
  let bad := mods.filter fun m =>
    m.toString == "Fix32ObjCore" || (m.toString.splitOn ".").any (·.startsWith "WrapAspis") || m.toString.startsWith "WrapAspis"
  logInfo m!"bad imported modules (Fix32ObjCore or WrapAspis*): {bad.size} {bad.toList}"
  let hit := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    let s := n.toString
    let comps := s.splitOn "."
    if comps.any (· == "WrapAspis") || (s.splitOn "emittedBrowserWrapOracle").length > 1 || (s.splitOn "pageOutPostProg").length > 1 then acc.push n else acc
  logInfo m!"flagged constants: {hit.size}; first 10: {(hit.toList.take 10)}"
