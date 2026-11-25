import AspisRRKSC5Final
import Lean.Util.FoldConsts
open Lean Elab Command

namespace AspisRRKSC5EmissionProbe

private def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => toString env.header.moduleNames[i]!
  | none => "<current>"

private def used (ci : ConstantInfo) : Array Name := Id.run do
  let mut a := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    a := a ++ v.getUsedConstants
  if let .inductInfo v := ci then
    a := a ++ v.ctors.toArray
  return a

private partial def closure (env : Environment) (pending : List Name) (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env rest seen else
    let seen := seen.insert n
    match env.find? n with
    | none => closure env rest seen
    | some ci => closure env ((used ci).toList ++ rest) seen

private def emitted (s : String) : Bool :=
  ["AspisX1.", "AspisX2.", "AspisShared.", "ProverAspis."].any (fun p => s.startsWith p)

private def oldLayout (n : Name) (m : String) : Bool :=
  ["BinMerkle32Path", "BinMerkleNodeCodec", "AspisRRObligationConcreteGrammar", "AspisRR84SourceWidths"].any (fun s => m == s || m.startsWith (s ++ ".")) ||
  (toString n).endsWith "dV_aspisR33" || (toString n).endsWith "AspisRows40.FinalStarts.decFinal" || (toString n).endsWith "BinRawByteCollisionTargets.pred"

private def inspect (env : Environment) (root : Name) : String := Id.run do
  let names := (closure env [root] {}).toArray.qsort Name.lt
  let es := names.filter fun n => emitted (moduleOf env n)
  let xs := names.filter fun n => ((moduleOf env n).splitOn "X1").length > 1 && !(emitted (moduleOf env n))
  let olds := names.filter fun n => oldLayout n (moduleOf env n)
  let lanes := names.filter fun n => !emitted (moduleOf env n) && match env.find? n with
    | none => false
    | some ci => (used ci).any fun dep => (moduleOf env dep).startsWith "AspisX1."
  let mods := (lanes.foldl (fun (s : Std.HashSet String) n => s.insert (moduleOf env n)) {}).toArray.qsort (· < ·)
  let printNames := fun (ns : Array Name) => String.intercalate "\n" (ns.toList.map fun n => s!"  {n} [{moduleOf env n}]")
  return s!"THEOREM {root}\nconstants: {names.size}\nemitted constants: {es.size}\n{printNames es}\nX1 refinement-module constants: {xs.size}\nlane modules directly referencing AspisX1 constants: {mods.size}\n{String.intercalate "\n" mods.toList}\nprevious-layout constants: {olds.size}\n{printNames olds}"

run_cmd do
  let env ← getEnv
  for n in #[``AspisRR.RoundKSC5.single_pass_final,
      ``AspisRR.RoundKSC5.campaign_D4_final,
      ``AspisRR.RoundKSC5.campaign_bound_final,
      ``AspisRR.RoundKSC5.campaign_count_final,
      ``AspisRR.RoundKSC5.campaign_split_final] do
    logInfo m!"{inspect env n}"

end AspisRRKSC5EmissionProbe

#print axioms AspisRR.RoundKSC5.single_pass_final
#print axioms AspisRR.RoundKSC5.campaign_D4_final
#print axioms AspisRR.RoundKSC5.campaign_bound_final
#print axioms AspisRR.RoundKSC5.campaign_count_final
#print axioms AspisRR.RoundKSC5.campaign_split_final
