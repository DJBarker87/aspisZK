import AspisRRKSC5Final
import Lean.Util.FoldConsts
open Lean Elab Command

namespace AspisRRKSC5StatementProbe

private def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => toString env.header.moduleNames[i]!
  | none => "<current>"

-- Theorems contribute their types only. Definitional bodies (including proof
-- terms inside them) are traversed; inductive constructors and recursor rules
-- are explicit kernel declaration data rather than ordinary values.
private def edges (ci : ConstantInfo) : Array (Name × String) := Id.run do
  let mut a := ci.type.getUsedConstants.map (·, "type")
  match ci with
  | .defnInfo v => a := a ++ v.value.getUsedConstants.map (·, "value")
  | .opaqueInfo v => a := a ++ v.value.getUsedConstants.map (·, "opaque value")
  | .inductInfo v => a := a ++ v.ctors.toArray.map (·, "constructor")
  | .recInfo v =>
    for rule in v.rules do
      a := a.push (rule.ctor, "recursor constructor")
      a := a ++ rule.rhs.getUsedConstants.map (·, "recursor rule")
  | _ => pure ()
  return a

-- A FIFO queue and marking on insertion give a shortest constant-edge path.
private def walk (env : Environment) (root : Name) : Std.HashMap Name (Name × String) := Id.run do
  let mut parents : Std.HashMap Name (Name × String) := {}
  let mut queue : Array Name := #[]
  if let some ci := env.find? root then
    for n in ci.type.getUsedConstants do
      if !parents.contains n then
        parents := parents.insert n (root, "statement")
        queue := queue.push n
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if let some ci := env.find? n then
      for (dep, edge) in edges ci do
        if dep != root && !parents.contains dep then
          parents := parents.insert dep (n, edge)
          queue := queue.push dep
  return parents

private partial def chain (parents : Std.HashMap Name (Name × String)) (root n : Name) : String :=
  match parents[n]? with
  | none => toString n
  | some (p, edge) =>
    if p == root then s!"{root} --{edge}--> {n}"
    else s!"{chain parents root p} --{edge}--> {n}"

private def emitted (s : String) : Bool :=
  ["AspisX1.", "AspisX2.", "AspisShared.", "ProverAspis."].any (fun p => s.startsWith p)

private def oldLayout (n : Name) (m : String) : Bool :=
  ["BinMerkle32Path", "BinMerkleNodeCodec", "AspisRRObligationConcreteGrammar", "AspisRR84SourceWidths"].any (fun s => m == s || m.startsWith (s ++ ".")) ||
  (toString n).endsWith "dV_aspisR33" || (toString n).endsWith "AspisRows40.FinalStarts.decFinal" || (toString n).endsWith "BinRawByteCollisionTargets.pred"

private def inspect (env : Environment) (root : Name) : String := Id.run do
  let parents := walk env root
  let names := parents.toArray.map Prod.fst |>.qsort Name.lt
  let olds := names.filter fun n => oldLayout n (moduleOf env n)
  let es := names.filter fun n => emitted (moduleOf env n)
  let direct := match env.find? root with
    | none => #[]
    | some ci => ci.type.getUsedConstants.qsort Name.lt
  let printNames := fun (ns : Array Name) => String.intercalate "\n" (ns.toList.map fun n => s!"  {n} [{moduleOf env n}]")
  let printChains := String.intercalate "\n" (olds.toList.map fun n => s!"  {n} [{moduleOf env n}]\n    {chain parents root n}")
  return s!"THEOREM {root}\nstatement closure constants: {names.size}\nprevious-layout constants: {olds.size}\n{printChains}\nemitted constants: {es.size}\n{printNames es}\ndirect statement constants: {direct.size}\n{printNames direct}"

run_cmd do
  let env ← getEnv
  for n in #[``AspisRR.RoundKSC5.single_pass_final,
      ``AspisRR.RoundKSC5.campaign_D4_final,
      ``AspisRR.RoundKSC5.campaign_bound_final,
      ``AspisRR.RoundKSC5.campaign_count_final,
      ``AspisRR.RoundKSC5.campaign_split_final] do
    logInfo m!"{inspect env n}"

end AspisRRKSC5StatementProbe

#print axioms AspisRR.RoundKSC5.single_pass_final
#print axioms AspisRR.RoundKSC5.campaign_D4_final
#print axioms AspisRR.RoundKSC5.campaign_bound_final
#print axioms AspisRR.RoundKSC5.campaign_count_final
#print axioms AspisRR.RoundKSC5.campaign_split_final
