import AspisX2.Funs

/-!
# E2EPoolReach — mechanical call-graph audit of the Aeneas Pool code (M-F1-7 Phase E)

Walks the definition closure of each Pool entry point and lists every definition that reaches
`aspis_statement.poseidon2.permute_optimized_untraced`.
-/
/-! ### Mechanical coverage audit -/
open Lean Elab Command in
/-- Walk the definition-only constant closure of `root`; print the number of
visited definitions, every definition that (transitively) reaches `target`, and
every visited definition whose name mentions `sha`. -/
elab "#reach_audit " root:ident " => " target:ident : command => do
  let env ← getEnv
  let r := root.getId
  let t := target.getId
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[r]
  let mut refs : Array (Name × Array Name) := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let us? : Option (Array Name) := match env.find? n with
      | some (.defnInfo v) => some v.value.getUsedConstants
      | some (.opaqueInfo v) => some v.value.getUsedConstants
      | _ => none
    if let some us := us? then
      refs := refs.push (n, us)
      stack := stack ++ us
  let mut reach : NameSet := NameSet.empty.insert t
  let mut changed := true
  while changed do
    changed := false
    for (n, us) in refs do
      if !reach.contains n && us.any reach.contains then
        reach := reach.insert n
        changed := true
  let rs := (reach.toList.filter (fun n => n != t)).map toString |>.toArray.qsort (· < ·)
  let shas := (visited.toList.filter (fun n => decide (((toString n).toLower.splitOn "sha2").length > 1))).map toString |>.toArray.qsort (· < ·)
  logInfo m!"visited definitions: {refs.size}\nreaching {t}: {rs.size}\n{rs}\nSHA-named: {shas}"


#reach_audit AspisX2.processor.process_instruction => AspisX2.aspis_statement.poseidon2.permute_optimized_untraced

open Lean Elab Command in
/-- All-roots variant: every definition of the module-prefix `pre` (and its closure) that reaches `target`,
reported only for names under `pre`, together with the number of such definitions that are NOT reachable
from the root `process_instruction`. -/
elab "#reach_all " pre:ident " => " target:ident " from " root:ident : command => do
  let env ← getEnv
  let t := target.getId
  let mut refs : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if pre.getId.isPrefixOf n then
      match ci with
      | .defnInfo v => refs := refs.insert n v.value.getUsedConstants
      | .opaqueInfo v => refs := refs.insert n v.value.getUsedConstants
      | _ => pure ()
  -- closure outside the prefix is irrelevant: only names under `pre` can reach `t` through `pre`
  let mut reach : NameSet := NameSet.empty.insert t
  let mut changed := true
  while changed do
    changed := false
    for (n, us) in refs.toList do
      if !reach.contains n && us.any reach.contains then
        reach := reach.insert n
        changed := true
  -- reachable from root
  let mut vis : NameSet := {}
  let mut stack : Array Name := #[root.getId]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if vis.contains n then continue
    vis := vis.insert n
    match refs.get? n with
    | some us => stack := stack ++ us
    | none => pure ()
  let all := (reach.toList.filter (fun n => n != t && pre.getId.isPrefixOf n)).toArray
  let off := (all.filter (fun n => !vis.contains n)).map toString |>.qsort (· < ·)
  logInfo m!"under {pre.getId}: {all.size} definitions reach the target; not reachable from {root.getId}: {off.size}\n{off}"

#reach_all AspisX2 => AspisX2.aspis_statement.poseidon2.permute_optimized_untraced from AspisX2.processor.process_instruction
