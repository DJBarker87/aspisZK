import E2EPoolCostFProofs

/-!
# E2EPoolCostFAudit — mechanical coverage check of the failure-aware Pool cost mirrors (job cost-k, T09)

Same check as `E2EPoolCostAudit` (Phase E), run on the mirrors of `E2EPoolCostFMirrors`.

`#mirror_audit` recomputes, from the kernel environment, the set `R` of definitions under `AspisX2`
that reach `AspisX2.aspis_statement.poseidon2.permute_optimized_untraced`, and checks

1. every `r ∈ R` other than the permutation itself has a mirror `AspisE2E.PoolCostF.C.r`
   (and the permutation has its counted mirror);
2. no mirror, except the counted permutation mirror, mentions a constant of `R` or the real
   permutation, i.e. no permutation call is hidden inside a count-0 lifted callee;
3. every constant of `R` is reachable from `AspisX2.processor.process_instruction`.

It throws on any violation.  SHA-named definitions are listed (they are not Poseidon2 calls).
-/
set_option autoImplicit false

open Lean Elab Command in
elab "#mirror_auditF " pre:ident " => " target:ident " from " root:ident : command => do
  let env ← getEnv
  let t := target.getId
  let mirrorPre : Name := `AspisE2E.PoolCostF.C
  let mut refs : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if pre.getId.isPrefixOf n then
      match ci with
      | .defnInfo v => refs := refs.insert n v.value.getUsedConstants
      | .opaqueInfo v => refs := refs.insert n v.value.getUsedConstants
      | _ => pure ()
  let mut reach : NameSet := NameSet.empty.insert t
  let mut changed := true
  while changed do
    changed := false
    for (n, us) in refs.toList do
      if !reach.contains n && us.any reach.contains then
        reach := reach.insert n
        changed := true
  -- reachable from the root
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
  let rs := reach.toList.filter (fun n => pre.getId.isPrefixOf n)
  let mut missing : Array Name := #[]
  let mut notFromRoot : Array Name := #[]
  let mut hidden : Array (Name × Name) := #[]
  for r in rs do
    if !vis.contains r then notFromRoot := notFromRoot.push r
    let m := r.replacePrefix pre.getId mirrorPre
    if !env.contains m then missing := missing.push r
    else if r != t then
      match env.find? m with
      | some (.defnInfo v) =>
        for c in v.value.getUsedConstants do
          if reach.contains c then hidden := hidden.push (m, c)
      | _ => pure ()

  if !missing.isEmpty then throwError "definitions reaching {t} without a mirror: {missing}"
  if !hidden.isEmpty then throwError "mirrors mentioning a real definition that reaches {t}: {hidden}"
  if !notFromRoot.isEmpty then throwError "definitions reaching {t} not reachable from {root.getId}: {notFromRoot}"
  logInfo m!"mirror audit OK: {rs.length} definitions under {pre.getId} reach {t} (including it); all have mirrors; no mirror mentions a real reaching definition; all reachable from {root.getId}"

#mirror_auditF AspisX2 => AspisX2.aspis_statement.poseidon2.permute_optimized_untraced from AspisX2.processor.process_instruction
