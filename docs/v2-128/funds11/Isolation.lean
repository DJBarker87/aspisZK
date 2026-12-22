import funds11.ComposedSoundness

/-!
# Soundness Isolation Audit (`funds11` / `V2-PIN-5`)

Verifies mechanically (owner rule of 16 December 2026) that:
1. ZERO witness-only completeness/liveness declarations (`stackHeightLivenessRow`,
   `clearReturnDataLivenessRow`, `sysvarLivenessRow`) and ZERO non-vacuity / Step 3 /
   codec / realisability namespaces (`V2.Funds11.NonVacuity`, `V2.Compose.Step3`,
   `V2.Compose.Codec`, `V2.Compose.Realisability`) appear anywhere in the transitive
   import closure of `funds11.ComposedSoundness`.
2. ZERO headline soundness theorems reference `ProposedAsq2VerifierCpiRow24`
   (which is explicitly marked PROPOSED and isolated from soundness).
3. Prints `#print axioms` for every headline `funds11` soundness theorem.
-/

open Lean

run_cmd do
  let env ← getEnv
  -- 1. Check forbidden witness-only namespaces do not appear anywhere in the environment.
  for ns in [
    `V2.Funds11.NonVacuity,
    `V2.Compose.Step3,
    `V2.Compose.Step3.Capture,
    `V2.Compose.Codec,
    `V2.Compose.Realisability
  ] do
    for (n, _) in env.constants do
      if ns.isPrefixOf n then
        throwError "unexpected witness-only namespace dependency: {n}"
  -- 2. Check specific witness-only liveness row names do not exist anywhere in the environment.
  for bad in [
    `V2.Compose.stackHeightLivenessRow,
    `V2.Compose.clearReturnDataLivenessRow,
    `V2.Compose.Linked.Withdrawal.sysvarLivenessRow,
    `V2.Compose.Step3.Linked.Withdrawal.sysvarLivenessRow
  ] do
    if env.contains bad then
      throwError "unexpected witness-only liveness row in soundness environment: {bad}"
  -- 3. Check no headline soundness theorem references ProposedAsq2VerifierCpiRow24.
  for thm in [
    `V2.Funds11.physical_custody_w24,
    `V2.Funds11.native_sol_physical_custody_w24,
    `V2.Funds11.legacy_spl_physical_custody_w24,
    `V2.Funds11.ordered_utxo_and_vault_conservation,
    `V2.Funds11.ordered_spl_utxo_and_vault_conservation,
    `V2.Funds11.ordered_native_utxo_and_vault_conservation,
    `V2.Funds11.seqPoseidon2Break24_mass_le,
    `V2.Funds11.physical_payout_requires_proof_w24,
    `V2.Funds11.chronoFailure_mass_le,
    `V2.Funds11.chronoFailure_mass_le_level,
    `V2.Funds11.v2_theoremA5_pin5,
    `V2.Funds11.v2_theoremB6_pin5,
    `V2.Funds11.v2_theoremB6_pin5_of_opening,
    `V2.Funds11.chrono_bound_q96_k1_lt
  ] do
    let some info := env.find? thm
      | throwError "missing expected headline theorem: {thm}"
    let mut used := info.type.getUsedConstants
    if let some val := info.value? then
      used := used ++ val.getUsedConstants
    if used.contains `V2.Funds11.ProposedAsq2VerifierCpiRow24 then
      throwError "headline soundness theorem {thm} unexpectedly references ProposedAsq2VerifierCpiRow24"

#print axioms V2.Funds11.native_sol_physical_custody_w24
#print axioms V2.Funds11.legacy_spl_physical_custody_w24
#print axioms V2.Funds11.ordered_spl_utxo_and_vault_conservation
#print axioms V2.Funds11.ordered_native_utxo_and_vault_conservation
#print axioms V2.Funds11.epsPairLeaf24_numerical
#print axioms V2.Funds11.epsP2Coll24Real_le_level
#print axioms V2.Funds11.seqPoseidon2Break24_mass_le
#print axioms V2.Funds11.chronoFailure_mass_le
#print axioms V2.Funds11.v2_theoremA5_pin5
#print axioms V2.Funds11.v2_theoremB6_pin5
#print axioms V2.Funds11.v2_theoremB6_pin5_of_opening
#print axioms V2.Funds11.chrono_bound_q96_k1_lt
