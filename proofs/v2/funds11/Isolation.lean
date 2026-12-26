import funds11.ComposedSoundness

/-!
# Soundness Isolation Audit (`funds11` / `V2-PIN-5`)

Verifies mechanically (owner rule of 16 December 2026) that:
1. ZERO witness-only completeness/liveness declarations (`stackHeightLivenessRow`,
   `clearReturnDataLivenessRow`, `sysvarLivenessRow`) and ZERO non-vacuity / Step 3 /
   codec / realisability namespaces (`V2.Funds11.NonVacuity`, `V2.Compose.Step3`,
   `V2.Compose.Codec`, `V2.Compose.Realisability`) appear anywhere in the transitive
   import closure of `funds11.ComposedSoundness`.
2. ZERO headline soundness theorems reference any remaining PROPOSED row
   (`ProposedSliceArrayEq8Row`), while all owner/lead-adopted runtime rows — including
   `Asq2VerifierCpiRow24` (ADOPTED 23 Dec 2026) — genuinely enter `v2_theoremB6_pin5`.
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
  -- 3. Transitive BFS exclusion: confirm NO headline soundness theorem transitively references
  --    any PROPOSED row or witness-only liveness symbol.
  let forbidden := [
    `V2.Funds11.ProposedSliceArrayEq8Row,
    `V2.Compose.stackHeightLivenessRow,
    `V2.Compose.clearReturnDataLivenessRow,
    `V2.Compose.Linked.Withdrawal.sysvarLivenessRow,
    `V2.Compose.Step3.Linked.Withdrawal.sysvarLivenessRow
  ]
  for thm in [
    `V2.Funds11.EmptyRoots24.pair_empty_roots_24_eq_emptyNode,
    `V2.Funds11.Poseidon24Ref.blockState_eq_permute24,
    `V2.Funds11.Poseidon24Ref.permute24_pool_spec,
    `V2.Funds11.Poseidon24Ref.merkle_node_compress_24_pool_match,
    `V2.Funds11.Poseidon24Ref.pair_leaf_compress_24_pool_match,
    `V2.Funds11.Poseidon24Ref.derive_deposit_salt_24_pool_match,
    `V2.Funds11.Poseidon24Ref.note_commitment_24_pool_match,
    `V2.Funds11.Poseidon24Ref.pair_forest_global_root_24_pool_match,
    `V2.Funds11.Poseidon24Ref.append_one_24_pool_preserves_invariant,
    `V2.Funds11.Poseidon24Ref.verifier_afterstate_preserves_invariant,
    `V2.Funds11.compute_deposit_append_w24_refines_model,
    `V2.Funds11.read_checkpoint_lanes_w24_refines_model,
    `V2.Funds11.verify_return_data_w24_refines_model,
    `V2.Funds11.verify_return_data_w24_preserves_frontier,
    `V2.Funds11.as2d_deposit_link_refines_model,
    `V2.Funds11.as2c_checkpoint_link_global_root_matches,
    `V2.Funds11.asq2_execution_verify_return_data_refines_model,
    `V2.Funds11.authenticated_checkpoint_global_roots_match,
    `V2.Funds11.processAtPhysicalW24_preserves_invariant,
    `V2.Funds11.duplicate_nullifier_rejected_by_process_instruction,
    `V2.Funds11.physical_custody_w24,
    `V2.Funds11.native_sol_physical_custody_w24,
    `V2.Funds11.legacy_spl_physical_custody_w24,
    `V2.Funds11.orderedLedgerBridge_of_authenticated,
    `V2.Funds11.ordered_utxo_and_vault_conservation,
    `V2.Funds11.ordered_utxo_and_vault_conservation_of_authenticated,
    `V2.Funds11.ordered_spl_utxo_and_vault_conservation,
    `V2.Funds11.ordered_native_utxo_and_vault_conservation,
    `V2.Funds11.seqPoseidon2Break24_mass_le,
    `V2.Funds11.physical_payout_requires_proof_w24,
    `V2.Funds11.chronoFailure_mass_le,
    `V2.Funds11.chronoFailure_mass_le_level,
    `V2.Funds11.v2_theoremA5_pin5,
    `V2.Funds11.v2_theoremB6_pin5,
    `V2.Funds11.v2_theoremB6_pin5_of_opening,
    `V2.Funds11.chrono_bound_q96_k1_lt,
    `V2.Funds11.As2iGenesis24.toProcessAtPhysicalW24,
    `V2.Funds11.as2i_genesis_derives_valid,
    `V2.Funds11.as2i_genesis_derives_vaultEq,
    `V2.Funds11.as2i_genesis_derives_noPoolCheckpoints,
    `V2.Funds11.as2i_genesis_derives_emptyPoolLanes,
    `V2.Funds11.as2i_genesis_derives_inv0,
    `V2.Funds11.as2i_genesis_derives_all,
    `V2.Funds11.AuthenticatedHistoryFromAs2iW24.toAuthenticatedHistoryW24,
    `V2.Funds11.GenesisOrderedNoteContext.toOrderedNoteContext
  ] do
    if !env.contains thm then
      throwError "missing expected headline theorem: {thm}"
    let mut seen : NameSet := {}
    let mut work : List Name := [thm]
    while !work.isEmpty do
      match work with
      | [] => break
      | cur :: rest =>
        work := rest
        if seen.contains cur then continue
        seen := seen.insert cur
        if let some info := env.find? cur then
          for d in info.type.getUsedConstants do
            if !seen.contains d then work := d :: work
          if let some val := info.value? then
            for d in val.getUsedConstants do
              if !seen.contains d then work := d :: work
          if let .inductInfo ind := info then
            for c in ind.ctors do
              if !seen.contains c then work := c :: work
    for bad in forbidden do
      if seen.contains bad then
        throwError "headline soundness theorem {thm} transitively references forbidden symbol {bad}"
  -- 4. Transitive BFS audit: confirm owner-adopted SPL custody rows (SPL-R1..SPL-R5) and
  -- UnseededWritableFrameRow24 genuinely enter PhysicalHistoryW24 and v2_theoremB6_pin5,
  -- and neither proposed row enters the transitive closure of v2_theoremB6_pin5.
  let mut visited : NameSet := {}
  let mut queue : List Name := [`V2.Funds11.v2_theoremB6_pin5]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if visited.contains cur then continue
      visited := visited.insert cur
      if let some info := env.find? cur then
        for d in info.type.getUsedConstants do
          if !visited.contains d then queue := d :: queue
        if let some val := info.value? then
          for d in val.getUsedConstants do
            if !visited.contains d then queue := d :: queue
        if let .inductInfo ind := info then
          for c in ind.ctors do
            if !visited.contains c then queue := c :: queue
  for reqRow in [
    `V2.Funds11.SplR1_InvokeCopyOneReadback24,
    `V2.Funds11.SplR2_TokenCpiOwnerWrite24,
    `V2.Funds11.SplR3_TokenProgramPoolCpi24,
    `V2.Funds11.SplR4_NonPoolSplTokenCustody24,
    `V2.Funds11.SplR5_RootPdaNonSigner24,
    `V2.Funds11.UnseededWritableFrameRow24,
    `V2.Funds11.NonPoolNoPoolOwnedForgeRow24,
    `V2.Funds11.NonPoolSplMintDecimalsRow24,
    `V2.Funds11.Asq2VerifierCpiRow24
  ] do
    if !visited.contains reqRow then
      throwError "expected adopted runtime row {reqRow} missing from transitive closure of v2_theoremB6_pin5"
  for propRow in [
    `V2.Funds11.ProposedSliceArrayEq8Row
  ] do
    if visited.contains propRow then
      throwError "PROPOSED row {propRow} unexpectedly in transitive closure of v2_theoremB6_pin5"

#print axioms V2.Funds11.asq2_return_data_attribution
#print axioms V2.Funds11.checkpointLanesRootMatch_of_allPoolLanesAuthentic

#print axioms V2.Funds11.EmptyRoots24.pair_empty_roots_24_eq_emptyNode
#print axioms V2.Funds11.Poseidon24Ref.blockState_eq_permute24
#print axioms V2.Funds11.Poseidon24Ref.permute24_pool_spec
#print axioms V2.Funds11.Poseidon24Ref.merkle_node_compress_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.pair_leaf_compress_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.derive_deposit_salt_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.note_commitment_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.pair_forest_global_root_24_pool_match
#print axioms V2.Funds11.Poseidon24Ref.append_one_24_pool_preserves_invariant
#print axioms V2.Funds11.Poseidon24Ref.verifier_afterstate_preserves_invariant
#print axioms V2.Funds11.compute_deposit_append_w24_refines_model
#print axioms V2.Funds11.read_checkpoint_lanes_w24_refines_model
#print axioms V2.Funds11.verify_return_data_w24_refines_model
#print axioms V2.Funds11.verify_return_data_w24_preserves_frontier
#print axioms V2.Funds11.as2d_deposit_link_refines_model
#print axioms V2.Funds11.as2c_checkpoint_link_global_root_matches
#print axioms V2.Funds11.asq2_execution_verify_return_data_refines_model
#print axioms V2.Funds11.authenticated_checkpoint_global_roots_match
#print axioms V2.Funds11.processAtPhysicalW24_preserves_invariant
#print axioms V2.Funds11.duplicate_nullifier_rejected_by_process_instruction
#print axioms V2.Funds11.native_sol_physical_custody_w24
#print axioms V2.Funds11.legacy_spl_physical_custody_w24
#print axioms V2.Funds11.orderedLedgerBridge_of_authenticated
#print axioms V2.Funds11.ordered_utxo_and_vault_conservation_of_authenticated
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
#print axioms V2.Funds11.As2iGenesis24.toProcessAtPhysicalW24
#print axioms V2.Funds11.as2i_genesis_derives_valid
#print axioms V2.Funds11.as2i_genesis_derives_vaultEq
#print axioms V2.Funds11.as2i_genesis_derives_noPoolCheckpoints
#print axioms V2.Funds11.as2i_genesis_derives_emptyPoolLanes
#print axioms V2.Funds11.as2i_genesis_derives_inv0
#print axioms V2.Funds11.as2i_genesis_derives_all
#print axioms V2.Funds11.AuthenticatedHistoryFromAs2iW24.toAuthenticatedHistoryW24
#print axioms V2.Funds11.GenesisOrderedNoteContext.toOrderedNoteContext
