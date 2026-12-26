import funds12.ComposedSoundness

/-!
# Soundness Isolation Audit (`funds12` / `V2-PIN-5`)

Verifies mechanically (owner rule of 16 December 2026 + `funds12` mandate) that:
1. ZERO witness-only completeness/liveness declarations (`stackHeightLivenessRow`,
   `clearReturnDataLivenessRow`, `sysvarLivenessRow`) and ZERO witness-only / Step-3 /
   codec / realisability namespaces (`V2.Funds12.Step3Discharge`, `V2.Funds11.NonVacuity`,
   `V2.Compose.Step3`, `V2.Compose.Step3.Capture`, `V2.Compose.Codec`,
   `V2.Compose.Realisability`) appear anywhere in the transitive import closure of
   `funds12.ComposedSoundness`.
2. ZERO headline `funds12` soundness theorems reference `ProposedSliceArrayEq8Row`,
   `TwoSliceAgreement`, `OtherCalls`, `V2.Compose.Experiment.SerialReduction`, or
   `V2.Compose.Experiment.Reduction`, while all adopted runtime rows (including the 23 Dec
   2026 adopted `Asq2VerifierCpiRow24`) genuinely enter all four headline theorems
   (`v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, and
   `v2_theoremB6_pin5_level`).
3. Prints `#print axioms` for every headline `funds12` soundness theorem.
-/

open Lean

run_cmd do
  let env ← getEnv
  -- 1. Check forbidden witness-only namespaces do not appear anywhere in the environment.
  for ns in [
    `V2.Funds12.Step3Discharge,
    `V2.Funds11.NonVacuity,
    `V2.Compose.Step3,
    `V2.Compose.Step3.Capture,
    `V2.Compose.Codec,
    `V2.Compose.Realisability
  ] do
    for (n, _) in env.constants do
      if ns.isPrefixOf n then
        throwError "unexpected witness-only namespace dependency: {n}"
  -- 2. Check specific witness-only liveness row names and COMPOSE6 residual premises do not exist.
  for bad in [
    `V2.Compose.stackHeightLivenessRow,
    `V2.Compose.clearReturnDataLivenessRow,
    `V2.Compose.Linked.Withdrawal.sysvarLivenessRow,
    `V2.Compose.Step3.Linked.Withdrawal.sysvarLivenessRow,
    `V2.Compose.Step3.Capture.TwoSliceAgreement,
    `V2.Compose.Step3.Capture.OtherCalls
  ] do
    if env.contains bad then
      throwError "unexpected witness-only or discharged residual symbol in soundness environment: {bad}"
  -- 3. Check no headline funds12 soundness theorem references ProposedSliceArrayEq8Row,
  --    SerialReduction, or Reduction.
  let forbidden := [
    `V2.Funds11.ProposedSliceArrayEq8Row,
    `V2.Compose.Experiment.SerialReduction,
    `V2.Compose.Experiment.Reduction,
    `V2.Compose.Experiment.GamesFor
  ]
  let headlines := [
    `V2.Funds12.statementValid_of_recorded,
    `V2.Funds12.call_recorded_of_sublist,
    `V2.Funds12.canonical_offer_of_acceptedOn,
    `V2.Funds12.commonCaller_publicBytes_and_nullifier_eq,
    `V2.Funds12.call_unique_of_matchesOffer,
    `V2.Funds12.auth_master_domain_eq_payment,
    `V2.Funds12.verifiedAt_unique,
    `V2.Funds12.invokedOn_unique,
    `V2.Funds12.invokedOn_two_slices,
    `V2.Funds12.acceptedW24_iff_exists_on,
    `V2.Funds12.invokedOn_of_acceptedOn,
    `V2.Funds12.invokedOn_unique_of_acceptedOn,
    `V2.Funds12.canonical_offer_of_acceptedOnRO,
    `V2.Funds12.ExecutedPhysicalRuntime.sound_call,
    `V2.Funds12.ExecutedVisibleRuntime.matchesCall_and_recorded_of_spend,
    `V2.Funds12.executedGame_of_visibleRuntimeOn,
    `V2.Funds12.visibleRuntimeOn_of_executed,
    `V2.Funds12.tr_ask_consistent,
    `V2.Funds12.recorded_tr_ask_to_tr_pure_final,
    `V2.Funds12.wireRunBatch_cost_le,
    `V2.Funds12.wireBatchSteps_le,
    `V2.Funds12.wireAccounted_within,
    `V2.Funds12.wireAlgorithm_eq_of_offerAgree,
    `V2.Funds12.viewOfferRedirect_of_redirectOn,
    `V2.Funds12.viewOfferRedirect_of_redirectOn_executed,
    `V2.Funds12.sim_viewOfferRedirect_hits,
    `V2.Funds12.simulate_view_of_privacyLimit,
    `V2.Funds12.variable_redirectOn_core,
    `V2.Funds12.variable_redirectOn_core_executed,
    `V2.Funds12.variable_redirectOn_le,
    `V2.Funds12.variable_redirectOn_le_executed,
    `V2.Funds12.variable_redirectOn_level_le,
    `V2.Funds12.variable_redirectOn_level_le_executed,
    `V2.Funds12.v2_theoremA5_pin5,
    `V2.Funds12.v2_theoremA5_pin5_call,
    `V2.Funds12.v2_theoremB6_pin5,
    `V2.Funds12.v2_theoremB6_pin5_level,
    `V2.Funds12.v2_theoremA5_pin5_postGenesis,
    `V2.Funds12.v2_theoremA5_pin5_call_postGenesis,
    `V2.Funds12.v2_theoremB6_pin5_postGenesis,
    `V2.Funds12.v2_theoremB6_pin5_level_postGenesis,
    `V2.Funds12.v2_theoremA5_pin5_compat,
    `V2.Funds12.v2_theoremA5_pin5_of_physical,
    `V2.Funds12.v2_theoremB6_pin5_compat,
    `V2.Funds12.v2_theoremB6_pin5_level_compat,
    `V2.Funds12.acceptedW24OnRO_of_sha_and_traceContains,
    `V2.Funds12.verifierRoLogged24_iff_traceContains,
    `V2.Funds12.recorded_empty_false_of_request,
    `V2.Funds12.submittedOfSpend_impossible_zero_slots,
    `V2.Funds12.genesis_derives_experiment_base,
    `V2.Funds12.acceptedW24On_of_genesis_history
  ]
  for thm in headlines do
    let some info := env.find? thm
      | throwError "missing expected headline theorem: {thm}"
    let mut used := info.type.getUsedConstants
    if let some val := info.value? then
      used := used ++ val.getUsedConstants
    for bad in forbidden do
      if used.contains bad then
        throwError "headline soundness theorem {thm} unexpectedly references {bad}"
  -- 4. Transitive BFS audit across ALL headline theorems: confirm owner-adopted SPL custody rows
  --    (SPL-R1..SPL-R5), UnseededWritableFrameRow24, PoolAccountMetaRow24,
  --    NativeInitVaultReadback24 (SignedCopyOwnerAndAccountReadbackRow24), and the 23 Dec adopted
  --    runtime rows (NonPoolNoPoolOwnedForgeRow24, NonPoolSplMintDecimalsRow24, Asq2VerifierCpiRow24)
  --    genuinely enter all four headline theorems, and NO PROPOSED row enters the transitive
  --    closure of ANY headline theorem.
  let reqRows := [
    `V2.Funds11.SplR1_InvokeCopyOneReadback24,
    `V2.Funds11.SplR2_TokenCpiOwnerWrite24,
    `V2.Funds11.SplR3_TokenProgramPoolCpi24,
    `V2.Funds11.SplR4_NonPoolSplTokenCustody24,
    `V2.Funds11.SplR5_RootPdaNonSigner24,
    `V2.Funds11.UnseededWritableFrameRow24,
    `V2.Funds11.PoolAccountMetaRow24,
    `V2.Funds11.NativeInitVaultReadback24,
    `V2.Funds11.NonPoolNoPoolOwnedForgeRow24,
    `V2.Funds11.NonPoolSplMintDecimalsRow24,
    `V2.Funds11.Asq2VerifierCpiRow24
  ]
  for target in [
    `V2.Funds12.v2_theoremA5_pin5,
    `V2.Funds12.v2_theoremA5_pin5_call,
    `V2.Funds12.v2_theoremB6_pin5,
    `V2.Funds12.v2_theoremB6_pin5_level
  ] do
    let mut visited : NameSet := {}
    let mut queue : List Name := [target]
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
    for reqRow in reqRows do
      if !visited.contains reqRow then
        throwError "expected adopted runtime row {reqRow} missing from transitive closure of {target}"
  let mut allVisited : NameSet := {}
  let mut allQueue : List Name := headlines
  while !allQueue.isEmpty do
    match allQueue with
    | [] => break
    | cur :: rest =>
      allQueue := rest
      if allVisited.contains cur then continue
      allVisited := allVisited.insert cur
      if let some info := env.find? cur then
        for d in info.type.getUsedConstants do
          if !allVisited.contains d then allQueue := d :: allQueue
        if let some val := info.value? then
          for d in val.getUsedConstants do
            if !allVisited.contains d then allQueue := d :: allQueue
        if let .inductInfo ind := info then
          for c in ind.ctors do
            if !allVisited.contains c then allQueue := c :: allQueue
  for propRow in [
    `V2.Funds11.ProposedSliceArrayEq8Row
  ] do
    if allVisited.contains propRow then
      throwError "PROPOSED row {propRow} unexpectedly in transitive closure of funds12 headline theorems"

#print axioms V2.Funds12.statementValid_of_recorded
#print axioms V2.Funds12.call_recorded_of_sublist
#print axioms V2.Funds12.canonical_offer_of_acceptedOn
#print axioms V2.Funds12.commonCaller_publicBytes_and_nullifier_eq
#print axioms V2.Funds12.call_unique_of_matchesOffer
#print axioms V2.Funds12.auth_master_domain_eq_payment
#print axioms V2.Funds12.verifiedAt_unique
#print axioms V2.Funds12.invokedOn_unique
#print axioms V2.Funds12.invokedOn_two_slices
#print axioms V2.Funds12.acceptedW24_iff_exists_on
#print axioms V2.Funds12.invokedOn_of_acceptedOn
#print axioms V2.Funds12.invokedOn_unique_of_acceptedOn
#print axioms V2.Funds12.canonical_offer_of_acceptedOnRO
#print axioms V2.Funds12.ExecutedPhysicalRuntime.sound_call
#print axioms V2.Funds12.ExecutedVisibleRuntime.matchesCall_and_recorded_of_spend
#print axioms V2.Funds12.executedGame_of_visibleRuntimeOn
#print axioms V2.Funds12.visibleRuntimeOn_of_executed
#print axioms V2.Funds12.tr_ask_consistent
#print axioms V2.Funds12.recorded_tr_ask_to_tr_pure_final
#print axioms V2.Funds12.wireRunBatch_cost_le
#print axioms V2.Funds12.wireBatchSteps_le
#print axioms V2.Funds12.wireAccounted_within
#print axioms V2.Funds12.wireAlgorithm_eq_of_offerAgree
#print axioms V2.Funds12.viewOfferRedirect_of_redirectOn
#print axioms V2.Funds12.viewOfferRedirect_of_redirectOn_executed
#print axioms V2.Funds12.sim_viewOfferRedirect_hits
#print axioms V2.Funds12.simulate_view_of_privacyLimit
#print axioms V2.Funds12.variable_redirectOn_core
#print axioms V2.Funds12.variable_redirectOn_core_executed
#print axioms V2.Funds12.variable_redirectOn_le
#print axioms V2.Funds12.variable_redirectOn_le_executed
#print axioms V2.Funds12.variable_redirectOn_level_le
#print axioms V2.Funds12.variable_redirectOn_level_le_executed
#print axioms V2.Funds12.v2_theoremA5_pin5
#print axioms V2.Funds12.v2_theoremA5_pin5_call
#print axioms V2.Funds12.v2_theoremB6_pin5
#print axioms V2.Funds12.v2_theoremB6_pin5_level
#print axioms V2.Funds12.v2_theoremA5_pin5_postGenesis
#print axioms V2.Funds12.v2_theoremA5_pin5_call_postGenesis
#print axioms V2.Funds12.v2_theoremB6_pin5_postGenesis
#print axioms V2.Funds12.v2_theoremB6_pin5_level_postGenesis
#print axioms V2.Funds12.v2_theoremA5_pin5_compat
#print axioms V2.Funds12.v2_theoremA5_pin5_of_physical
#print axioms V2.Funds12.v2_theoremB6_pin5_compat
#print axioms V2.Funds12.v2_theoremB6_pin5_level_compat
#print axioms V2.Funds12.acceptedW24OnRO_of_sha_and_traceContains
#print axioms V2.Funds12.verifierRoLogged24_iff_traceContains
#print axioms V2.Funds12.recorded_empty_false_of_request
#print axioms V2.Funds12.submittedOfSpend_impossible_zero_slots
#print axioms V2.Funds12.genesis_derives_experiment_base
#print axioms V2.Funds12.acceptedW24On_of_genesis_history
