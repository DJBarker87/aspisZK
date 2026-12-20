import E2EPortHNightMarkerSha
import E2EPortHNightDeliverySha

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw

instance : Monad Trace where
  pure a := Trace.lift (.ok a)
  bind := Trace.bind

theorem outcome_step {α β : Type} (source : Trace α) (r : Result α)
    (k : α → Trace β) (f : α → Result β) (head : outcome sdkDigest source = r)
    (tail : ∀ a, outcome sdkDigest (k a) = f a) :
    outcome sdkDigest (source >>= k) = Aeneas.Std.bind r f := by
  change outcome sdkDigest (source.bind k) = _
  simp only [outcome_bind, head, tail]

theorem outcome_if {α : Type} (c : Prop) [Decidable c]
    (a b : Trace α) (x y : Result α)
    (yes : outcome sdkDigest a = x) (no : outcome sdkDigest b = y) :
    outcome sdkDigest (if c then a else b) = if c then x else y := by
  by_cases h : c
  · simpa only [ite_eq_left h] using yes
  · simpa only [ite_eq_right h] using no

private theorem outcome_pure {α : Type} (a : α) :
    outcome sdkDigest (pure a : Trace α) = .ok a := rfl

macro "pool_sha_outcome" "(" law:tacticSeq ")" : tactic => `(tactic|
  repeat' first
    | apply outcome_pure
    | apply outcome_lift
    | (with_reducible rfl)
    | (solve | $law)
    | (apply outcome_step
       case' tail => intro arg
                     try casesm* _ × _
                     try casesm* core.result.Result _ _
                     try casesm* core.ops.control_flow.ControlFlow _ _)
    | apply outcome_if
    | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry])
    | split)

def markerAddress
  (program_id : solana_pubkey.Pubkey) (master : solana_pubkey.Pubkey)
  (canonical_nullifier_encoding : Array Std.U8 32#usize) :
  Trace (core.result.Result (solana_pubkey.Pubkey × (Array Std.U8 32#usize))
    solana_program_error.ProgramError)
  := do
  let r ← Trace.lift (
    aspis_statement.atomic_statement.decode_digest_canonical
      canonical_nullifier_encoding)
  let r1 ← Trace.lift (
    core.result.Result.map_err
      nullifier.pool_v1_pair_forest_nullifier_marker_address.closure.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1ProgramError
      r ())
  let cf ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r1)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let seed ←
      markerSeed master
        canonical_nullifier_encoding
    let r2 ← Trace.lift (nullifier.pool_v1_pair_forest_marker_seed_str_v1 seed)
    let cf1 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r2)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r3 ← Trace.lift (solana_pubkey.Pubkey.create_with_seed master val program_id)
      let r4 ← Trace.lift (
        core.result.Result.map_err
          nullifier.pool_v1_pair_forest_nullifier_marker_address.closure_1.Insts.CoreOpsFunctionFnOnceTuplePubkeyErrorPoolV1ProgramError
          r3 ())
      let cf2 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r4)
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        pure (core.result.Result.Ok (val1, seed))
      | core.ops.control_flow.ControlFlow.Break residual =>
        Trace.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (solana_pubkey.Pubkey × (Array Std.U8 32#usize))
          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
          residual)
    | core.ops.control_flow.ControlFlow.Break residual =>
      Trace.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (solana_pubkey.Pubkey × (Array Std.U8 32#usize))
        (core.convert.FromSame solana_program_error.ProgramError) residual)
  | core.ops.control_flow.ControlFlow.Break residual =>
    Trace.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (solana_pubkey.Pubkey × (Array Std.U8 32#usize))
      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
      residual)

theorem markerAddress_sdk (program master : solana_pubkey.Pubkey) (nf : DigestBytes) :
    outcome sdkDigest (markerAddress program master nf) =
      nullifier.pool_v1_pair_forest_nullifier_marker_address program master nf := by
  unfold markerAddress nullifier.pool_v1_pair_forest_nullifier_marker_address
  pool_sha_outcome (apply markerSeed_sdk)

def planMarker
  (program_id : solana_pubkey.Pubkey)
  (marker_account : solana_account_info.AccountInfo)
  (marker : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1) :
  Trace (core.result.Result nullifier.PlannedPairForestNullifierMarkerV1
    solana_program_error.ProgramError)
  := do
  let r ← Trace.lift (
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      marker)
  let r1 ← Trace.lift (
    core.result.Result.map_err
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1NullifierMarkerFormatErrorPoolV1ProgramError
      r ())
  let cf ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r1)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pool ← Trace.lift (solana_pubkey.Pubkey.new_from_array marker.pool)
    let a ← Trace.lift (
      aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1.canonical_nullifier_encoding
        marker)
    let r2 ←
      markerAddress program_id pool a
    let cf1 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r2)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (expected_address, seed) := val1
      let b ← Trace.lift (
        core.cmp.PartialEq.ne.trait_default
          solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey marker_account.key
          expected_address)
      if b
      then
        let pe ← Trace.lift (
          core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.InvalidNullifierMarkerAddress)
        pure (core.result.Result.Err pe)
      else
        let b1 ← Trace.lift (
          solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
            marker_account.key pool)
        if b1
        then
          let pe ← Trace.lift (
            core.convert.IntoFrom.into
              solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
              error.PoolV1ProgramError.InvalidNullifierMarkerAddress)
          pure (core.result.Result.Err pe)
        else
          let r3 ← Trace.lift (
            nullifier.classify_nullifier_marker_account_v1 program_id
              marker_account)
          let cf2 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r3)
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            pure (core.result.Result.Ok
              { preparation := val2, seed, encoded_marker := val })
          | core.ops.control_flow.ControlFlow.Break residual =>
            Trace.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              nullifier.PlannedPairForestNullifierMarkerV1
              (core.convert.FromSame solana_program_error.ProgramError)
              residual)
    | core.ops.control_flow.ControlFlow.Break residual =>
      Trace.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        nullifier.PlannedPairForestNullifierMarkerV1 (core.convert.FromSame
        solana_program_error.ProgramError) residual)
  | core.ops.control_flow.ControlFlow.Break residual =>
    Trace.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      nullifier.PlannedPairForestNullifierMarkerV1
      solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
      residual)

theorem planMarker_sdk (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (marker : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1) :
    outcome sdkDigest (planMarker program account marker) =
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account marker := by
  unfold planMarker nullifier.plan_pair_forest_nullifier_marker_consumption_v1
  pool_sha_outcome (apply markerAddress_sdk)

def requireDelivery
  (program_id : solana_pubkey.Pubkey)
  (sysvar : solana_account_info.AccountInfo)
  (request :
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  :
  Trace (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let p ← Trace.lift (solana_sdk_ids.sysvar.instructions.ID)
  let b ← Trace.lift (
    core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey sysvar.key p)
  if b
  then
    let pe ← Trace.lift (
      core.convert.IntoFrom.into
        solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
        error.PoolV1ProgramError.InvalidInstructionsSysvar)
    pure (core.result.Result.Err pe)
  else
    if sysvar.is_writable
    then
      let pe ← Trace.lift (
        core.convert.IntoFrom.into
          solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
          error.PoolV1ProgramError.InvalidInstructionsSysvar)
      pure (core.result.Result.Err pe)
    else
      if sysvar.is_signer
      then
        let pe ← Trace.lift (
          core.convert.IntoFrom.into
            solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
            error.PoolV1ProgramError.InvalidInstructionsSysvar)
        pure (core.result.Result.Err pe)
      else
        match request.public with
        |
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer
          p1 =>
          let (r, _) ← Trace.lift (solana_account_info.AccountInfo.try_borrow_data sysvar)
          match r with
          | core.result.Result.Ok data =>
            let s ← Trace.lift (core.cell.Ref.Insts.CoreOpsDerefDeref.deref data)
            let a ← Trace.lift (solana_pubkey.Pubkey.to_bytes program_id)
            delivery s a false
              p1.delivery_digest
          | core.result.Result.Err _ =>
            let pe ← Trace.lift (
              core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.InvalidInstructionsSysvar)
            pure (core.result.Result.Err pe)
        |
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal
          p1 =>
          let (r, _) ← Trace.lift (solana_account_info.AccountInfo.try_borrow_data sysvar)
          match r with
          | core.result.Result.Ok data =>
            let s ← Trace.lift (core.cell.Ref.Insts.CoreOpsDerefDeref.deref data)
            let a ← Trace.lift (solana_pubkey.Pubkey.to_bytes program_id)
            delivery s a true
              p1.delivery_digest
          | core.result.Result.Err _ =>
            let pe ← Trace.lift (
              core.convert.IntoFrom.into
                solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                error.PoolV1ProgramError.InvalidInstructionsSysvar)
            pure (core.result.Result.Err pe)

theorem requireDelivery_sdk (program : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    outcome sdkDigest (requireDelivery program sysvar request) =
      pair_forest.require_delivery_carrier_v1 program sysvar request := by
  unfold requireDelivery pair_forest.require_delivery_carrier_v1
  cases request.public <;> pool_sha_outcome (apply delivery_sdk)

#print axioms markerAddress_sdk
#print axioms planMarker_sdk
#print axioms requireDelivery_sdk

end AspisE2E.PortH.Night.Sha
