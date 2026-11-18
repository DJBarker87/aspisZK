import AspisStateRawCommitted11
import AspisPaymentConcrete
import AspisPaymentResultAgreement
import AspisPublishedNullifier
import AspisPoolTerminalRequestTransport

set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisRefine.State.RawNullifier12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open aspis_statement.pool_v1.pair_forest_terminal
theorem runtime_decoded12 {R : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated, runtimeOut)) :
    ∃ metas infos program data nextRuntime,
      inst.invoke_for_return_data_v1 runtime
        {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes} infos =
          .ok (.Ok (some (program,data)),nextRuntime) ∧
      core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
        program plan.selected_verifier = .ok false ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok authenticated.value) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  pool_try
  pool_try
  pool_try
  by_cases hl : Slice.len registry_accounts = 2#usize
  case neg =>
    have hn : (Slice.len registry_accounts != 2#usize) = true := by simpa using hl
    simp only [hn, ite_true] at h
    split at h <;> simp at h
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  try simp only [Aeneas.Std.lift, bind_ok] at h
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  try simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨returned,nextRuntime⟩,hinvoke,h⟩ := bind_ok_inv _ _ _ h
  try dsimp only [Aeneas.Std.uncurry] at h
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok returned =>
    try dsimp only [Aeneas.Std.uncurry] at h
    try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    cases returned with
    | none =>
      try dsimp only [Aeneas.Std.uncurry] at h
      pool_take
      simp at h
    | some value =>
      rcases value with ⟨program,data⟩
      try dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [ite_true] at h
        pool_take
        simp at h
      | false =>
        simp only [Bool.false_eq_true,ite_false] at h
        pool_take
        split at h
        · trace_steps h
        · obtain ⟨decoded,hd,h⟩ := bind_ok_inv _ _ _ h
          cases decoded with
          | Err e =>
            unfold core.result.Result.map_err at h
            trace_steps h
          | Ok value =>
            simp only [core.result.Result.map_err,bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch] at h
            trace_steps h
            all_goals
              have he := Result.ok_injective h
              cases he
              exact ⟨_,_,program,data,_,hinvoke,hb,by
                have views : data.deref = data.slice := by
                  apply Slice.ext
                  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
                simpa only [views] using hd⟩


theorem digest_eq12 (a b : RawDesign1.Nullifier1)
    (h : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok false) : a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq,he,h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    (Array.to_slice a) (Array.to_slice b) (by intro x y; simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, core.cmp.PartialEq.ne.default])
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice] using congrArg Slice.val hab


theorem result_request12 (common : PoolV1PairForestTerminalCommonV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (result : PoolV1PairForestTerminalResultV1)
    (h : validate_pool_v1_pair_forest_terminal_result_against_statement_v1 (.Withdrawal common pub) result = .ok (.Ok ())) :
    result.nullifier = pub.nullifier := by
  unfold validate_pool_v1_pair_forest_terminal_result_against_statement_v1 at h
  pool_try
  pool_try
  simp only [PoolV1PairForestTerminalStatementV1.common,
    PoolV1PairForestTerminalStatementV1.transition_kind,
    PoolV1PairForestTerminalStatementV1.nullifier,bind_ok] at h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true,ite_false] at h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true,ite_false] at h
        split at h
        · simp at h
        · obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
          cases b with
          | true => simp at h
          | false => exact digest_eq12 _ _ hb

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @runtime_decoded12
#check @result_request12
#print axioms runtime_decoded12
#print axioms result_request12
end AspisRefine.State.RawNullifier12
end
