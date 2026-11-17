import AspisCombinedTerminal30

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result Logged28
noncomputable section

/-- Successful generic verifier dispatch executes precisely form 6 once. The
instruction and infos are the actual builder results, not reconstructed names. -/
theorem verifier_log_exact {V : Type} (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier inst)
      plan proof master checkpoint lane registry program checkpoints (v,initial) = .ok (.Ok answer,(after,out))) :
    ∃ ix infos returnedProgram returnedBytes,
      inst.invoke_for_return_data_v1 v ix infos = .ok (.Ok (some (returnedProgram,returnedBytes)),after) ∧
      out = initial ++ [.invoke_for_return_data v after ix infos (.Ok (some (returnedProgram,returnedBytes)))] := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  pool_try
  pool_try
  pool_try
  by_cases hl : Slice.len registry = 2#usize
  case neg =>
    have hn : (Slice.len registry != 2#usize) = true := by simpa using hl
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
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨ai, back⟩, hclone, h⟩ := bind_ok_inv _ _ _ h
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
        have hend : nextRuntime = (after,out) := by
          accepted_steps h
          all_goals exact congrArg Prod.snd (Result.ok_injective h)
        rw [hend] at hinvoke
        dsimp only [loggedVerifier] at hinvoke
        obtain ⟨⟨ret,st⟩,hc,he⟩ := bind_ok_inv _ _ _ hinvoke
        dsimp only [Aeneas.Std.uncurry] at he
        have he := Result.ok_injective he
        cases he
        exact ⟨_,_,program,data,hc,rfl⟩

#print axioms verifier_log_exact
end
end AspisRefine.Pool.Combined30
