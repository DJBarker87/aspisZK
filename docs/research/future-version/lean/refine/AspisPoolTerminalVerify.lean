import AspisPoolRuntimeAcceptance
import AspisPoolTerminalValidation
import AspisPoolTerminalRanges

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Both emitted wrapping slice endpoints are exact on successful executions. -/
def terminalRangesNoWrap (layout : pair_forest.PairForestSpendLayoutV1) : Prop :=
  (Usize.wrapping_add layout.registry_start 2#usize).val = layout.registry_start.val + 2 ∧
  ∀ i, layout.verifier_checkpoint_index = some i →
    (Usize.wrapping_add i 1#usize).val = i.val + 1

/-- Successful terminal verification called its host on inputs.request,
received an authenticated result, and passed that same request and result to
the actual authenticated terminal validator. Both wrapping endpoints are
proved exact from the successful source range reads. -/
theorem verify_terminal_calls {H : Type}
    (inst : pair_forest.PairForestTerminalHostV1 H) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : U64)
    (host hostOut : H) (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1 inst program_id accounts inputs layout current_slot host =
      .ok (.Ok verified,hostOut)) :
    terminalRangesNoWrap layout ∧
    ∃ master checkpoint lane registry verifier proof verifierCheckpoint authenticated,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts 1#usize = .ok checkpoint ∧
      Slice.index_usize accounts 2#usize = .ok lane ∧
      inst.verify host program_id master checkpoint lane inputs.master.verifier_policy registry
        verifier proof verifierCheckpoint inputs.request current_slot = .ok (.Ok authenticated,hostOut) ∧
      pair_forest.validate_authenticated_terminal_result_v1 master.key checkpoint.key lane.key
        inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request authenticated.value = .ok (.Ok ()) ∧
      verified.authenticated = authenticated := by
  unfold pair_forest.verify_terminal_v1 at h
  obtain ⟨master,hm,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨checkpoint,hc,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨lane,hl,h⟩ := bind_ok_inv _ _ _ h
  try simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨registry,hr,h⟩ := bind_ok_inv _ _ _ h
  have hreg := successful_range_add_no_wrap accounts registry layout.registry_start 2#usize hr
  obtain ⟨verifier,hv,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨proof,hp,h⟩ := bind_ok_inv _ _ _ h
  cases hci : layout.verifier_checkpoint_index with
  | none =>
    simp only [hci] at h
    obtain ⟨verifierCheckpoint,hvc,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨returned,host1⟩,hverify,h⟩ := bind_ok_inv _ _ _ h
    try dsimp only [Aeneas.Std.uncurry] at h
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok authenticated =>
      try dsimp only [Aeneas.Std.uncurry] at h
      try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
      obtain ⟨checked,hcheck,h⟩ := bind_ok_inv _ _ _ h
      cases checked with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok unit =>
        cases unit
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        pool_try
        pool_try
        have he := Result.ok_injective h
        have hhost := congrArg Prod.snd he
        have hout := core.result.Result.Ok.inj (congrArg Prod.fst he)
        cases hhost
        cases hout
        refine ⟨⟨?_,?_⟩, master,checkpoint,lane,registry,verifier,proof,verifierCheckpoint,
          authenticated,hm,hc,hl,hverify,hcheck,rfl⟩
        · simpa using hreg
        · intro i hi
          simp [hci] at hi
  | some index =>
    simp only [hci] at h
    try simp only [Aeneas.Std.lift, bind_ok] at h
    obtain ⟨verifierCheckpoint,hvc,h⟩ := bind_ok_inv _ _ _ h
    have hindex := successful_range_add_no_wrap accounts verifierCheckpoint index 1#usize hvc
    obtain ⟨⟨returned,host1⟩,hverify,h⟩ := bind_ok_inv _ _ _ h
    try dsimp only [Aeneas.Std.uncurry] at h
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok authenticated =>
      try dsimp only [Aeneas.Std.uncurry] at h
      try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
      obtain ⟨checked,hcheck,h⟩ := bind_ok_inv _ _ _ h
      cases checked with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok unit =>
        cases unit
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        pool_try
        pool_try
        have he := Result.ok_injective h
        have hhost := congrArg Prod.snd he
        have hout := core.result.Result.Ok.inj (congrArg Prod.fst he)
        cases hhost
        cases hout
        refine ⟨⟨?_,?_⟩, master,checkpoint,lane,registry,verifier,proof,verifierCheckpoint,
          authenticated,hm,hc,hl,hverify,hcheck,rfl⟩
        · simpa using hreg
        · intro i hi
          have he : index = i := by simpa only [hci, Option.some.injEq] using hi
          subst i
          simpa using hindex

#print axioms verify_terminal_calls
end AspisRefine.Pool
