import E2ETerminalAppendRun
import E2ELaneCodecBridge
import AspisPaymentResultAgreement
import AspisPoolTerminalAcceptance
import AspisCombinedHost30

set_option autoImplicit false
noncomputable section

namespace AspisE2E.ForwardAdapter

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisE2E.LaneCodec

/-- `invoke_pair_forest_terminal_with_runtime_v1` success exposes the returned bytes it decoded.
Generic in the runtime; mirrors `runtime_acceptance_call` and adds the decode of the return data. -/
theorem runtime_acceptance_decode {R : Type}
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
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        (alloc.vec.Vec.deref data) = .ok (.Ok authenticated.value) := by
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
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨i2, _, h⟩ := bind_ok_inv _ _ _ h
        ifer
        obtain ⟨r4, hr4, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r5, hr5, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf4, hcf4, h⟩ := bind_ok_inv _ _ _ h
        cases cf4 with
        | Break res =>
          obtain ⟨r6, hr6, h⟩ := bind_ok_inv _ _ _ h
          have hrr := congrArg Prod.fst (Result.ok_injective h)
          simp only [] at hrr
          cases res with
          | Ok x => cases x
          | Err e =>
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr6
            obtain ⟨v, _, hr6⟩ := bind_ok_inv _ _ _ hr6
            have := Result.ok_injective hr6
            subst this
            cases hrr
        | Continue val1 =>
          have hr4' := map_branch _ r4 _ r5 _ val1 hr5 hcf4 rfl
          obtain ⟨s2, _, h⟩ := bind_ok_inv _ _ _ h
          have hh := congrArg Prod.fst (Result.ok_injective h)
          have hh' := core.result.Result.Ok.inj hh
          subst hh'
          rw [hr4'] at hr4
          exact ⟨_, _, program, data, nextRuntime, hinvoke, hb, hr4⟩


/-- Terminal verifier acceptance with the decoded result.  Same premises and acceptance conclusion as
`AspisRefine.Pool.terminal_verifier_accepts`, plus: the Pool's authenticated result value is the decode
of the SAME returned vector that the accepted verifier invocation produced. -/
theorem terminal_verifier_accepts_decode
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts inputs layout slot host = .ok (.Ok verified,hostOut)) :
    ∃ (b : Array U8 388#usize) (selected : solana_pubkey.Pubkey)
      (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
      (infos : Slice solana_account_info.AccountInfo) (sent returned : alloc.vec.Vec U8),
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      sent.slice.val = b.val ∧
      VerifierAccepts {program_id := selected,accounts := metas,data := sent}
        infos (some (selected,returned)) ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        (alloc.vec.Vec.deref returned) = .ok (.Ok verified.authenticated.value) := by
  obtain ⟨hwrap,master,checkpoint,lane,registry,verifier,proof,verifierCheckpoint,
      authenticated,hm,hc,hl,hhost,hcheck,hauth⟩ :=
    verify_terminal_calls _ program accounts inputs layout slot host hostOut verified h
  unfold pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify at hhost
  obtain ⟨r,hdispatch,hpair⟩ := bind_ok_inv _ _ _ hhost
  have he := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at he
  rw [he] at hdispatch
  unfold pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 at hdispatch
  obtain ⟨r0,hplan,hdispatch⟩ := bind_ok_inv _ _ _ hdispatch
  cases r0 with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hdispatch
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hdispatch
    obtain ⟨⟨returned0,runtimeOut⟩,hruntime,hdispatch⟩ := bind_ok_inv _ _ _ hdispatch
    try dsimp only [Aeneas.Std.uncurry] at hdispatch
    have hret : returned0 = .Ok authenticated := Result.ok_injective hdispatch
    rw [hret] at hruntime
    obtain ⟨b,hencode,hcopy⟩ := plan_encodes_request program master checkpoint lane
      inputs.master.verifier_policy registry verifier proof verifierCheckpoint inputs.request slot plan hplan
    have hmodel := (payout_encode_source inputs.request b).mpr hencode
    have hbytes := congrArg Slice.val (byte_vector_copy _ _ hcopy)
    obtain ⟨metas,infos,prog,data,nextRuntime,hinvoke,hne,hdec⟩ := runtime_acceptance_decode _ plan proof master
      checkpoint lane registry verifier verifierCheckpoint _ runtimeOut authenticated hruntime
    have heq : prog = plan.selected_verifier := by
      by_contra hnot
      unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqContract
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        eqContract, hnot] at hne
    subst prog
    unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1 at hinvoke
    obtain ⟨rr,hrr,hpair2⟩ := bind_ok_inv _ _ _ hinvoke
    have hp := congrArg Prod.fst (Result.ok_injective hpair2)
    simp only at hp
    rw [hp] at hrr
    unfold AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData at boundary
    have hi : verifierInvocation VerifierAccepts response
        {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes} infos none =
        .ok (.Ok (some (plan.selected_verifier,data))) := by
      simpa only [boundary] using hrr
    have hacc := verifierInvocation_accepts VerifierAccepts response _ _ none _ hi
    rw [hauth]
    refine ⟨b, plan.selected_verifier, metas, infos, plan.request_bytes, data, hmodel, ?_, hacc, ?_⟩
    · simpa only [Array.to_slice, Slice.from_val] using hbytes
    · exact hdec


open AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Stage2 AspisRefine

/-- **Forward-run adapter.**  The forward-run hypotheses of `TerminalRootAppendSound` (`load_terminal_inputs_v1`
and `verifyTrace`) yield a Pool-to-verifier `RunContext19` for the same call, together with the verifier's
result bytes and the identification of the Pool's authenticated result with their decode.
Premises are those of `handler_context19`: the SDK return-data boundary row and the pubkey equality row. -/
theorem forward_run_context19 {R : Type}
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo) (idata : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (hload : pair_forest.load_terminal_inputs_v1 pool infos idata = .ok (.Ok inputs))
    (hver : verifyTrace pool infos inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)) :
    ∃ (c : EntryContext) (bytes : Array U8 792#usize),
      RunContext19 dc lc ⟨pool, infos, idata, slot, rent, (), ()⟩ c ∧
      AspisX1.r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot =
        .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        (Array.to_slice bytes) = .ok (.Ok verified.authenticated.value) := by
  cases host1
  have hsim0 := verifyTrace_simulation pool infos inputs layout slot () l1
  unfold Projects at hsim0
  rw [hver] at hsim0
  simp only [bind_ok] at hsim0
  have hsim := hsim0.symm
  obtain ⟨b, selected, metas, infos', sent, returned, hencode, hsent, hacc, hdec⟩ :=
    terminal_verifier_accepts_decode (ConcreteVerifierAccepts dc lc) response boundary eqContract
      pool infos inputs layout slot () () verified hsim
  obtain ⟨owned, current, bytes, resultData, hs, ho, hp, hentry, hr, hb⟩ := hacc
  have hr' := Option.some.inj hr
  have hret : returned = resultData := (Prod.mk.inj hr').2
  subst hret
  refine ⟨⟨selected, owned, sent.slice, current⟩, bytes,
    ⟨inputs, layout, verified, (), ⟨selected, metas, sent⟩, infos', some (selected, returned), owned, current,
      bytes, b, hload, hsim, hencode, hsent, ⟨owned, current, bytes, returned, hs, ho, hp, hentry, hr, hb⟩, hs, ho, rfl⟩,
    ho, ?_⟩
  have hsl : alloc.vec.Vec.deref returned = Array.to_slice bytes := by
    have hd : alloc.vec.Vec.deref returned = returned.slice := by
      apply Slice.ext
      simp only [alloc.vec.Vec.deref, Slice.from_val]
      rfl
    rw [hd]
    apply Slice.ext
    simpa [Array.to_slice] using hb
  rw [← hsl]
  exact hdec

end AspisE2E.ForwardAdapter
end
