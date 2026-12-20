import E2EPortHFinal

/-!
# E2EPortHAccept — the acceptance half of `hSubmitted`, derived from the restated `hProc`

TARGET: landing `1fe32599635` + asm-glue `18b083f6a59` + f16-hparam `fa0e6ea0913` + e2e-close
`373f4f1abf5`; QUICK prover translation, 32-bit wasm page; Pool translation `AspisX2`.
Branch `codex/f16-porth-20261210`.

e2e-close's identification premise `TerminalRootsSubmitted H pool mb ts runs` says that every committed
Pool terminal root of a master's sequence has a campaign submission whose context carries the root's
request AND IS ACCEPTED by the world-`H` verifier.  Here it is split.

* `RootCallCtx dc lc H env pool infos data c`: `c` is the context of the verifier CPI that the root's
  world-`H` run under the syscall environment `env` makes (read off the logged trace of the root's
  own forward run: `prepareTrace`, `verifyTraceS (oracleSpec dc lc H)`, the one logged verifier
  record, and the CPI snapshot).  Every value in it is determined by `(env, pool, infos, data)`.
* `TerminalCallsIdentified` (the identification only): every committed Pool terminal root of the
  sequence has an environment `env` under which its restated entrypoint premise holds (the M-F1-6
  premise kind of `hF16` at `H`) and the context of its verifier CPI at that `env` is a campaign
  submission.  No acceptance or request clause.
* `callCtx_accepted`: under the restated entrypoint premise, the CPI context exists, carries the
  request and is accepted at `H` (`RequestSubmittedAt`).  Proof: dispatch inversion, the run-32 to
  run-30 step, the stage decomposition and the logged verifier stage (`verifier_readonly_log_plan`:
  the CPI data is `plan.request_bytes`, which `plan_encodes_request` ties to the request encoder),
  then the oracle runtime's equation.
* `terminalRootsSubmitted_of_identified` and the headline `e2e_funds_theorem_native_porth_ident`.

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.Accept

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment AspisRefine.Pool
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.PortH
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. The logged verifier stage carries the planned request bytes -/

/-- `verifier_readonly_log` (AspisMarkerCpiFold33) with the CPI instruction's program and data named:
the Pool's CPI is `{program_id := plan.selected_verifier, data := plan.request_bytes, ..}`. -/
theorem verifier_readonly_log_plan {V : Type} (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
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
      out = initial ++ [.invoke_for_return_data v after ix infos (.Ok (some (returnedProgram,returnedBytes)))] ∧
      (∀ key, ¬ instructionWritable ix key) ∧
      ix.program_id = plan.selected_verifier ∧ ix.data = plan.request_bytes := by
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
  simp only [metas.2,Aeneas.Std.lift,bind_ok] at h
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  try simp only [Aeneas.Std.lift,bind_ok] at h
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
        refine ⟨_,_,program,data,hc,rfl,?_,rfl,rfl⟩
        intro key
        simp [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make]

theorem verifierStage_planS {sp : TerminalSpec} {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v v' : Unit)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : verifierStageS sp plan proof master checkpoint lane registry program checkpoints v initial =
      .ok ((.Ok answer,v'),out)) :
    ∃ ix infos rp rb, sp.vr.invoke_for_return_data_v1 () ix infos = .ok (.Ok (some (rp, rb)), ()) ∧
      out = initial ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (rp, rb))))] ∧
      ix.data = plan.request_bytes := by
  unfold verifierStageS at h
  obtain ⟨calls,hc,hl⟩ := collect_inv _ Entry.verifier initial out (core.result.Result.Ok answer) v' h
  obtain ⟨ix,infos,p,d,hi,ho,_,_,hdata⟩ := verifier_readonly_log_plan metas _ plan proof master checkpoint lane
    registry program checkpoints v v' [] calls answer hc
  cases v; cases v'
  refine ⟨ix,infos,p,d,hi,?_,hdata⟩
  simpa only [ho,List.nil_append,List.map_cons,List.map_nil] using hl

theorem dispatchTrace_planS {sp : TerminalSpec} {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : dispatchTraceS sp pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot initial = .ok (.Ok answer, out)) :
    ∃ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (rp : solana_pubkey.Pubkey) (rb : alloc.vec.Vec U8) (b : Array U8 388#usize),
      sp.vr.invoke_for_return_data_v1 () ix infos = .ok (.Ok (some (rp, rb)), ()) ∧
      out = initial ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (rp, rb))))] ∧
      aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request =
        .ok (.Ok b) ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice b) = .ok ix.data := by
  unfold dispatchTraceS at h
  obtain ⟨r, hr, h⟩ := trace_lift_inv _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := trace_lift_inv _ _ _ _ h
  cases cf with
  | Break res =>
    dsimp only at h
    obtain ⟨a, ha, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hae : a = .Ok answer := (Prod.mk.inj (Result.ok_injective he)).1
    subst hae
    exact False.elim (from_residual_not_ok _ _ _ ha)
  | Continue val =>
    have hplan := try_branch_continue_inv r val hcf
    rw [hplan] at hr
    dsimp only at h
    obtain ⟨⟨r1, u⟩, l', hst, h2⟩ := trace_bind_inv _ _ _ _ h
    dsimp only at h2
    obtain ⟨hr1, hlog⟩ := trace_pure_ok_inv _ _ _ _ h2
    subst hr1; subst hlog
    obtain ⟨ix, infos, p, d, hi, ho, hdata⟩ :=
      verifierStage_planS metas val proof master checkpoint lane registry_accounts verifier_program
        verifier_checkpoint () u answer initial l' hst
    obtain ⟨b, hb, hvec⟩ := AspisRefine.Pool.plan_encodes_request (plan := val) (h := hr)
    exact ⟨ix, infos, p, d, b, hi, ho, hb, hdata ▸ hvec⟩

theorem hostVerify_planS {sp : TerminalSpec} {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (self : pair_forest.SolanaPairForestTerminalHostV1)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : hostVerifyS sp self pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot initial = .ok ((.Ok answer, hostOut), out)) :
    ∃ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (rp : solana_pubkey.Pubkey) (rb : alloc.vec.Vec U8) (b : Array U8 388#usize),
      sp.vr.invoke_for_return_data_v1 () ix infos = .ok (.Ok (some (rp, rb)), ()) ∧
      out = initial ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (rp, rb))))] ∧
      aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request =
        .ok (.Ok b) ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice b) = .ok ix.data := by
  unfold hostVerifyS at h
  obtain ⟨r, l', hd, h⟩ := trace_bind_inv _ _ _ _ h
  obtain ⟨hr, hlog⟩ := trace_pure_ok_inv _ _ _ _ h
  have hra : r = .Ok answer := (Prod.mk.inj hr).1
  subst hra; subst hlog
  exact dispatchTrace_planS metas pool_program master checkpoint lane policy registry_accounts verifier_program
    proof verifier_checkpoint request current_slot answer initial l' hd

/-- The host call inside a successful `verifyTraceS` (the stage before the Pool-side result checks), with
the same output log (the later steps only read). -/
theorem verifyTrace_hostS {sp : TerminalSpec} {R : Type}
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (hVer : verifyTraceS (sp := sp) pool accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)) :
    ∃ (ai ai1 ai2 : solana_account_info.AccountInfo) (s : Slice solana_account_info.AccountInfo)
      (ai3 ai4 : solana_account_info.AccountInfo) (s1 : Slice solana_account_info.AccountInfo)
      (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1) (h1 : Unit),
      hostVerifyS sp () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot l1 =
        .ok ((.Ok auth, h1), l2) := by
  unfold verifyTraceS at hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  cases hIdx : layout.verifier_checkpoint_index with
  | none =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', hHost, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, hcf0, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break res =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      have hrAuth := try_branch_continue_inv r auth hcf0
      subst hrAuth
      obtain ⟨res, hRes, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break e =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨r2, hr2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, hcf2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break e =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue img =>
          have hImgBox : pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) := by
            rw [← try_branch_continue_inv r2 img hcf2]; exact hr2
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break e =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue rBytes =>
            obtain ⟨_, hLog⟩ := trace_pure_ok_inv _ _ _ _ hVer
            subst hLog
            exact ⟨_, _, _, _, _, _, _, _, _, hHost⟩
  | some idx =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', hHost, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, hcf0, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break res =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      have hrAuth := try_branch_continue_inv r auth hcf0
      subst hrAuth
      obtain ⟨res, hRes, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break e =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨r2, hr2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, hcf2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break e =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue img =>
          have hImgBox : pair_forest.next_lane_image_box_v1 inputs.lane res = .ok (.Ok img) := by
            rw [← try_branch_continue_inv r2 img hcf2]; exact hr2
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break e =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue rBytes =>
            obtain ⟨_, hLog⟩ := trace_pure_ok_inv _ _ _ _ hVer
            subst hLog
            exact ⟨_, _, _, _, _, _, _, _, _, hHost⟩

/-! ## 2. The verifier-call context of a root's world-`H` run, and its acceptance -/

/-- `c` is the context of the verifier CPI made by the world-`H` forward run of the Pool terminal call
`(pool, infos, data)` under the syscall environment `env`: the run's prepare stage, its verify stage over
the oracle spec, the one logged verifier record `(ix, cpiInfos)`, and the CPI snapshot.  Every value is
fixed by `(env, pool, infos, data)`. -/
def RootCallCtx (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (infos : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (c : AspisRefine.Stage2.EntryContext) : Prop :=
  ∃ (clock : solana_clock.Clock) (rent : solana_rent.Rent) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize) (rt1 : Unit)
    (l1 : List (Entry Unit)) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit)
    (l2 : List (Entry Unit)) (ix : solana_instruction.Instruction)
    (cpiInfos : Slice solana_account_info.AccountInfo) (answer : ReturnData),
    env.clock = .ok (.Ok clock) ∧ env.rent = .ok (.Ok rent) ∧
    pair_forest.load_terminal_inputs_v1 pool infos data = .ok (.Ok inputs) ∧
    prepareTrace solana pool infos inputs rent () [] =
      .ok ((.Ok (layout, marker, plan, feePlan, created), rt1), l1) ∧
    verifyTraceS (oracleSpec dc lc H) pool infos inputs layout clock.slot () l1 =
      .ok ((.Ok verified, host1), l2) ∧
    l2 = l1 ++ [.verifier (.invoke_for_return_data () () ix cpiInfos answer)] ∧
    AspisRefine.Payment.paymentOwnedEntry (AspisRefine.Payment.paymentCpiEntry dc lc cpiInfos) =
      .ok (c.accounts, c.current_slot) ∧
    c.program_id = ix.program_id ∧ c.data = ix.data.slice

/-- The verifier-call context of a root's run under `env` is unique: `RootCallCtx` names one context, so
the identification premise below quantifies over exactly the context of the root's own call. -/
theorem rootCallCtx_unique {dc : DataCells} {lc : LamportCells}
    {H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State}
    {env : InvocationSyscalls7} {pool : solana_pubkey.Pubkey}
    {infos : Slice solana_account_info.AccountInfo} {data : Slice U8}
    {c c' : AspisRefine.Stage2.EntryContext}
    (h : RootCallCtx dc lc H env pool infos data c) (h' : RootCallCtx dc lc H env pool infos data c') :
    c = c' := by
  obtain ⟨clock, rent, inputs, layout, marker, plan, feePlan, created, rt1, l1, verified, host1, l2, ix,
    cpiInfos, answer, hC, hR, hL, hP, hV, hL2, hO, hPid, hD⟩ := h
  obtain ⟨clock', rent', inputs', layout', marker', plan', feePlan', created', rt1', l1', verified', host1',
    l2', ix', cpiInfos', answer', hC', hR', hL', hP', hV', hL2', hO', hPid', hD'⟩ := h'
  have e1 : clock = clock' := core.result.Result.Ok.inj (Result.ok_injective (hC.symm.trans hC'))
  have e2 : rent = rent' := core.result.Result.Ok.inj (Result.ok_injective (hR.symm.trans hR'))
  have e3 : inputs = inputs' := core.result.Result.Ok.inj (Result.ok_injective (hL.symm.trans hL'))
  subst e1; subst e2; subst e3
  have e4 := Result.ok_injective (hP.symm.trans hP')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e4
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, _⟩, rfl⟩ := e4
  have e5 := Result.ok_injective (hV.symm.trans hV')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e5
  obtain ⟨⟨rfl, _⟩, rfl⟩ := e5
  rw [hL2] at hL2'
  have e6 := List.append_cancel_left hL2'
  simp only [List.cons.injEq, Entry.verifier.injEq, VerifierRecord.invoke_for_return_data.injEq,
    and_true, true_and] at e6
  obtain ⟨rfl, rfl, rfl⟩ := e6
  have e7 := Result.ok_injective (hO.symm.trans hO')
  cases c; cases c'
  simp only [Prod.mk.injEq] at e7
  simp only at hPid hD hPid' hD' e7
  obtain ⟨rfl, rfl⟩ := e7
  subst hPid; subst hD; subst hPid'; subst hD'
  rfl

/-- **Acceptance from the restated entrypoint premise.**  A Pool terminal root whose restated entrypoint
premise holds at world `H` under `env` has a verifier-call context (`RootCallCtx`), and that context
carries the root's request and is accepted by the world-`H` verifier (`RequestSubmittedAt`).  The rows
used are fields of the same master's world-`H` bundle `h`. -/
theorem callCtx_accepted (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsH dc lc H pool token system master masterBytes cellBytes cellLamports
      initTx rest before after)
    {env : InvocationSyscalls7} {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {sg : List solana_pubkey.Pubkey}
    {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hEp : PoolRootEntrypointF16S (oracleSpec dc lc H) env pool cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost (.call ix infos sg b a ok body))
    {inputs : pair_forest.TerminalInputsV1}
    (hL : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) :
    ∃ c, RootCallCtx dc lc H env pool infos ix.data.slice c ∧
      AspisE2E.Close.RequestSubmittedAt H inputs.request c := by
  cases hEp with
  | mk ix' infos' sg' b' a' ok' body' hEq hProg hProc hFaith hBounds32 hEO hED hEL =>
  cases hEq
  rcases processAt7_dispatch_faithful_f16S env pool infos ix.data.slice h.u h.s h.v h.w h.lamportPost _
      hProc hFaith with
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨rent, log30, hRent, _, _, hPl, _, _⟩ |
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨clock, rent, log32, hClock, hRent, hRun32, hTr32, _, hF32, _⟩
  · exact absurd hL (AspisE2E.PoolDispatch32.initialize_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.checkpoint_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.deposit_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · obtain ⟨log30, hRun30, _, _⟩ :=
      run32_to_run30_data_ownerS pool h.eqRow h.clone h.metas h.createExecute h.createBoundary
        h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
        h.u h.s h.v h.w h.lamportPost h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame
        h.writeData h.lamportBoundary cellLamports h.lamportsCarried
        infos ix.data.slice clock.slot rent log32 _ hEL hRun32 hF32 (hBounds32 _ hTr32)
    unfold runS at hRun30
    obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hRest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun30
    have hP := Prod.mk.inj (Result.ok_injective hRest)
    have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
    subst hAnsOk
    obtain ⟨inputs', layout, marker, plan, feePlan, created, rt1, rt2, verified, host1, master', image,
      l1, l2, l3, l4, hload, hp, hv, _, _, _⟩ :=
      terminal_source_stagesS solana pool infos ix.data.slice clock.slot rent () sOut hostOut lOut hTerm
    have hi : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hload.symm.trans hL))
    subst hi
    obtain ⟨_, _, _, _, _, _, _, auth, h1', hHost⟩ :=
      verifyTrace_hostS pool infos inputs' layout clock.slot verified host1 l1 l2 hv
    obtain ⟨cix, cpiInfos, p, d, bReq, hinv, hl2, hb, hvec⟩ :=
      hostVerify_planS h.metas _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHost
    have hinv' : (AspisE2E.NativeJoin.oracleVerifierRuntime dc lc H).invoke_for_return_data_v1 () cix cpiInfos =
        .ok (.Ok (some (p, d)), ()) := hinv
    dsimp only [AspisE2E.NativeJoin.oracleVerifierRuntime] at hinv'
    obtain ⟨pp, hpp, hinv'⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hinv'
    obtain ⟨rStage, hStage, hinv'⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hinv'
    cases rStage with
    | Err _ =>
      simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hinv'
    | Ok bytes =>
      refine ⟨⟨cix.program_id, pp.1, cix.data.slice, pp.2⟩,
        ⟨clock, rent, inputs', layout, marker, plan, feePlan, created, rt1, l1, verified, host1, l2, cix,
          cpiInfos, _, hClock, hRent, hload, hp, hv, hl2, hpp, rfl, rfl⟩,
        ⟨bReq, bytes, hb, ?_, hStage⟩⟩
      have hc := congrArg Slice.val (AspisRefine.Pool.byte_vector_copy _ _ hvec)
      simpa only [Array.to_slice, Slice.from_val] using hc

/-! ## 3. The identification premise (no acceptance clause) and the derived `TerminalRootsSubmitted` -/

/-- **Experiment identification at world `H`** (model premise C6, of the kind of M-F1-3's
`NativeCampaignAligned`): every committed Pool terminal root of the sequence `ts` that targets `mb` has a
syscall environment under which its restated entrypoint premise holds (the M-F1-6 premise kind that
`hF16` states at `H`) and the context of its verifier CPI at that environment is one of the campaign's
submissions.  It has no acceptance or request clause: those are derived (`callCtx_accepted`).  It is
quantified over committed roots of the given sequence only, and the context is fixed by the root's
own run (`RootCallCtx`). -/
def TerminalCallsIdentified (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (runs : List (AspisBlitzRustCampW2.Submission AspisV8R19.DuplexFrames.Bytes
      AspisV8R19.SourceDuplexStep.State AspisRefine.Stage2.EntryContext Bool))
    (pool : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (lp : AspisRefine.NativeSol.TransferLamportsPostState)
    (ts : List ObservedTransaction13) : Prop :=
  ∀ t ∈ ts, t.1.committed = true →
    ∀ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions →
      ix.program_id = pool →
      ∀ tInputs : pair_forest.TerminalInputsV1,
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs) →
        terminalPoolBytes tInputs.request = mb →
        ∃ env, PoolRootEntrypointF16S (oracleSpec dc lc H) env pool cellBytes cellLamports u s v w lp
            (.call ix infos sg b a ok body) ∧
          ∀ c, RootCallCtx dc lc H env pool infos ix.data.slice c → ∃ r ∈ runs, r.context = c

/-- The identification premise and the master's world-`H` bundle give e2e-close's
`TerminalRootsSubmitted` (acceptance derived by `callCtx_accepted`). -/
theorem terminalRootsSubmitted_of_identified (dc : DataCells) (lc : LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsH dc lc H pool token system master masterBytes cellBytes cellLamports
      initTx rest before after)
    (runs : List (AspisBlitzRustCampW2.Submission AspisV8R19.DuplexFrames.Bytes
      AspisV8R19.SourceDuplexStep.State AspisRefine.Stage2.EntryContext Bool))
    (ts : List ObservedTransaction13)
    (hI : TerminalCallsIdentified dc lc H runs pool masterBytes cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost ts) :
    AspisE2E.Close.TerminalRootsSubmitted H pool masterBytes ts runs := by
  intro t ht hc ix infos sg b a ok body hmem hP tInputs hL hM
  obtain ⟨env, hEp, hId⟩ := hI t ht hc ix infos sg b a ok body hmem hP tInputs hL hM
  obtain ⟨c, hCtx, hAcc⟩ := callCtx_accepted dc lc H h hEp hL
  obtain ⟨r, hr, hrc⟩ := hId c hCtx
  exact ⟨r, hr, by rw [hrc]; exact hAcc⟩

#print axioms verifier_readonly_log_plan
#print axioms verifyTrace_hostS
#print axioms hostVerify_planS
#print axioms rootCallCtx_unique
#print axioms callCtx_accepted
#print axioms terminalRootsSubmitted_of_identified

end AspisE2E.PortH.Accept

/-! ## 4. The native headline with M-F1-6 at every world `H` and the identification-only premise -/

namespace AspisE2E.Close.Headline.PortS
set_option autoImplicit false
open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.NativeSol
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.F16BoundCorollary AspisE2E.PoolLedgerRefinement
open AspisE2E.NativeJoin AspisE2E.SplJoin
open AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody AspisE2E.Assembly.DS
open AspisE2E.Assembly
open AspisE2E.Close (TerminalRootsSubmitted extWOf masterLedger_spendCovers)
open AspisE2E.PortH AspisE2E.OracleRow
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS AspisE2E.AsmGlue.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS AspisE2E.Close.Headline.PortS
open AspisE2E.PortH.Accept

/-- **Native headline, f16-porth form.**  `e2e_funds_theorem_native_porth` with `hSubmitted` replaced by the
identification premise `hIdent` (no acceptance or request clause): acceptance of each committed terminal
root's world-`H` verifier call is derived from the restated entrypoint premise
(`terminalRootsSubmitted_of_identified`, `callCtx_accepted`). -/
theorem e2e_funds_theorem_native_porth_ident
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2E H pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost natives
      (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerS (oracleSpec dc lc) pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    -- replaces `hSpendCovers`:
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV L.events)
    -- replaces `hSubmitted` (identification only; acceptance derived from the restated hProc):
    (hIdent : ∀ L ∈ masters, ∀ H, AspisE2E.PortH.Accept.TerminalCallsIdentified dc lc H
      (campaignRunsV D d adv kV H) pool L.masterBytes cellBytes cellLamports
      (L.hF16 H).u (L.hF16 H).s (L.hF16 H).v (L.hF16 H).w (L.hF16 H).lamportPost
      (L.initTx H :: L.rest H))
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNativeS (oracleSpec dc lc) D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      e2eBoundSlack Q Q_P K :=
  e2e_funds_theorem_native_porth dc lc D d ContractAny ContractReserve adv kV Q budget g pool token system cellBytes cellLamports hChunks rows ts before after hSeq natives hClass hNatRent hNatInit masters hSuffix hExtW (fun L hL H => AspisE2E.PortH.Accept.terminalRootsSubmitted_of_identified dc lc H (L.hF16 H) _ _ (hIdent L hL H)) Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK

#print axioms e2e_funds_theorem_native_porth_ident

end AspisE2E.Close.Headline.PortS
