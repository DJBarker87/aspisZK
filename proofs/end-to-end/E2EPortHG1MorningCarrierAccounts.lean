import E2EHarvestHostSlot
import E2EPortHG4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G1.CarrierAccounts

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined30.PortS
open AspisE2E.PortH AspisE2E.PortH.RuntimeNP AspisE2E.LeafTreeCore
open AspisRefine.State.MarkerFold33
open AspisE2E.LeafTreeCore (from_residual_not_ok)

private theorem index_member {α : Type} {s : Slice α} {i : Usize} {a : α}
    (read : Slice.index_usize s i = .ok a) : a ∈ s.val := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at read
  cases found : s.val[i.val]? with
  | none => rw [found] at read; cases congrArg Result.match read
  | some x =>
    rw [found] at read
    exact (Result.ok_injective read) ▸ List.mem_of_getElem? found

theorem verifier_log_accounts_from_arguments {V : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier inst)
      plan proof master checkpoint lane registry program checkpoints (v, initial) = .ok (.Ok answer, (after, out))) :
    ∃ ix cpiInfos returnedProgram returnedBytes,
      out = initial ++ [.invoke_for_return_data v after ix cpiInfos (.Ok (some (returnedProgram, returnedBytes)))] ∧
      ∀ account ∈ cpiInfos.val,
        account ∈ [proof, master, checkpoint, lane, program] ∨
          account ∈ registry.val ∨ account ∈ checkpoints.val := by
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
  obtain ⟨registryAccount, hRegistry, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨entryAccount, hEntry, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨verifierCheckpoint, hCheckpoint, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  simp only [metas.2, Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = proof := clone _ _ _ copiedRead
  subst copied
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = master := clone _ _ _ copiedRead
  subst copied
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = checkpoint := clone _ _ _ copiedRead
  subst copied
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = lane := clone _ _ _ copiedRead
  subst copied
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = registryAccount := clone _ _ _ copiedRead
  subst copied
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = entryAccount := clone _ _ _ copiedRead
  subst copied
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = verifierCheckpoint := clone _ _ _ copiedRead
  subst copied
  obtain ⟨⟨copied, _⟩, copiedRead, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have aligned : copied = program := clone _ _ _ copiedRead
  subst copied
  try simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨returned, nextRuntime⟩, hinvoke, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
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
      rcases value with ⟨retProg, retData⟩
      try dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨b, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [ite_true] at h
        pool_take
        simp at h
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨resLen, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        split at h
        · pool_take; simp at h
        · obtain ⟨decRes, hDec, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases decRes with
          | Err _ =>
            obtain ⟨r5, hr5, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            obtain ⟨cf4, hcf4, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hR5Err : ∃ e5, r5 = .Err e5 := by
              unfold core.result.Result.map_err at hr5
              obtain ⟨e5, _, hr5⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr5
              exact ⟨e5, (Result.ok_injective hr5).symm⟩
            obtain ⟨e5, rfl⟩ := hR5Err
            have hcf4Eq : cf4 = .Break (.Err e5) := Result.ok_injective hcf4.symm
            subst hcf4Eq
            obtain ⟨r6, hr6, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hOk : r6 = .Ok answer := (Prod.mk.inj (Result.ok_injective h)).1
            subst hOk
            exact False.elim (from_residual_not_ok _ _ _ hr6)
          | Ok valRes =>
            simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨s2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hPair := Result.ok_injective h
            have hAns : answer = { value := valRes, exact_bytes := s2 } :=
              (core.result.Result.Ok.inj (Prod.mk.inj hPair).1).symm
            have hEnd : nextRuntime = (after, out) := (Prod.mk.inj hPair).2
            rw [hEnd] at hinvoke
            dsimp only [loggedVerifier] at hinvoke
            obtain ⟨⟨ret, st⟩, hc, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hinvoke
            dsimp only [Aeneas.Std.uncurry] at he
            have he := Result.ok_injective he
            cases he
            refine ⟨_, _, retProg, retData, rfl, ?_⟩
            intro account member
            have registryMem : registryAccount ∈ registry.val := index_member hRegistry
            have entryMem : entryAccount ∈ registry.val := index_member hEntry
            have checkpointMem : verifierCheckpoint ∈ checkpoints.val := index_member hCheckpoint
            simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val,
              List.mem_cons, List.not_mem_nil, or_false] at member ⊢
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | exact Or.inr (Or.inl registryMem) |
              exact Or.inr (Or.inl entryMem) | exact Or.inr (Or.inr checkpointMem) | simp

private theorem range_members {α : Type} {s out : Slice α} {start stop : Usize}
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start, «end» := stop } = .ok out) : ∀ a ∈ out.val, a ∈ s.val := by
  simp only [core.slice.index.Slice.index] at read
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at read
  dsimp only at read
  split at read
  · have eq := Result.ok_injective read
    rw [← eq]
    intro a member
    exact List.mem_of_mem_drop (List.mem_of_mem_take (by
      simpa [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse] using member))
  · cases congrArg Result.match read

private theorem empty_prefix_members {α : Type} {s out : Slice α}
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s
      { «end» := 0#usize } = .ok out) : ∀ a ∈ out.val, a ∈ s.val := by
  simp only [core.slice.index.Slice.index] at read
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at read
  dsimp only at read
  split at read
  · have eq := Result.ok_injective read
    rw [← eq]
    simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
  · cases congrArg Result.match read

private theorem host_log_cpi_accounts {sp : TerminalSpec} {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {pool : solana_pubkey.Pubkey} {master checkpoint lane proof program : solana_account_info.AccountInfo}
    {registry checkpoints accounts : Slice solana_account_info.AccountInfo}
    {policy : aspis_statement.pool_v1.format.VerifierPolicyV1}
    {request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1}
    {slot : U64} {answer : pair_forest_dispatch.AuthenticatedPairForestResultV1}
    {hostOut : Unit} {before after : List (Entry R)}
    (host : hostVerifyS sp () pool master checkpoint lane policy registry program proof checkpoints request slot before =
      .ok ((.Ok answer, hostOut), after))
    (inputs : ∀ a, a ∈ [proof, master, checkpoint, lane, program] ∨ a ∈ registry.val ∨ a ∈ checkpoints.val →
      a ∈ accounts.val)
    {ix : solana_instruction.Instruction} {cpi : Slice solana_account_info.AccountInfo} {reply : ReturnData}
    (logged : after = before ++ [.verifier (.invoke_for_return_data () () ix cpi reply)]) :
    ∀ a ∈ cpi.val, a ∈ accounts.val := by
  obtain ⟨plan, _, stage⟩ := stage_of_dispatch (h := dispatch_of_host (h := host))
  unfold verifierStageS at stage
  obtain ⟨calls, invoked, log⟩ := collect_inv _ Entry.verifier before after (core.result.Result.Ok answer) () stage
  obtain ⟨otherIx, otherCpi, retProg, retData, emitted, carriers⟩ :=
    verifier_log_accounts_from_arguments metas clone sp.vr plan proof master checkpoint lane registry program
      checkpoints () () [] calls answer invoked
  have exactLog : after = before ++ [.verifier (.invoke_for_return_data () () otherIx otherCpi
      (.Ok (some (retProg, retData))))] := by
    simpa only [emitted, List.nil_append, List.map_cons, List.map_nil] using log
  have single := List.append_cancel_left (logged.symm.trans exactLog)
  have carrierEq : cpi = otherCpi := by injection single with eq; injection eq with eq; injection eq
  subst cpi
  exact fun a ha => inputs a (carriers a ha)

/-- The exact CPI slice in the successful terminal's verification log
is a projection of its entry accounts, under the adopted clone row. -/
theorem verify_log_cpi_accounts {sp : TerminalSpec} {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (hostOut : Unit) (pre post : List (Entry R))
    (run : verifyTraceS sp pool accounts inputs layout slot () pre = .ok ((.Ok verified, hostOut), post))
    (ix : solana_instruction.Instruction) (cpi : Slice solana_account_info.AccountInfo) (reply : ReturnData)
    (logged : post = pre ++ [.verifier (.invoke_for_return_data () () ix cpi reply)]) :
    ∀ a ∈ cpi.val, a ∈ accounts.val := by
  unfold verifyTraceS at run
  obtain ⟨master, readMaster, run⟩ := trace_lift_inv _ _ _ _ run
  obtain ⟨checkpoint, readCheckpoint, run⟩ := trace_lift_inv _ _ _ _ run
  obtain ⟨lane, readLane, run⟩ := trace_lift_inv _ _ _ _ run
  obtain ⟨_, _, run⟩ := trace_lift_inv _ _ _ _ run
  obtain ⟨registry, readRegistry, run⟩ := trace_lift_inv _ _ _ _ run
  obtain ⟨program, readProgram, run⟩ := trace_lift_inv _ _ _ _ run
  obtain ⟨proof, readProof, run⟩ := trace_lift_inv _ _ _ _ run
  have direct : ∀ a ∈ [proof, master, checkpoint, lane, program], a ∈ accounts.val := by
    intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact index_member readProof
    · exact index_member readMaster
    · exact index_member readCheckpoint
    · exact index_member readLane
    · exact index_member readProgram
  have registryEntries := range_members readRegistry
  cases hIdx : layout.verifier_checkpoint_index
  case' none =>
    rw [hIdx] at run
    dsimp only at run
    obtain ⟨checkpointSlice, readVerifierCheckpoint, run⟩ := trace_lift_inv _ _ _ _ run
    have checkpointEntries := empty_prefix_members readVerifierCheckpoint
  case' some idx =>
    rw [hIdx] at run
    dsimp only at run
    obtain ⟨_, _, run⟩ := trace_lift_inv _ _ _ _ run
    obtain ⟨checkpointSlice, readVerifierCheckpoint, run⟩ := trace_lift_inv _ _ _ _ run
    have checkpointEntries := range_members readVerifierCheckpoint
  all_goals
    obtain ⟨⟨answer, host⟩, hostLog, hostRun, run⟩ := trace_bind_inv _ _ _ _ run
    obtain ⟨branch, checked, run⟩ := trace_lift_inv _ _ _ _ run
    cases branch with
    | Break _ =>
      obtain ⟨bad, returned, run⟩ := trace_lift_inv _ _ _ _ run
      obtain ⟨result, _⟩ := trace_pure_ok_inv _ _ _ _ run
      have impossible : bad = .Ok verified := (Prod.mk.inj result).1
      exact False.elim (from_residual_not_ok _ _ _ (impossible ▸ returned))
    | Continue auth =>
      have success := try_branch_continue_inv answer auth checked
      subst answer
      obtain ⟨_, _, run⟩ := trace_lift_inv _ _ _ _ run
      obtain ⟨_, _, run⟩ := trace_lift_inv _ _ _ _ run
      obtain ⟨branch, _, run⟩ := trace_lift_inv _ _ _ _ run
      cases branch with
      | Break _ =>
        obtain ⟨bad, returned, run⟩ := trace_lift_inv _ _ _ _ run
        obtain ⟨result, _⟩ := trace_pure_ok_inv _ _ _ _ run
        have impossible : bad = .Ok verified := (Prod.mk.inj result).1
        exact False.elim (from_residual_not_ok _ _ _ (impossible ▸ returned))
      | Continue _ =>
        obtain ⟨_, _, run⟩ := trace_lift_inv _ _ _ _ run
        obtain ⟨branch, _, run⟩ := trace_lift_inv _ _ _ _ run
        cases branch with
        | Break _ =>
          obtain ⟨bad, returned, run⟩ := trace_lift_inv _ _ _ _ run
          obtain ⟨result, _⟩ := trace_pure_ok_inv _ _ _ _ run
          have impossible : bad = .Ok verified := (Prod.mk.inj result).1
          exact False.elim (from_residual_not_ok _ _ _ (impossible ▸ returned))
        | Continue _ =>
          obtain ⟨_, _, run⟩ := trace_lift_inv _ _ _ _ run
          obtain ⟨branch, _, run⟩ := trace_lift_inv _ _ _ _ run
          cases branch with
          | Break _ =>
            obtain ⟨bad, returned, run⟩ := trace_lift_inv _ _ _ _ run
            obtain ⟨result, _⟩ := trace_pure_ok_inv _ _ _ _ run
            have impossible : bad = .Ok verified := (Prod.mk.inj result).1
            exact False.elim (from_residual_not_ok _ _ _ (impossible ▸ returned))
          | Continue _ =>
            obtain ⟨_, endLog⟩ := trace_pure_ok_inv _ _ _ _ run
            apply host_log_cpi_accounts metas clone hostRun _ (endLog.trans logged)
            intro a h
            rcases h with h | h | h
            · exact direct a h
            · exact registryEntries a h
            · exact checkpointEntries a h

open AspisRefine.Payment AspisRefine.Pool.InvocationEnv7
open AspisE2E.OracleRow AspisE2E.PortH.G4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisR1 OraclePortStoredExperimentC4

/-- Entry-local compatibility suffices because every reached verifier
carrier comes from the exact accounts in the terminal root. -/
theorem rootCarrierFaithful_of_entry_compatibility
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellBytes2 : PoolCellBytes)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sig : List solana_pubkey.Pubkey) (before after : PhysicalAccountState) (success : Bool) (body : Execution21)
    (compat : ∀ a ∈ infos.val, cellBytes1 (dc a.data) = cellBytes2 a.data) :
    RootCarrierFaithful dc lc cellBytes1 cellBytes2 H env pool (.call ix infos sig before after success body) := by
  intro _ clock _ inputs layout _ _ _ _ _ l1 verified host l2 cpiIx cpi reply _ _ _ _ run logged
  intro i a _ read _
  exact compat a (verify_log_cpi_accounts metas clone pool infos inputs layout clock.slot verified
    host l1 l2 run cpiIx cpi reply logged a (index_member read))

/-- If both interpretations describe the same physical root-entry bytes,
the compatibility used by the source carrier theorem follows at each
entry account, including duplicate occurrences. -/
theorem entry_compatibility_of_entry_data (dc : DataCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellBytes2 : PoolCellBytes) (infos : Slice solana_account_info.AccountInfo) (root : Execution21)
    (poolData : AspisContracts.EntryData cellBytes2 infos root)
    (verifierData : AspisContracts.EntryData (cellBytes1 ∘ dc) infos root) :
    ∀ a ∈ infos.val, cellBytes1 (dc a.data) = cellBytes2 a.data := by
  intro a member
  obtain ⟨j, within, atJ⟩ := List.mem_iff_getElem.mp member
  let i : Usize := UScalar.ofNatCore j (by have := infos.property; scalar_tac)
  have read : Slice.index_usize infos i = .ok a := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, i, UScalar.ofNatCore_val_eq]
    rw [List.getElem?_eq_getElem within, atJ]
  exact (verifierData i a read).trans (poolData i a read).symm

#print axioms entry_compatibility_of_entry_data

#print axioms rootCarrierFaithful_of_entry_compatibility

#print axioms verify_log_cpi_accounts

#print axioms verifier_log_accounts_from_arguments
end AspisE2E.PortH.G1.CarrierAccounts
