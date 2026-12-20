import E2EPortHM2Prefix

/-!
# E2EPortHM2CkptC: terminal handler of the checkpoint history, with the row

Task M2 of `docs/end-to-end/F16-PORTH-RESULT.md` section 13.3, first two of the ~35 declarations.  Row versions of
`foreign_pool_calls_preserve_checkpoint_history` and `fold_preserves_checkpoint_history_no_192_write` of
`E2ECheckpointRootInvariant`: the premise `zeroAssign : ForeignZeroAssignCpi pool u s v` is replaced by
`hZ : ZeroAssignCpiLog pool u s v w before log` and the M1-shaped fact `hOk` (every logged CPI answered `Ok`); the
statements and the proofs are those of the originals, with `fold_preserves_unwritten_pool_key_ofRow` at the one
call site.  The second lemma is an induction on the log, so the row splits with its own recursive structure (no
append lemma needed).  The originals are not modified.  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisRefine.PoolHash4 AspisRefine.PoolHash27 AspisRefine.PoolHash30
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32

open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter AspisRefine.Pool.VaultConfig
open AspisE2E.CheckpointRoots AspisE2E.PortH.G3 AspisE2E.PortH.M1
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem zeroAssignCpiLog_ofPrefix {R : Type} {pool : solana_pubkey.Pubkey} {u : InvocationPostState}
    {s : SignedInvocationPostState} {v : InvocationPostState} {w : WriteDataPostState}
    {st : PhysicalAccountState} {L log : List (Entry R)} (hp : L <+: log)
    (h : ZeroAssignCpiLog pool u s v w st log) : ZeroAssignCpiLog pool u s v w st L := by
  obtain ⟨t, rfl⟩ := hp
  exact zeroAssignCpiLog_prefix h

private theorem map_err_ok_inv {T E1 E2 F : Type} (inst : core.ops.function.FnOnce F E1 E2)
    (r : core.result.Result T E1) (f : F) (v : T)
    (h : core.result.Result.map_err inst r f = .ok (.Ok v)) :
    r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; rfl
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h

private theorem try_branch_continue_inv {T E : Type} (r : core.result.Result T E)
    (v : T) (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    r = .Ok v := by
  cases r with
  | Ok x => simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
      core.ops.control_flow.ControlFlow.Continue.injEq] at h; subst h; rfl
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at h

private theorem from_residual_not_ok {T E1 E2 : Type}
    (inst : core.convert.From E2 E1) (res : core.result.Result Never E1) (v : T)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst res = .ok (.Ok v)) :
    False := by
  cases res with
  | Ok x => cases x
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h

private theorem trace_lift_inv {R A B : Type} (m : Result A) (f : A → Trace R B)
    (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← liftM m; f a) l = .ok res) :
    ∃ a, m = .ok a ∧ f a l = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ hm
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨a0, ha0, hf⟩

private theorem trace_bind_inv {R A B : Type} (m : Trace R A) (f : A → Trace R B)
    (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← m; f a) l = .ok res) :
    ∃ a l', m l = .ok (a, l') ∧ f a l' = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, l', hm, hf⟩

private theorem trace_emit_inv {R A B : Type} (x : Result A) (record : A → Entry R)
    (f : A → Trace R B) (l : List (Entry R)) (res : B × List (Entry R))
    (h : (do let a ← emit x record; f a) l = .ok res) :
    ∃ a, x = .ok a ∧ f a (l ++ [record a]) = .ok res := by
  obtain ⟨⟨a, l'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  unfold emit at hm
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ hm
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨a0, ha0, hf⟩

private theorem trace_emit_end {R A : Type} (x : Result A) (record : A → Entry R)
    (l l' : List (Entry R)) (y : A)
    (h : emit x record l = .ok (y, l')) :
    x = .ok y ∧ l' = l ++ [record y] := by
  unfold emit at h
  obtain ⟨a0, ha0, heq⟩ := bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨ha0, rfl⟩

private theorem trace_pure_ok_inv {R A : Type} (x : A) (l l' : List (Entry R)) (y : A)
    (h : (liftM (Result.ok x) : Trace R A) l = .ok (y, l')) :
    x = y ∧ l = l' := by
  obtain ⟨a, ha, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective ha
  exact Prod.mk.inj (Result.ok_injective heq)
private theorem foreign_settle_spl {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maSettle : solana_account_info.AccountInfo)
    (start : Usize) (sp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokEq : sp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start (some (.Spl sp)) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  obtain ⟨⟨r0, _⟩, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective hSettle)).1
  | Ok infos =>
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    obtain ⟨⟨r1, ⟨s1, l1⟩⟩, hInv, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    simp only [logged] at hInv
    obtain ⟨⟨r1', s1'⟩, _, hInvEq⟩ := bind_ok_inv _ _ _ hInv
    have hInvP := Prod.mk.inj (Result.ok_injective hInvEq)
    have hL1Eq : l1 = [CallRecord.invoke_signed_copy_two_v1 r s1' sp.instruction _ _ 0#usize 2#usize r1'] :=
      (Prod.mk.inj hInvP.2).2.symm
    obtain ⟨cf1, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
    cases cf1 with
    | Break _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm
    | Continue _ =>
      dsimp only at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hPostEq : post = l1 := (Prod.mk.inj hP.2).2.symm
      rw [hPostEq, hL1Eq]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      simp only [instruction]; rw [hTokEq]; exact hPoolNeTok.symm

private theorem foreign_settle_withdrawal {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (maPlan maSettle : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (isNative : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (hPlan : pair_forest.plan_terminal_withdrawal_v1 pool accounts maPlan master req start hints isNative rent = .ok (.Ok plan))
    (r s : R) (post : List (CallRecord R))
    (hSettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r, []) accounts maSettle start plan =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  cases plan with
  | none =>
    unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
    have hP := Prod.mk.inj (Result.ok_injective hSettle)
    have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
    subst hEmpty; intro _ h; cases h
  | some tw =>
    cases tw with
    | Native np =>
      unfold pair_forest.settle_terminal_withdrawal_v1 at hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      obtain ⟨_, _, hSettle⟩ := bind_ok_inv _ _ _ hSettle
      have hP := Prod.mk.inj (Result.ok_injective hSettle)
      have hEmpty : post = [] := (Prod.mk.inj hP.2).2.symm
      subst hEmpty; intro _ h; cases h
    | Spl sp =>
      have hNotNative : isNative = false := by
        cases isNative with
        | false => rfl
        | true =>
          unfold pair_forest.plan_terminal_withdrawal_v1 at hPlan
          cases hp : req.public with
          | PrivateTransfer _ => rw [hp] at hPlan; simp at hPlan
          | Withdrawal _ =>
            rw [hp] at hPlan; simp only [↓reduceIte] at hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨rN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            obtain ⟨cfN, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            cases cfN with
            | Break res => exact False.elim (from_residual_not_ok _ res _ hPlan)
            | Continue _ => dsimp only at hPlan; cases Result.ok_injective hPlan
      subst hNotNative
      obtain ⟨_, _, _, _, _, hTC, _⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.terminal_domain8 eqRow metas pool accounts maPlan master req start hints rent sp hPlan
      have hTokEq : sp.instruction.program_id = token := Result.ok_injective (hTC.1.symm.trans tokenId)
      exact foreign_settle_spl pool token hPoolNeTok inst accounts maSettle start sp hTokEq r s post hSettle

private theorem plan_terminal_fee_spl_program_id
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (ma : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (raw : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 pool accounts ma master req start hints withdrawal false rent =
      .ok (.Ok (.Spl raw))) :
    raw.instruction.program_id = token := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  obtain ⟨⟨feeAmt, payout⟩, _, h⟩ := bind_ok_inv _ _ _ h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf0, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf0 with
  | Break res => exact False.elim (from_residual_not_ok _ res _ h)
  | Continue _ =>
    dsimp only at h
    obtain ⟨s5, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨vbhv, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv _ _ _ h
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ res _ h)
    | Continue val =>
      dsimp only at h
      have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
      cases hOk
      have hPlan : vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool ma.key master.identity s5 p feeAmt (some vbhv) =
          .ok (.Ok raw) := by
        rw [← try_branch_continue_inv r1 raw hcf1]; exact hr1
      obtain ⟨_, _, _, _, _, _, _, hTC⟩ :=
        AspisRefine.Pool.VaultConfig.Prefix8.identity_domain8 eqRow metas pool ma.key p master.identity s5 feeAmt (some vbhv) raw hPlan
      exact Result.ok_injective (hTC.1.symm.trans tokenId)

private theorem foreign_settle_fee {R : Type}
    (pool token : solana_pubkey.Pubkey)
    (hPoolNeTok : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (ma : solana_account_info.AccountInfo)
    (start : Usize) (withdrawal : Bool)
    (fp : vault.LegacyWithdrawalTransferPlanV1)
    (hTokProg : fp.instruction.program_id = token)
    (r s : R) (post : List (CallRecord R))
    (hFee : pair_forest.settle_terminal_fee_v1 (logged inst) (r, []) accounts ma start withdrawal (.Spl fp) =
      .ok (.Ok (), (s, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ pool := by
  unfold pair_forest.settle_terminal_fee_v1 at hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨_, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨⟨_, _⟩, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  obtain ⟨s5, _, hFee⟩ := bind_ok_inv _ _ _ hFee
  exact foreign_settle_spl pool token hPoolNeTok inst s5 ma 0#usize fp hTokProg r s post hFee

private theorem logged_seed_calls_foreign {R : Type} (builders : SystemBuilders12)
    (pool : solana_pubkey.Pubkey)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (r s : R) (copy : account_write.AccountCopyV1)
    (calls : List (CallRecord R))
    (h : LoggedSeedCalls inst payer account base system seed size owner seeds r copy s calls) :
    ∀ c ∈ calls, (instruction c).program_id ≠ pool := by
  cases h with
  | create _ _ _ ix hB _ =>
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    exact system_built_ne_pool builders pool hPoolNeSys ix (SystemBuilt.createSeed _ _ _ _ _ _ _ hB)
  | allocate _ _ _ ixAl ixAs hAl hAs _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)
  | fundAllocate _ _ _ _ _ ixTr ixAl ixAs hTr hAl hAs _ _ _ =>
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact system_built_ne_pool builders pool hPoolNeSys ixTr (SystemBuilt.transfer _ _ _ hTr)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAl (SystemBuilt.allocateSeed _ _ _ _ _ hAl)
    · exact system_built_ne_pool builders pool hPoolNeSys ixAs (SystemBuilt.assignSeed _ _ _ _ hAs)

private theorem spend_layout_same_page_validates
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee isNative : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (hdr : AspisX2.history.RootPageHeaderV1)
    (hEntryOwner : EntryOwner8 accounts before)
    (hEntryData : ∀ i a, Slice.index_usize accounts i = .ok a → cellBytes a.data = (before a.key).copied_data.deref)
    (hLayout : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts lane withdrawal hasFee isNative hints = .ok (.Ok layout))
    (hSame : layout.page = .SamePage hdr) :
    ∃ page, Slice.index_usize accounts 3#usize = .ok page ∧
      (before page.key).copied_owner = pool ∧ (before page.key).copied_data.deref.val.length = 8256 := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at hLayout
  simp only [lift, bind_ok] at hLayout
  layout_steps hLayout
  all_goals
    repeat' restore_continue6
    have he := core.result.Result.Ok.inj (Result.ok_injective hLayout)
    cases he
    first
    | (simp at hSame; done)
    | (obtain ⟨pg, la, bh, hdr', hCurIdx, hValP⟩ : ∃ pg la bh hdr',
           Slice.index_usize accounts 3#usize = .ok pg ∧
           pair_forest.validate_lane_current_page pool la pg lane true bh = .ok (.Ok hdr') :=
         ⟨_, _, _, _, by assumption, by assumption⟩
       exact ⟨pg, hCurIdx, validate_lane_current_page_owner_and_len eqRow cellBytes carried before pool la pg
         lane true bh (hEntryOwner 3#usize pg hCurIdx) (hEntryData 3#usize pg hCurIdx) hdr' hValP⟩)

/-- **Handler 4 (`ASQ8` `terminal`, PrivateTransfer & Withdrawal, SPL & native)**:
1. **Anchor-root extraction**: if the terminal request targets `masterBytes`, then its accepted
   `(anchor_root, anchor_sequence)` equals `(rec.globalRoot, rec.checkpointSeq)` for some
   `rec ∈ history`!
2. **History preservation**: preserves `CheckpointHistoryInv pool master masterBytes history` from
   `root.pre` to `root.post` (all CPIs in `prepare`/`settle`/`fee` are System/Token foreign CPIs,
   `verify` is read-only via adopted `verifierFrame`, lane write has `stop = 768 > 192`, page write
   is `OneRootPrefix`/`TwoRootPrefix` byte 2 = `80` or `AppendOne` on an existing 8256 B page, and
   marker write has `stop = 208 > 192`). -/
theorem terminal_step_checkpoint_history_row
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulTerminal solana pool accounts data slot rent r0 u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    (∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ rec ∈ history,
        rec.globalRoot = terminalAnchorRoot inputs.request ∧
        rec.checkpointSeq = terminalAnchorSeq inputs.request) ∧
    CheckpointHistoryInv pool master masterBytes history root.post := by
  -- Part A: Anchor extraction directly from `load_terminal_inputs_v1` + `hInv`!
  have hAnchor : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      ∃ rec ∈ history,
        rec.globalRoot = terminalAnchorRoot inputs.request ∧
        rec.checkpointSeq = terminalAnchorSeq inputs.request := by
    intro inputs hLoad hTarget
    obtain ⟨ma, ca, _, _, _, hCkDec, hRootEq, hSeqEq⟩ :=
      terminal_load_anchor_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hLoad
    rw [hTarget] at hCkDec
    obtain ⟨rec, hMem, hR, hS⟩ := hInv ca.key inputs.checkpoint hCkDec
    exact ⟨rec, hMem, hR.trans hRootEq, hS.trans hSeqEq⟩
  refine ⟨hAnchor, ?_⟩
  -- Part B: Preservation across `prepare`, `verify`, `settle`, `fee`, and `terminalWrites`
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  have hFoldInv : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log) := by
    unfold run at hSrc
    obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hSrc⟩ := bind_ok_inv _ _ _ hSrc
    have hP := Prod.mk.inj (Result.ok_injective hSrc)
    have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
    have hLogEq : lOut = log := hP.2
    subst hAnsOk; subst hLogEq
    obtain ⟨inputs, layout, marker, plan, feePlan, created, rt1, rt2, verified, host1, settleMaster, markerImg,
      l1, l2, l3, l4, hload, hp, hv, hs, hf, hw⟩ :=
      AspisRefine.Pool.VaultConfig.Write6.terminal_source_stages solana pool accounts data slot rent r0 sOut hostOut lOut hTerm
    have hP12 : l1 <+: l2 := verifyTrace_prefix (List.prefix_refl _) hv
    have hP23 : l2 <+: l3 := by
      unfold settleTrace at hs
      exact collectPool_prefix (List.prefix_refl _) hs
    have hP34 : l3 <+: l4 := by
      cases hfp : feePlan with
      | none => rw [hfp] at hf; rw [hf.2]; try exact List.prefix_refl _
      | some ftp =>
        rw [hfp] at hf
        cases ftp with
        | Native nfp => unfold feeTrace at hf; exact collectPool_prefix (List.prefix_refl _) hf
        | Spl fp => unfold feeTrace at hf; exact collectPool_prefix (List.prefix_refl _) hf
    have hP4w : l4 <+: lOut := terminalWrites_prefix (List.prefix_refl _) hw
    -- Stage 1: `prepare` CPIs (`l1 = pre.map Entry.pool`) are all `SystemBuilt` (hence foreign ≠ pool)
    unfold prepareTrace at hp
    obtain ⟨pre, hprep, hl1⟩ := collect_inv _ Entry.pool [] l1 _ rt1 hp
    simp only [List.nil_append] at hl1
    obtain ⟨mstAcc, isNative, mkAcc, payerAcc, sysAcc, plannedMk, _, _, _, _, _, hPlanW, hMakeMk⟩ :=
      prepare_terminal_creation_exact (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
        layout marker plan feePlan created hprep
    have hPreF : ∀ c ∈ pre, (instruction c).program_id ≠ pool := by
      obtain ⟨_, hNoCreate | ⟨seed, copy, hSeedCall, _⟩⟩ :=
        marker_creation_result (logged solana) (r0, []) (rt1, pre) pool mstAcc mkAcc payerAcc sysAcc
          (terminalMarkerSeeds inputs) plannedMk marker rent created hMakeMk
      · have hEmpty : pre = [] := (Prod.mk.inj hNoCreate.2).2
        subst hEmpty; intro _ h; cases h
      · obtain ⟨calls, hPreEqCalls, hLogged⟩ :=
          seed_creation_log solana clone payerAcc mkAcc mstAcc sysAcc seed
            aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
            pool (terminalMarkerSeeds inputs) rent (r0, []) (rt1, pre) copy hSeedCall
        simp only [List.nil_append] at hPreEqCalls
        rw [hPreEqCalls]
        exact logged_seed_calls_foreign builders pool hPoolNeSys solana payerAcc mkAcc mstAcc sysAcc
          seed aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          pool (terminalMarkerSeeds inputs) r0 rt1 copy calls hLogged
    have hP1L : l1 <+: lOut := hP12.trans (hP23.trans (hP34.trans hP4w))
    have hZ1 : ZeroAssignCpiLog pool u s v w root.pre (pre.map Entry.pool) := by
      rw [← hl1]; exact zeroAssignCpiLog_ofPrefix hP1L hZ
    have hOk1 : ∀ c ∈ pre, CallSucceeded c := fun c hc =>
      hOk (Entry.pool c) (hP1L.subset (by rw [hl1]; exact List.mem_map.mpr ⟨c, hc, rfl⟩))
    have hInv1 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l1) := by
      rw [hl1]
      exact foreign_pool_calls_preserve_checkpoint_history_row pool master masterBytes u s v w
        ownerRow writeFrame root.pre pre history hPreF hZ1 hOk1 hInv
    -- Stage 2: `verify` (`l2`) preserves EVERY account via adopted `verifier_fold`!
    have hVerEq : fold u s v w root.pre l2 = fold u s v w root.pre l1 :=
      AspisRefine.State.MarkerFold33.verifier_fold metas invoke verifierBoundary u s v w verifierFrame
        root.pre pool accounts inputs layout slot () host1 verified l1 l2 hv
    have hInv2 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l2) := by
      rw [hVerEq]; exact hInv1
    -- Stage 3: `settle` (`l3 = l2 ++ post.map Entry.pool`) CPIs are foreign (SPL Token or empty on Native/PrivateTransfer)
    unfold settleTrace at hs
    obtain ⟨post, hSettle, hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    have hPostF : ∀ c ∈ post, (instruction c).program_id ≠ pool :=
      foreign_settle_withdrawal eqRow metas pool token hPoolNeTok tokenId solana accounts mstAcc settleMaster inputs.master
        inputs.request layout.token_start inputs.hints isNative rent plan hPlanW rt1 rt2 post hSettle
    have hP3L : l3 <+: lOut := hP34.trans hP4w
    have hZpost : ZeroAssignCpiLog pool u s v w (fold u s v w root.pre l2) (post.map Entry.pool) := by
      have hZl3 : ZeroAssignCpiLog pool u s v w root.pre (l2 ++ post.map Entry.pool) := by
        rw [← hl3]; exact zeroAssignCpiLog_ofPrefix hP3L hZ
      exact ((zeroAssignCpiLog_append pool u s v w _ _ _).mp hZl3).2
    have hOkPost : ∀ c ∈ post, CallSucceeded c := fun c hc =>
      hOk (Entry.pool c) (hP3L.subset (by rw [hl3]; exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    have hInv3 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l3) := by
      rw [hl3, fold_append]
      exact foreign_pool_calls_preserve_checkpoint_history_row pool master masterBytes u s v w
        ownerRow writeFrame _ post history hPostF hZpost hOkPost hInv2
    -- Stage 4: `fee` (`l4 = l3 ++ post2.map Entry.pool`) CPIs are foreign (SPL Token or empty on none/Native)
    obtain ⟨post2, hl4, hPost2F⟩ : ∃ post2 : List (CallRecord Unit),
        l4 = l3 ++ post2.map Entry.pool ∧ ∀ c ∈ post2, (instruction c).program_id ≠ pool := by
      cases hfp : feePlan with
      | none =>
        rw [hfp] at hf
        exact ⟨[], by simp [hf.2], fun _ h => False.elim (List.not_mem_nil h)⟩
      | some ftp =>
        cases ftp with
        | Native nfp =>
          rw [hfp] at hf
          unfold feeTrace at hf
          obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          have he := fee_settlement_native_log solana _ _ [] post2 accounts settleMaster
            layout.token_start inputs.withdrawal nfp hfs
          have hp2 : post2 = [] := congrArg Prod.snd he
          subst hp2
          exact ⟨[], h4, fun _ h => False.elim (List.not_mem_nil h)⟩
        | Spl fp =>
          rw [hfp] at hf hprep
          have hn : inputs.has_fee = true := by
            by_contra hne
            have hz : inputs.has_fee = false := by simpa using hne
            have := AspisRefine.Pool.FeeV2.zero_fee_preparation (logged solana) pool accounts inputs rent
              (r0, []) (rt1, pre) layout marker plan (some (.Spl fp)) created hz hprep
            cases this
          obtain ⟨_, raw, _, hraw, hins, _, _⟩ :=
            AspisRefine.State.MarkerFold33.FeeV3.prepared_fee_plan_source eqRow (logged solana) pool
              accounts inputs rent (r0, []) (rt1, pre) layout marker plan fp created hn hprep
          have hRawTok : raw.instruction.program_id = token :=
            plan_terminal_fee_spl_program_id eqRow metas token tokenId pool accounts _ inputs.master
              inputs.request layout.token_start inputs.hints inputs.withdrawal rent raw hraw
          have hTokProg : fp.instruction.program_id = token := by
            rw [hins]; exact hRawTok
          unfold feeTrace at hf
          obtain ⟨post2, hfs, h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          exact ⟨post2, h4, foreign_settle_fee pool token hPoolNeTok solana accounts
            settleMaster layout.token_start inputs.withdrawal fp hTokProg rt2 sOut post2 hfs⟩
    have hZpost2 : ZeroAssignCpiLog pool u s v w (fold u s v w root.pre l3) (post2.map Entry.pool) := by
      have hZl4 : ZeroAssignCpiLog pool u s v w root.pre (l3 ++ post2.map Entry.pool) := by
        rw [← hl4]; exact zeroAssignCpiLog_ofPrefix hP4w hZ
      exact ((zeroAssignCpiLog_append pool u s v w _ _ _).mp hZl4).2
    have hOkPost2 : ∀ c ∈ post2, CallSucceeded c := fun c hc =>
      hOk (Entry.pool c) (hP4w.subset (by rw [hl4]; exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    have hInv4 : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre l4) := by
      rw [hl4, fold_append]
      exact foreign_pool_calls_preserve_checkpoint_history_row pool master masterBytes u s v w
        ownerRow writeFrame _ post2 history hPost2F hZpost2 hOkPost2 hInv3
    -- Helper: any Pool-owned key `k` at `root.pre` keeps its exact `(owner, data)` across `l4`!
    have hPoolKeyStable4 : ∀ k, (root.pre k).copied_owner = pool →
        (fold u s v w root.pre l4 k).copied_owner = pool ∧
        (fold u s v w root.pre l4 k).copied_data = (root.pre k).copied_data := by
      intro k hkOwn
      have h1 : (fold u s v w root.pre l1 k).copied_owner = pool ∧
          (fold u s v w root.pre l1 k).copied_data = (root.pre k).copied_data := by
        rw [hl1]
        exact (fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame root.pre
          (pre.map Entry.pool) k hZ1 (fun e he => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hOk1 c hc) (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hPreF c hc)).1 hkOwn
      have h2 : (fold u s v w root.pre l2 k).copied_owner = pool ∧
          (fold u s v w root.pre l2 k).copied_data = (root.pre k).copied_data := by
        rw [hVerEq]; exact h1
      have h3 : (fold u s v w root.pre l3 k).copied_owner = pool ∧
          (fold u s v w root.pre l3 k).copied_data = (root.pre k).copied_data := by
        rw [hl3, fold_append]
        have hp3 := (fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame
          (fold u s v w root.pre l2) (post.map Entry.pool) k hZpost
          (fun e he => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hOkPost c hc)
          (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hPostF c hc)).1 h2.1
        exact ⟨hp3.1, hp3.2.trans h2.2⟩
      rw [hl4, fold_append]
      have hp4 := (fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame
        (fold u s v w root.pre l3) (post2.map Entry.pool) k hZpost2
        (fun e he => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hOkPost2 c hc)
        (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hPost2F c hc)).1 h3.1
      exact ⟨hp4.1, hp4.2.trans h3.2⟩
    -- Stage 5: `terminalWrites` (lane `0..768`, page `TwoRootPrefix`/`OneRootPrefix`/`AppendOne`, marker `0..208`)
    unfold terminalWrites at hw
    obtain ⟨aiLane, hAiLane, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨authVal, hAuthVal, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hPageWrite, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨aiPage, hAiPage, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨aiMk, hAiMk, hw⟩ := trace_lift_inv _ _ _ _ hw
    obtain ⟨rL0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
    cases rL0 with
    | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
    | Ok len0 =>
      dsimp only at hw
      obtain ⟨rL1, _, hw⟩ := trace_lift_inv _ _ _ _ hw
      cases rL1 with
      | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
      | Ok len1 =>
        dsimp only at hw
        obtain ⟨rL2, _, hw⟩ := trace_lift_inv _ _ _ _ hw
        cases rL2 with
        | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
        | Ok len2 =>
          dsimp only at hw
          obtain ⟨sL0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
          obtain ⟨laneLen, hLaneLen, hw⟩ := trace_lift_inv _ _ _ _ hw
          obtain ⟨b0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
          cases b0 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
            have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
          | true =>
            simp only [↓reduceIte] at hw
            obtain ⟨b1, hFits1, hw⟩ := trace_lift_inv _ _ _ _ hw
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hw
              obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
              have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
            | true =>
              simp only [↓reduceIte] at hw
              obtain ⟨sM0, _, hw⟩ := trace_lift_inv _ _ _ _ hw
              obtain ⟨b2, _, hw⟩ := trace_lift_inv _ _ _ _ hw
              cases b2 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hw
                obtain ⟨_, _, hw⟩ := trace_lift_inv _ _ _ _ hw
                have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
              | true =>
                simp only [↓reduceIte] at hw
                obtain ⟨sLane, hSLane, hw⟩ := trace_lift_inv _ _ _ _ hw
                unfold AspisRefine.Pool.Combined30.write at hw
                obtain ⟨rLaneWr, hLaneWr, hw⟩ := trace_emit_inv _ _ _ _ _ hw
                cases rLaneWr with
                | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
                | Ok uL =>
                  dsimp only at hw
                  obtain ⟨rPageWr, lAfterPage, hRW, hw⟩ := trace_bind_inv _ _ _ _ hw
                  cases rPageWr with
                  | Err _ => dsimp only at hw; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hw; cases he
                  | Ok uP =>
                    dsimp only at hw
                    obtain ⟨sMk, hSMk, hw⟩ := trace_lift_inv _ _ _ _ hw
                    obtain ⟨hMkWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hw
                    have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans lane_bytes_const_768)
                    have hSLaneEq : sLane = Array.to_slice verified.next_lane_image := (Result.ok_injective hSLane).symm
                    have hSMkEq : sMk = Array.to_slice markerImg := (Result.ok_injective hSMk).symm
                    have hLaneSub : laneLen.val - (0#usize).val = sLane.val.length := by
                      rw [hL768, hSLaneEq]; simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                    have hMkSub : (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val -
                        (0#usize).val = sMk.val.length := by
                      rw [hSMkEq]
                      simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
                        Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                    -- Step through the 3 page-write cases of `layout.page`
                    cases hLP : layout.page with
                    | Genesis =>
                      rw [hLP] at hPageWrite
                      unfold pair_forest.terminal_page_write_v1 at hPageWrite
                      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
                      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨_, hRest⟩
                      rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                      rw [← hPW] at hRW hFits1
                      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
                      dsimp only at hRW
                      obtain ⟨sP, hSP, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨pLen, hPLen, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨hRP, hLPageEq⟩ := trace_emit_end _ _ _ _ _ hRW
                      rw [hLogForm, hLPageEq] at hBounds ⊢
                      have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                      have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                        unfold pair_forest.root_page_write_fits_v1 at hFits1
                        simp only [lift, bind_ok] at hFits1
                        obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                        have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                        subst hPEq
                        have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                        rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                      simp only [List.append_assoc] at hBounds ⊢
                      rw [fold_append]
                      rw [writeLogInBounds_append] at hBounds
                      obtain ⟨_, hBSuf⟩ := hBounds
                      let st4 := fold u s v w root.pre l4
                      let stL := w aiLane 0#usize laneLen sLane st4
                      let stP := w aiPage 0#usize pLen sP stL
                      have hInvL := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiLane 0#usize laneLen sLane st4 history hInv4 (Nat.zero_le _) hLaneSub hBSuf.1 hLaneWr (Or.inl (by simp [hL768]))
                      have hInvP := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiPage 0#usize pLen sP stL history hInvL hRangePage.1 hRangePage.2 hBSuf.2.1 hRP
                        (Or.inr (Or.inl ⟨rfl, by
                          rw [hSPeq]
                          simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                            prefix_two_byte2_80 _ _ _ pref hPref⟩))
                      exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                        sMk stP history hInvP (Nat.zero_le _) hMkSub hBSuf.2.2.1 hMkWr
                        (Or.inl (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]))
                    | Rollover nextIdx pageNum =>
                      rw [hLP] at hPageWrite
                      unfold pair_forest.terminal_page_write_v1 at hPageWrite
                      obtain ⟨pref, hPref, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
                      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨_, hRest⟩
                      rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                      rw [← hPW] at hRW hFits1
                      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
                      dsimp only at hRW
                      obtain ⟨sP, hSP, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨pLen, hPLen, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨hRP, hLPageEq⟩ := trace_emit_end _ _ _ _ _ hRW
                      rw [hLogForm, hLPageEq] at hBounds ⊢
                      have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                      have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                        unfold pair_forest.root_page_write_fits_v1 at hFits1
                        simp only [lift, bind_ok] at hFits1
                        obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                        have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                        subst hPEq
                        have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                        rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                      simp only [List.append_assoc] at hBounds ⊢
                      rw [fold_append]
                      rw [writeLogInBounds_append] at hBounds
                      obtain ⟨_, hBSuf⟩ := hBounds
                      let st4 := fold u s v w root.pre l4
                      let stL := w aiLane 0#usize laneLen sLane st4
                      let stP := w aiPage 0#usize pLen sP stL
                      have hInvL := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiLane 0#usize laneLen sLane st4 history hInv4 (Nat.zero_le _) hLaneSub hBSuf.1 hLaneWr (Or.inl (by simp [hL768]))
                      have hInvP := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiPage 0#usize pLen sP stL history hInvL hRangePage.1 hRangePage.2 hBSuf.2.1 hRP
                        (Or.inr (Or.inl ⟨rfl, by
                          rw [hSPeq]
                          simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                            prefix_one_byte2_80 _ _ _ _ pref hPref⟩))
                      exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                        aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                        sMk stP history hInvP (Nat.zero_le _) hMkSub hBSuf.2.2.1 hMkWr
                        (Or.inl (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]))
                    | SamePage hdr =>
                      rw [hLP] at hPageWrite
                      unfold pair_forest.terminal_page_write_v1 at hPageWrite
                      obtain ⟨rpa, _, hPageWrite⟩ := bind_ok_inv _ _ _ hPageWrite
                      rcases Prod.mk.inj (Result.ok_injective hPageWrite) with ⟨hPI, hRest⟩
                      rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                      rw [← hPW] at hRW hFits1
                      rw [← hPI] at hAiPage
                      unfold rootWrites AspisRefine.Pool.Combined30.write at hRW
                      dsimp only at hRW
                      obtain ⟨sR, hSR, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                      obtain ⟨rR, hRR, hRW⟩ := trace_emit_inv _ _ _ _ _ hRW
                      cases rR with
                      | Err _ => dsimp only at hRW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hRW; cases he
                      | Ok uR =>
                        dsimp only at hRW
                        obtain ⟨sF, hSF, hRW⟩ := trace_lift_inv _ _ _ _ hRW
                        obtain ⟨hRF, hLPageEq⟩ := trace_emit_end _ _ _ _ _ hRW
                        rw [hLogForm, hLPageEq] at hBounds ⊢
                        have hFitsAppend := hFits1
                        unfold pair_forest.root_page_write_fits_v1 at hFitsAppend
                        simp only [lift, bind_ok] at hFitsAppend
                        obtain ⟨bR, hbR, hFitsAppend⟩ := bind_ok_inv _ _ _ hFitsAppend
                        cases bR with
                        | false => simp at hFitsAppend
                        | true =>
                          simp only [↓reduceIte] at hFitsAppend
                          have hSReq : sR = Array.to_slice rpa.root_bytes := (Result.ok_injective hSR).symm
                          have hSFeq : sF = Array.to_slice rpa.filled_bytes := (Result.ok_injective hSF).symm
                          have hRangeR : rpa.root_start.val ≤ rpa.root_end.val ∧
                              rpa.root_end.val - rpa.root_start.val = sR.val.length := by
                            have hrf := range_facts len1 rpa.root_start rpa.root_end (Array.to_slice rpa.root_bytes) hbR
                            rw [hSReq]; exact ⟨hrf.1, hrf.2.1⟩
                          have hRangeF : rpa.filled_start.val ≤ rpa.filled_end.val ∧
                              rpa.filled_end.val - rpa.filled_start.val = sF.val.length := by
                            have hrf := range_facts len1 rpa.filled_start rpa.filled_end (Array.to_slice rpa.filled_bytes) hFitsAppend
                            rw [hSFeq]; exact ⟨hrf.1, hrf.2.1⟩
                          -- Extract that `aiPage` (`accounts[3]`) is a Pool-owned 8256-byte page at `root.pre`!
                          obtain ⟨isNat', _, hLayout⟩ :=
                            prepare_layout_call (logged solana) pool accounts inputs rent (r0, []) (rt1, pre)
                              layout marker plan feePlan created hprep
                          have hPaPre : (root.pre aiPage.key).copied_owner = pool ∧
                              (root.pre aiPage.key).copied_data.deref.val.length = 8256 := by
                            obtain ⟨pg, hCurIdx, hPgOwn, hPgLen⟩ :=
                              spend_layout_same_page_validates eqRow cellBytes carried root.pre pool accounts
                                inputs.lane inputs.withdrawal inputs.has_fee isNat' inputs.hints layout hdr
                                hEntryOwner hEntryData hLayout hLP
                            have hEqP : aiPage = pg := Result.ok_injective (hAiPage.symm.trans hCurIdx)
                            rw [hEqP]; exact ⟨hPgOwn, hPgLen⟩
                          have hPa4 := hPoolKeyStable4 aiPage.key hPaPre.1
                          simp only [List.append_assoc] at hBounds ⊢
                          rw [fold_append]
                          rw [writeLogInBounds_append] at hBounds
                          obtain ⟨_, hBSuf⟩ := hBounds
                          let st4 := fold u s v w root.pre l4
                          let stL := w aiLane 0#usize laneLen sLane st4
                          let stR := w aiPage rpa.root_start rpa.root_end sR stL
                          let stF := w aiPage rpa.filled_start rpa.filled_end sF stR
                          have hPa4Len : (st4 aiPage.key).copied_data.deref.val.length = 8256 := by
                            show (fold u s v w root.pre l4 aiPage.key).copied_data.deref.val.length = 8256
                            rw [hPa4.2]; exact hPaPre.2
                          have hBL : laneLen.val ≤ (st4 aiLane.key).copied_data.deref.val.length := hBSuf.1
                          have hBR : rpa.root_end.val ≤ (stL aiPage.key).copied_data.deref.val.length := hBSuf.2.1
                          have hBF : rpa.filled_end.val ≤ (stR aiPage.key).copied_data.deref.val.length := hBSuf.2.2.1
                          have hBMk : (aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES).val ≤
                              (stF aiMk.key).copied_data.deref.val.length := hBSuf.2.2.2.1
                          have hInvL := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiLane 0#usize laneLen sLane st4 history hInv4 (Nat.zero_le _) hLaneSub hBL hLaneWr (Or.inl (by simp [hL768]))
                          have hPaLenAfterL : (stL aiPage.key).copied_data.deref.val.length = 8256 := by
                            have hwd := writeData aiLane 0#usize laneLen sLane st4 (Nat.zero_le _) hLaneSub hBL hLaneWr
                            by_cases hEqKey : aiPage.key = aiLane.key
                            · show (w aiLane 0#usize laneLen sLane st4 aiPage.key).copied_data.deref.val.length = 8256
                              have h0 : (0#usize).val = 0 := rfl
                              rw [hEqKey, hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                              rw [hEqKey] at hPa4Len; omega
                            · show (w aiLane 0#usize laneLen sLane st4 aiPage.key).copied_data.deref.val.length = 8256
                              rw [hwd.2.2.2 _ hEqKey]; exact hPa4Len
                          have hInvR := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiPage rpa.root_start rpa.root_end sR stL history hInvL hRangeR.1 hRangeR.2 hBR hRR (Or.inr (Or.inr (by omega)))
                          have hPaLenAfterR : (stR aiPage.key).copied_data.deref.val.length = 8256 := by
                            have hwd := writeData aiPage rpa.root_start rpa.root_end sR stL hRangeR.1 hRangeR.2 hBR hRR
                            show (w aiPage rpa.root_start rpa.root_end sR stL aiPage.key).copied_data.deref.val.length = 8256
                            rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                            omega
                          have hInvF := write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiPage rpa.filled_start rpa.filled_end sF stR history hInvR hRangeF.1 hRangeF.2 hBF hRF (Or.inr (Or.inr (by omega)))
                          exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                            aiMk 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                            sMk stF history hInvF (Nat.zero_le _) hMkSub hBMk hMkWr
                            (Or.inl (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]))
  intro k ck hDec
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

/-! ## 6. Non-Pool, Preprocessing, and Failed Transaction Preservation -/

#print axioms terminal_step_checkpoint_history_row

end AspisE2E.PortH.M2
