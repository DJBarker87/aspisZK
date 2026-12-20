import E2EPortHM2Ckpt

/-!
# E2EPortHM2CkptB: initialize, deposit and checkpoint handlers of the checkpoint history, with the row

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

private theorem initializeWrites_write_stop_gt_192 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (masterImg : Array U8 384#usize)
    (laneImgs : Slice (Array U8 768#usize)) (initial final : List (Entry R))
    (h : initializeWrites accounts created masterImg laneImgs initial = .ok (.Ok (), final)) :
    ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ final →
      .WRITE a start stop bytes ans ∈ initial ∨ 192 < stop.val := by
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have hwe := Result.ok_injective h
    cases hwe
    intro a start stop bytes ans hMem
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with hInit | h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl hInit
    · cases h0; right
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
      decide
    all_goals
      cases ‹Entry.WRITE a start stop bytes ans = Entry.WRITE _ _ _ _ _›
      right
      have h768 : _ = 768#usize := Result.ok_injective ((by assumption : _ = .ok _).symm.trans lane_bytes_const_768)
      rw [h768]; decide

/-- **Handler 1 (`AS8I` `initialize`, SPL & native)**: preserves `CheckpointHistoryInv` unchanged!
Every write in `initializeTrace` has `stop = 384` (master) or `stop = 768` (lanes 0..7) — strictly `> 192` —
and all CPIs target `system` or `token` (`≠ pool`). -/
theorem initialize_preserves_checkpoint_history_row
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    CheckpointHistoryInv pool master masterBytes history root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, hNoVer⟩ := initialize_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  have hAllStopGt192 : ∀ a start stop bytes ans, .WRITE a start stop bytes ans ∈ log → 192 < stop.val := by
    have hSrc' := hSrc
    unfold initializeTrace nativeInitializeTrace at hSrc'
    trace_steps hSrc'
    all_goals
      try casesm* _ × _
      trace_steps hSrc'
      have he := Result.ok_injective hSrc'
      try casesm* _ × _; cases he; try casesm* Unit
      simp only [Result.ok.injEq] at *
      try unfold create_initialize_accounts_v1Trace at *
      try unfold create_native_initialize_accounts_v1Trace at *
      obtain ⟨calls, _, hLE⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
      simp only [List.nil_append] at hLE
      intro a start stop bytes ans hMem
      have hGt := initializeWrites_write_stop_gt_192 accounts _ _ _ _ _ (by assumption) a start stop bytes ans hMem
      rcases hGt with hOld | hBig
      · rw [hLE] at hOld; obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
      · exact hBig
  have hFoldInv : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log) := by
    obtain ⟨_, _, _, _, _, _, _, logEq, facts⟩ :=
      initialize_source_facts eqRow solana pool system accounts data rent r0 r1 log systemId hSrc
    apply fold_preserves_checkpoint_history_no_192_write_row pool master masterBytes u s v w
      ownerRow writeData writeFrame root.pre log history hInv hBounds hZ hOk hPoolCpi hNoVer
    intro a start stop bytes ans hMem
    have hGt := hAllStopGt192 a start stop bytes ans hMem
    rw [logEq] at hMem
    rcases List.mem_append.mp hMem with hOld | hWr
    · obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
    · obtain ⟨_, _, _, _, _, _, _, _, hRange, hAns, hWrOk⟩ := facts a start stop bytes ans hWr
      exact ⟨hAns, hWrOk, hRange.1, hRange.2.1, Or.inl hGt⟩
  intro k ck hDec
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

private theorem root_page_header_has_to_bytes
    (key : solana_pubkey.Pubkey) (pn fs : U64) (filled : U16) (hdr : Array U8 64#usize)
    (h : history.root_page_header_bytes_v1 key pn fs filled = .ok hdr) :
    ∃ lb, solana_pubkey.Pubkey.to_bytes key = .ok lb := by
  unfold history.root_page_header_bytes_v1 at h
  trace_steps h
  all_goals exact ⟨_, by assumption⟩

/-- Helper: every `Entry.WRITE` in `rootWrites pa pw` either writes `0..96`/`0..128` with byte 2 = `80#u8`
(`"ASPR"`, from `new_root_page_prefix_one_v1` / `new_root_page_prefix_two_v1`) OR targets an existing
validated 8256-byte page (`AppendOne`, whose `start..stop` preserves length `8256 > 192`). -/
theorem prefix_one_byte2_80
    (key : solana_pubkey.Pubkey) (pn fs : U64) (root : Digest12) (out : Array U8 96#usize)
    (h : history.new_root_page_prefix_one_v1 key pn fs root = .ok out) :
    out.val[2]? = some 80#u8 := by
  have hToB : ∃ lb, solana_pubkey.Pubkey.to_bytes key = .ok lb := by
    unfold history.new_root_page_prefix_one_v1 at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a, ha, _⟩ := bind_ok_inv _ _ _ h
    exact root_page_header_has_to_bytes key pn fs 1#u16 a ha
  obtain ⟨lb, hlb⟩ := hToB
  obtain ⟨out', h', hVal⟩ := prefix_one30 key lb hlb pn fs root
  have hEq : out = out' := Result.ok_injective (h.symm.trans h')
  rw [hEq, hVal]
  simp [PagePrefixOne30, Header30]

theorem prefix_two_byte2_80
    (key : solana_pubkey.Pubkey) (first second : Digest12) (out : Array U8 128#usize)
    (h : history.new_root_page_prefix_two_v1 key 0#u64 0#u64 first second = .ok out) :
    out.val[2]? = some 80#u8 := by
  have hToB : ∃ lb, solana_pubkey.Pubkey.to_bytes key = .ok lb := by
    unfold history.new_root_page_prefix_two_v1 at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a, ha, _⟩ := bind_ok_inv _ _ _ h
    exact root_page_header_has_to_bytes key 0#u64 0#u64 2#u16 a ha
  obtain ⟨lb, hlb⟩ := hToB
  obtain ⟨out', h', hVal⟩ := spec_result (prefix_probe27 key lb hlb first second)
  have hEq : out = out' := Result.ok_injective (h.symm.trans h')
  rw [hEq, hVal]
  simp [PagePrefix27]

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

private theorem root_page_bytes_const_8256 :
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES = .ok 8256#usize := by
  have hCap : aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY = .ok 256#usize := by
    unfold aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY
      aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
    have hlt : (8#u8).val < UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, Usize.numBits, *]
    simp only [hlt, ↓reduceIte]
    congr 1
    apply UScalar.val_eq_imp
    change (1#usize.bv <<< (8#u8).val).toNat = (256#usize).val
    rw [BitVec.toNat_shiftLeft]
    have h1 : (1#usize).bv.toNat = 1 := rfl
    have h8 : (8#u8).val = 8 := rfl
    have h256 : (256#usize).val = 256 := rfl
    rw [h1, h8, h256, Nat.mod_eq_of_lt (by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])]
    rfl
  rw [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_HEADER_BYTES,
    hCap, bind_ok]
  rw [AspisRefine.Parser.usize_mul_result 32#usize 256#usize 8192#usize (by decide)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result 64#usize 8192#usize 8256#usize (by decide)

private theorem validate_root_page_bytes_len
    (s : Slice U8) (expPool : solana_pubkey.Pubkey) (expPage : U64)
    (hdr : AspisX2.history.RootPageHeaderV1)
    (h : AspisX2.history.validate_root_page_bytes s expPool expPage = .ok (.Ok hdr)) :
    s.val.length = 8256 := by
  unfold AspisX2.history.validate_root_page_bytes at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv _ _ _ h
  have h8256 : i1 = 8256#usize := Result.ok_injective (hi1.symm.trans root_page_bytes_const_8256)
  subst h8256
  by_cases hE : Slice.len s = 8256#usize
  · have hv := congrArg UScalar.val hE
    simpa [Slice.len] using hv
  · have hne : (Slice.len s != 8256#usize) = true := bne_iff_ne.mpr hE
    rw [hne] at h; simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h

theorem validate_lane_current_page_owner_and_len
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey)
    (la page : solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (writable : Bool) (bumpHint : Option U8)
    (hPageOwn : page.owner = (before page.key).copied_owner)
    (hPageData : cellBytes page.data = (before page.key).copied_data.deref)
    (hdr : AspisX2.history.RootPageHeaderV1)
    (h : pair_forest.validate_lane_current_page pool la page lane writable bumpHint = .ok (.Ok hdr)) :
    (before page.key).copied_owner = pool ∧ (before page.key).copied_data.deref.val.length = 8256 := by
  unfold pair_forest.validate_lane_current_page at h
  obtain ⟨loc, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
  | Continue _ =>
    dsimp only at h
    have hOwn := require_program_account_owner eqRow page pool writable
      (by rw [← try_branch_continue_inv r () hcf]; exact hr)
    split at h
    · cases Result.ok_injective h
    · cases bumpHint with
      | none =>
        dsimp only at h
        obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf1 with
        | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
        | Continue _ =>
          dsimp only at h
          obtain ⟨⟨r2, _⟩, hBorrow, h⟩ := bind_ok_inv _ _ _ h
          cases r2 with
          | Err _ => cases Result.ok_injective h
          | Ok refD =>
            obtain ⟨slD, hDeref, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨r3, hValB, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
            cases cf2 with
            | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
            | Continue h0 =>
              have hEq := try_branch_continue_inv r3 h0 hcf2
              rw [hEq] at hValB
              have hData := borrow_data_carried cellBytes carried before page hPageData refD _ slD hBorrow hDeref
              rw [hData] at hValB
              exact ⟨hPageOwn.symm.trans hOwn, validate_root_page_bytes_len _ _ _ h0 hValB⟩
      | some bh =>
        dsimp only at h
        obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf1 with
        | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
        | Continue _ =>
          dsimp only at h
          obtain ⟨⟨r2, _⟩, hBorrow, h⟩ := bind_ok_inv _ _ _ h
          cases r2 with
          | Err _ => cases Result.ok_injective h
          | Ok refD =>
            obtain ⟨slD, hDeref, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨r3, hValB, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv _ _ _ h
            cases cf2 with
            | Break res => exact False.elim (from_residual_not_ok _ res hdr h)
            | Continue h0 =>
              have hEq := try_branch_continue_inv r3 h0 hcf2
              rw [hEq] at hValB
              have hData := borrow_data_carried cellBytes carried before page hPageData refD _ slD hBorrow hDeref
              rw [hData] at hValB
              exact ⟨hPageOwn.symm.trans hOwn, validate_root_page_bytes_len _ _ _ h0 hValB⟩

/-- **Handler 2 (`AS8D` `deposit`, SPL & native)**: preserves `CheckpointHistoryInv` unchanged!
Writes only `la` (`0..768`, `768 > 192`) and `pa` (either `OneRootPrefix`/`TwoRootPrefix` with byte 2
`= 80#u8 ≠ 67#u8`, or `AppendOne` on an existing 8256 B page whose length stays `8256 ≠ 192`). -/
theorem deposit_preserves_checkpoint_history_row
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, depositTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    CheckpointHistoryInv pool master masterBytes history root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, hNoVer⟩ := deposit_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  have hFoldInv : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log) := by
    unfold depositTrace at hSrc
    obtain ⟨rLoad, hLoad, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rLoad with
    | Err err =>
      dsimp only at hSrc
      have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
      cases (Prod.mk.inj he).1
    | Ok inputs =>
      dsimp only at hSrc
      obtain ⟨ai, hAi, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨ai1, hAi1, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨isNative, hIsNative, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨rSel, hSel, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rSel with
      | Err err =>
        dsimp only at hSrc
        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
        cases (Prod.mk.inj he).1
      | Ok selected =>
        rcases selected with ⟨mode, tokenStart, expectedAccounts⟩
        dsimp only at hSrc
        obtain ⟨rPlan, hPlan, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        cases rPlan with
        | Err err =>
          dsimp only at hSrc
          have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
          cases (Prod.mk.inj he).1
        | Ok plan =>
          dsimp only at hSrc
          obtain ⟨⟨r3, rt1⟩, log1, hPrepT, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
          cases r3 with
          | Err err =>
            dsimp only at hSrc
            have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
            cases (Prod.mk.inj he).1
          | Ok prepared =>
            rcases prepared with ⟨wPageIdx, createdLen, updNative⟩
            dsimp only at hSrc
            obtain ⟨r4, hAdj, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            cases r4 with
            | Err err =>
              dsimp only at hSrc
              have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
              cases (Prod.mk.inj he).1
            | Ok plan1 =>
              dsimp only at hSrc
              obtain ⟨⟨r5, rt2⟩, log2, hSettleT, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
              cases r5 with
              | Err err =>
                dsimp only at hSrc
                have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                cases (Prod.mk.inj he).1
              | Ok u5 =>
                dsimp only at hSrc
                obtain ⟨r6, log3, hDW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
                have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                have hR6Ok : r6 = .Ok () := (Prod.mk.inj hEnd).1
                subst hR6Ok; subst hLogEq
                unfold prepare_deposit_writable_page_v1Trace at hPrepT
                unfold settle_deposit_transfer_v1Trace at hSettleT
                obtain ⟨pre, hPrep, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hPrepT
                obtain ⟨post, _, hPostEq⟩ := collect_inv _ Entry.pool log1 _ _ _ hSettleT
                simp only [List.nil_append] at hPreEq
                have hMidLog : log2 = (pre ++ post).map Entry.pool := by
                  rw [hPostEq, hPreEq, List.map_append]
                unfold depositWrites at hDW
                obtain ⟨aiLane, hAiLane, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hMode, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                obtain ⟨aiPage, hAiPage, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                obtain ⟨rLen0, hLen0, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                cases rLen0 with
                | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                | Ok len0 =>
                  dsimp only at hDW
                  obtain ⟨rLen1, hLen1, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                  cases rLen1 with
                  | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                  | Ok len1 =>
                    dsimp only at hDW
                    obtain ⟨laneSlice0, hLS0, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                    obtain ⟨laneLen, hLaneLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                    obtain ⟨bFits0, hFits0, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                    cases bFits0 with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                      have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                    | true =>
                      simp only [↓reduceIte] at hDW
                      obtain ⟨bFits1, hFits1, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                      cases bFits1 with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                        obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                      | true =>
                        simp only [↓reduceIte] at hDW
                        obtain ⟨laneSlice, hLaneSlice, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                        unfold AspisRefine.Pool.Combined30.write at hDW
                        obtain ⟨rLaneWr, hLaneWr, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
                        cases rLaneWr with
                        | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                        | Ok uL =>
                          dsimp only at hDW
                          have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans lane_bytes_const_768)
                          have hLSVal : laneSlice = Array.to_slice inputs.next_lane_image := (Result.ok_injective hLaneSlice).symm
                          have hLaneSub : laneLen.val - (0#usize).val = laneSlice.val.length := by
                            rw [hL768, hLSVal]; simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                          cases hm : mode with
                          | FreshGenesis _ _ =>
                            rw [hm] at hMode; unfold pair_forest.deposit_page_write_v1 at hMode
                            obtain ⟨pref, hPref, hMode⟩ := bind_ok_inv _ _ _ hMode
                            rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
                            rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                            rw [← hPW] at hDW hFits1
                            unfold rootWrites AspisRefine.Pool.Combined30.write at hDW
                            dsimp only at hDW
                            obtain ⟨sP, hSP, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨pLen, hPLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨hRP, hLogForm⟩ := trace_emit_end _ _ _ _ _ hDW
                            rw [hLogForm] at hBounds hZ hOk hPoolCpi hNoVer ⊢
                            have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                            have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                              unfold pair_forest.root_page_write_fits_v1 at hFits1
                              simp only [lift, bind_ok] at hFits1
                              obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                              have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                              subst hPEq
                              have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                              rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                            apply fold_preserves_checkpoint_history_no_192_write_row pool master masterBytes u s v w
                              ownerRow writeData writeFrame root.pre _ history hInv hBounds hZ hOk hPoolCpi hNoVer
                            intro a start stop bytes ans hMem
                            simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
                            rcases hMem with hOld | hL | hP
                            · rw [hMidLog] at hOld; obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
                            · cases hL
                              exact ⟨rfl, hLaneWr, Nat.zero_le _, hLaneSub, Or.inl (by simp [hL768])⟩
                            · cases hP
                              refine ⟨rfl, hRP, hRangePage.1, hRangePage.2, Or.inr ⟨rfl, ?_⟩⟩
                              rw [hSPeq]
                              simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                                prefix_two_byte2_80 _ _ _ pref hPref
                          | FreshRollover _ _ _ =>
                            rw [hm] at hMode; unfold pair_forest.deposit_page_write_v1 at hMode
                            obtain ⟨pref, hPref, hMode⟩ := bind_ok_inv _ _ _ hMode
                            rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
                            rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                            rw [← hPW] at hDW hFits1
                            unfold rootWrites AspisRefine.Pool.Combined30.write at hDW
                            dsimp only at hDW
                            obtain ⟨sP, hSP, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨pLen, hPLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨hRP, hLogForm⟩ := trace_emit_end _ _ _ _ _ hDW
                            rw [hLogForm] at hBounds hZ hOk hPoolCpi hNoVer ⊢
                            have hSPeq : sP = Array.to_slice pref := (Result.ok_injective hSP).symm
                            have hRangePage : (0#usize).val ≤ pLen.val ∧ pLen.val - (0#usize).val = sP.val.length := by
                              unfold pair_forest.root_page_write_fits_v1 at hFits1
                              simp only [lift, bind_ok] at hFits1
                              obtain ⟨pLen', hPLen', hFits1⟩ := bind_ok_inv _ _ _ hFits1
                              have hPEq : pLen' = pLen := Result.ok_injective (hPLen'.symm.trans hPLen)
                              subst hPEq
                              have hrf := range_facts len1 0#usize pLen' (Array.to_slice pref) hFits1
                              rw [hSPeq]; exact ⟨hrf.1, hrf.2.1⟩
                            apply fold_preserves_checkpoint_history_no_192_write_row pool master masterBytes u s v w
                              ownerRow writeData writeFrame root.pre _ history hInv hBounds hZ hOk hPoolCpi hNoVer
                            intro a start stop bytes ans hMem
                            simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
                            rcases hMem with hOld | hL | hP
                            · rw [hMidLog] at hOld; obtain ⟨_, _, hbad⟩ := List.mem_map.mp hOld; cases hbad
                            · cases hL
                              exact ⟨rfl, hLaneWr, Nat.zero_le _, hLaneSub, Or.inl (by simp [hL768])⟩
                            · cases hP
                              refine ⟨rfl, hRP, hRangePage.1, hRangePage.2, Or.inr ⟨rfl, ?_⟩⟩
                              rw [hSPeq]
                              simpa [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] using
                                prefix_one_byte2_80 _ _ _ _ pref hPref
                          | ExistingSamePage hdr =>
                            rw [hm] at hMode; unfold pair_forest.deposit_page_write_v1 at hMode
                            obtain ⟨rpa, hRpa, hMode⟩ := bind_ok_inv _ _ _ hMode
                            rcases Prod.mk.inj (Result.ok_injective hMode) with ⟨hPI, hRest⟩
                            rcases Prod.mk.inj hRest with ⟨hPW, _⟩
                            rw [← hPW] at hDW hFits1
                            rw [← hPI] at hAiPage
                            unfold rootWrites AspisRefine.Pool.Combined30.write at hDW
                            dsimp only at hDW
                            obtain ⟨sR, hSR, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                            obtain ⟨rR, hRR, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
                            cases rR with
                            | Err err => dsimp only at hDW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hDW; cases he
                            | Ok uR =>
                              dsimp only at hDW
                              obtain ⟨sF, hSF, hDW⟩ := trace_lift_inv _ _ _ _ hDW
                              obtain ⟨hRF, hLogForm⟩ := trace_emit_end _ _ _ _ _ hDW
                              rw [hLogForm] at hBounds hZ hOk hPoolCpi hNoVer ⊢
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
                                -- Extract that `aiPage` is `ai1` (validated 8256-byte Pool-owned page at `root.pre`)
                                have hPaIdx : wPageIdx = pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX := by
                                  rw [hm] at hPrep
                                  have hPrepIdx := prepared_deposit_page_index (logged solana) pool accounts ai ai1
                                    (.ExistingSamePage hdr) isNative tokenStart rent (r0, []) (rt1, pre)
                                    wPageIdx createdLen updNative hPrep
                                  simpa [selected_deposit_page] using hPrepIdx
                                have hAiPageEq : aiPage = ai1 := by
                                  rw [hPaIdx] at hAiPage
                                  exact Result.ok_injective (hAiPage.symm.trans hAi1)
                                have hPaPre : (root.pre aiPage.key).copied_owner = pool ∧
                                    (root.pre aiPage.key).copied_data.deref.val.length = 8256 := by
                                  rw [hAiPageEq]
                                  rw [hm] at hSel
                                  unfold pair_forest.select_deposit_page_mode_v1 at hSel
                                  trace_steps hSel
                                  all_goals
                                    have hS := core.result.Result.Ok.inj (Result.ok_injective hSel)
                                    cases hS
                                    have hValP : pair_forest.validate_lane_current_page pool ai ai1 inputs.lane true none = .ok (.Ok hdr) := by assumption
                                    exact validate_lane_current_page_owner_and_len eqRow cellBytes carried root.pre pool ai ai1
                                      inputs.lane true none
                                      (hEntryOwner pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX ai1 hAi1)
                                      (hEntryData pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX ai1 hAi1)
                                      hdr hValP
                                -- Step through `log2`, `laneWrite`, `rootWrite`, `filledWrite`
                                simp only [List.append_assoc] at hBounds hZ hOk ⊢
                                rw [fold_append]
                                rw [writeLogInBounds_append] at hBounds
                                obtain ⟨hBPre, hBSuf⟩ := hBounds
                                have hZ2 : ZeroAssignCpiLog pool u s v w root.pre ((pre ++ post).map Entry.pool) := by
                                  rw [← hMidLog]; exact zeroAssignCpiLog_prefix hZ
                                have hOk2 : ∀ c ∈ pre ++ post, CallSucceeded c := fun c hc =>
                                  hOk (Entry.pool c) (by simp only [List.append_assoc, List.mem_append, hMidLog]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
                                have hMidF : ∀ c ∈ pre ++ post, (instruction c).program_id ≠ pool := by
                                  intro c hc
                                  exact hPoolCpi c (by simp only [List.append_assoc, List.mem_append, hMidLog]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
                                have hInvMid : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log2) := by
                                  rw [hMidLog]
                                  exact foreign_pool_calls_preserve_checkpoint_history_row pool master masterBytes u s v w
                                    ownerRow writeFrame root.pre (pre ++ post) history hMidF hZ2 hOk2 hInv
                                have hPaMidLen : (fold u s v w root.pre log2 aiPage.key).copied_data.deref.val.length = 8256 := by
                                  rw [hMidLog]
                                  have hPres := (fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame root.pre
                                    ((pre ++ post).map Entry.pool) aiPage.key hZ2
                                    (fun e he => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hOk2 c hc) (by intro e he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hMidF c hc)).1 hPaPre.1
                                  rw [hPres.2]; exact hPaPre.2
                                let st0 := fold u s v w root.pre log2
                                let st1 := w aiLane 0#usize laneLen laneSlice st0
                                let st2 := w aiPage rpa.root_start rpa.root_end sR st1
                                have hPaMidLen0 : (st0 aiPage.key).copied_data.deref.val.length = 8256 := hPaMidLen
                                have hBL : laneLen.val ≤ (st0 aiLane.key).copied_data.deref.val.length := hBSuf.1
                                have hBR : rpa.root_end.val ≤ (st1 aiPage.key).copied_data.deref.val.length := hBSuf.2.1
                                have hBF : rpa.filled_end.val ≤ (st2 aiPage.key).copied_data.deref.val.length := hBSuf.2.2.1
                                have hInvL : CheckpointHistoryInv pool master masterBytes history st1 :=
                                  write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                    aiLane 0#usize laneLen laneSlice st0 history hInvMid
                                    (Nat.zero_le _) hLaneSub hBL hLaneWr (Or.inl (by simp [hL768]))
                                have hPaLenAfterL : (st1 aiPage.key).copied_data.deref.val.length = 8256 := by
                                  have hwd := writeData aiLane 0#usize laneLen laneSlice st0 (Nat.zero_le _) hLaneSub hBL hLaneWr
                                  by_cases hEqKey : aiPage.key = aiLane.key
                                  · show (w aiLane 0#usize laneLen laneSlice st0 aiPage.key).copied_data.deref.val.length = 8256
                                    have h0 : (0#usize).val = 0 := rfl
                                    rw [hEqKey, hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                                    rw [hEqKey] at hPaMidLen0
                                    omega
                                  · show (w aiLane 0#usize laneLen laneSlice st0 aiPage.key).copied_data.deref.val.length = 8256
                                    rw [hwd.2.2.2 _ hEqKey]; exact hPaMidLen0
                                have hInvR : CheckpointHistoryInv pool master masterBytes history st2 :=
                                  write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                    aiPage rpa.root_start rpa.root_end sR st1 history hInvL
                                    hRangeR.1 hRangeR.2 hBR hRR (Or.inr (Or.inr (by omega)))
                                have hPaLenAfterR : (st2 aiPage.key).copied_data.deref.val.length = 8256 := by
                                  have hwd := writeData aiPage rpa.root_start rpa.root_end sR st1 hRangeR.1 hRangeR.2 hBR hRR
                                  show (w aiPage rpa.root_start rpa.root_end sR st1 aiPage.key).copied_data.deref.val.length = 8256
                                  rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]
                                  omega
                                exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                  aiPage rpa.filled_start rpa.filled_end sF st2 history hInvR
                                  hRangeF.1 hRangeF.2 hBF hRF (Or.inr (Or.inr (by omega)))
  intro k ck hDec
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

/-- **Handler 3 (`AS8C` `checkpoint`)**:
- When `ma.key = master`, creates a new `ASC8` checkpoint for `master` carrying the exact
  `RecordedCheckpoint` witness (`preState = root.pre`, 8 live Pool `ASL8` lanes, and
  `pool_v1_pair_forest_global_root_v1 = .ok rec.globalRoot`) and appends `[rec]` to `history`.
- When `ma.key ≠ master`, writes an `ASC8` checkpoint whose `master ≠ masterBytes` (by adopted
  `SdkTypeModels.poolPubkeyBytes`) and preserves `history` unchanged.
- In both cases, all CPIs are foreign System CPIs (`checkpoint_cpis_foreign`) and the master
  write is `0..384` (`384 > 192`). -/
theorem checkpoint_step_checkpoint_history_row
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (root : Execution21) (hSucc : root.RootSuccess)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : checkpointTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, checkpointTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
      u s v w root)
    (hBounds : WriteLogInBounds u s v w root.pre log)
    (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
    (hOk : ∀ e ∈ log, EntryCpiOk e)
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (history : List (RecordedCheckpoint pool master))
    (hInv : CheckpointHistoryInv pool master masterBytes history root.pre) :
    ∃ (extra : List (RecordedCheckpoint pool master)),
      (∀ r ∈ extra, r.preState = root.pre) ∧
      CheckpointHistoryInv pool master masterBytes (extra ++ history) root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, hNoVer⟩ := checkpoint_cpis_foreign builders pool hPoolNeSys
    solana accounts data rent r0 r1 log hSrc
  have hFoldRes : ∃ (extra : List (RecordedCheckpoint pool master)),
      (∀ r ∈ extra, r.preState = root.pre) ∧
      CheckpointHistoryInv pool master masterBytes (extra ++ history) (fold u s v w root.pre log) := by
    unfold checkpointTrace at hSrc
    obtain ⟨rDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf0 with
    | Break res =>
      dsimp only at hSrc
      obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
      have hOk : rE = .Ok () := (Prod.mk.inj he).1
      subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
    | Continue _ =>
      dsimp only at hSrc
      obtain ⟨r1c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf1, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf1 with
      | Break res =>
        dsimp only at hSrc
        obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
        have hOk : rE = .Ok () := (Prod.mk.inj he).1
        subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
      | Continue _ =>
        dsimp only at hSrc
        obtain ⟨r2c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
        cases cf2 with
        | Break res =>
          dsimp only at hSrc
          obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
          have hOk : rE = .Ok () := (Prod.mk.inj he).1
          subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
        | Continue _ =>
          dsimp only at hSrc
          obtain ⟨aiMa, hAiMa, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨iEnd, hIEnd, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨lanes, hLanes, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨aiCa, hAiCa, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨aiPayer, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨aiSys, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨r3c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          obtain ⟨cf3, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
          cases cf3 with
          | Break res =>
            dsimp only at hSrc
            obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
            have hOk : rE = .Ok () := (Prod.mk.inj he).1
            subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
          | Continue _ =>
            dsimp only at hSrc
            obtain ⟨r4c, hR4c, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            obtain ⟨cf4, hcf4, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
            cases cf4 with
            | Break res =>
              dsimp only at hSrc
              obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
              have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
              have hOk : rE = .Ok () := (Prod.mk.inj he).1
              subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
            | Continue plan =>
              dsimp only at hSrc
              have hPlan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool aiMa lanes aiCa = .ok (.Ok plan) := by
                rw [← try_branch_continue_inv r4c plan hcf4]; exact hR4c
              obtain ⟨r5c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
              obtain ⟨cf5, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
              cases cf5 with
              | Break res =>
                dsimp only at hSrc
                obtain ⟨rE, hrE, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
                have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                have hOk : rE = .Ok () := (Prod.mk.inj he).1
                subst hOk; exact False.elim (from_residual_not_ok _ res () hrE)
              | Continue prep =>
                dsimp only at hSrc
                obtain ⟨⟨r6c, rt1⟩, log1, hCreateT, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
                cases r6c with
                | Err err =>
                  dsimp only at hSrc
                  have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                  cases (Prod.mk.inj he).1
                | Ok created =>
                  dsimp only at hSrc
                  obtain ⟨r7c, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
                  cases r7c with
                  | Err err =>
                    dsimp only at hSrc
                    have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                    cases (Prod.mk.inj he).1
                  | Ok ckLen =>
                    dsimp only at hSrc
                    obtain ⟨r8c, log2, hCW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
                    have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc
                    have hR8Ok : r8c = .Ok () := (Prod.mk.inj hEnd).1
                    subst hR8Ok; subst hLogEq
                    unfold create_checkpoint_account_if_needed_v1Trace at hCreateT
                    obtain ⟨pre, _, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hCreateT
                    simp only [List.nil_append] at hPreEq
                    -- Connect `lanes[i]` back to `accounts[1 + i]` for `EntryOwner8` / `EntryData`
                    have hLaneIdxMap : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
                        Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
                        ∃ j : Usize, Slice.index_usize accounts j = .ok a := by
                      intro i a hIdx
                      have h1Eq : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX = 1#usize := by
                        unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
                      have h8Eq : aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT = 8#usize := by
                        unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT; rfl
                      have hEnd9 : iEnd = 9#usize := by
                        have hI := Result.ok_injective hIEnd
                        subst hI
                        rw [h1Eq, h8Eq]
                        apply UScalar.val_eq_imp
                        rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by
                          have hSz : 9 < UScalar.size .Usize := by
                            cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
                          have : (1#usize).val = 1 := rfl
                          have : (8#usize).val = 8 := rfl
                          omega)]
                        rfl
                      have hLanesRange := hLanes
                      rw [h1Eq, hEnd9] at hLanesRange
                      simp only [core.slice.index.Slice.index,
                        core.slice.index.SliceIndexRangeUsizeSlice.index] at hLanesRange
                      by_cases hOkR : (1#usize : Usize) ≤ 9#usize ∧ (9#usize).val ≤ accounts.val.length
                      · have h1le9 : (1#usize : Usize) ≤ 9#usize := hOkR.1
                        have h9le : (9#usize).val ≤ accounts.val.length := hOkR.2
                        have hEqS : Slice.from (List.slice (1#usize).val (9#usize).val accounts.val) (by
                          have := accounts.property; simp [List.slice]; omega) = lanes := by
                          rw [if_pos ⟨h1le9, by simpa [Slice.len] using h9le⟩] at hLanesRange
                          exact Result.ok_injective hLanesRange
                        have hiLt : i.val < 8 := i.isLt
                        let j : Usize := UScalar.ofNatCore (1 + i.val) (by have := i.isLt; scalar_tac)
                        refine ⟨j, ?_⟩
                        rw [← hEqS] at hIdx
                        simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hIdx ⊢
                        simpa [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, List.slice,
                          List.getElem?_take, hiLt, List.getElem?_drop, j, UScalar.ofNatCore_val_eq,
                          Nat.add_comm] using hIdx
                      · rw [if_neg (by simpa [Slice.len] using hOkR)] at hLanesRange
                        exact False.elim (fail_not_ok hLanesRange)
                    have hLanesOwn : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
                        Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
                        a.owner = (root.pre a.key).copied_owner := by
                      intro i a hIdx
                      obtain ⟨j, hj⟩ := hLaneIdxMap i a hIdx
                      exact hEntryOwner j a hj
                    have hLanesData : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
                        Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
                        cellBytes a.data = (root.pre a.key).copied_data.deref := by
                      intro i a hIdx
                      obtain ⟨j, hj⟩ := hLaneIdxMap i a hIdx
                      exact hEntryData j a hj
                    obtain ⟨ck, rec, hToB, hRecPre, hRecRoot, hRecSeq, hDecImg⟩ :=
                      checkpoint_plan_extract eqRow boxFromVec cellBytes carried root.pre pool aiMa aiCa lanes
                        hLanesOwn hLanesData plan hPlan
                    -- Peel `checkpointWrites aiCa aiMa ckLen plan.checkpoint_image plan.next_master_image`
                    unfold checkpointWrites at hCW
                    obtain ⟨rMLen, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                    obtain ⟨cfM, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                    cases cfM with
                    | Break res =>
                      dsimp only at hCW
                      obtain ⟨rE, hrE, heq⟩ := bind_ok_inv _ _ _ hCW
                      have hOkE : rE = .Ok () := (Prod.mk.inj (Result.ok_injective heq)).1
                      subst hOkE
                      exact False.elim (from_residual_not_ok _ res () hrE)
                    | Continue mLen =>
                      dsimp only at hCW
                      obtain ⟨sCk0, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                      obtain ⟨bCk, hBCk, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                      cases bCk with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hCW
                        obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                        have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hCW; cases he
                      | true =>
                        simp only [↓reduceIte] at hCW
                        obtain ⟨sMs0, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                        obtain ⟨bMs, hBMs, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                        cases bMs with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hCW
                          obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                          have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hCW; cases he
                        | true =>
                          simp only [↓reduceIte] at hCW
                          obtain ⟨sCk, hSCk, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                          unfold AspisRefine.Pool.Combined30.write at hCW
                          obtain ⟨rCkWr, hCkWr, hCW⟩ := trace_emit_inv _ _ _ _ _ hCW
                          cases rCkWr with
                          | Err err => dsimp only at hCW; have ⟨he, _⟩ := trace_pure_ok_inv _ _ _ _ hCW; cases he
                          | Ok uCk =>
                            dsimp only at hCW
                            obtain ⟨sMs, hSMs, hCW⟩ := trace_lift_inv _ _ _ _ hCW
                            obtain ⟨hMsWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hCW
                            rw [hLogForm] at hBounds hZ hOk hPoolCpi hNoVer ⊢
                            have hSCkEq : sCk = Array.to_slice plan.checkpoint_image := (Result.ok_injective hSCk).symm
                            have hSMsEq : sMs = Array.to_slice plan.next_master_image := (Result.ok_injective hSMs).symm
                            have hCkSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES).val -
                                (0#usize).val = sCk.val.length := by
                              rw [hSCkEq]
                              simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
                                Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                            have hMsSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES).val -
                                (0#usize).val = sMs.val.length := by
                              rw [hSMsEq]
                              simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
                                Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                            -- Step 1: foreign CPIs (`log1 = pre.map Entry.pool`) preserve `CheckpointHistoryInv`
                            simp only [List.append_assoc] at hBounds hZ hOk ⊢
                            rw [fold_append]
                            rw [writeLogInBounds_append] at hBounds
                            obtain ⟨hBPre, hBSuf⟩ := hBounds
                            have hZ1 : ZeroAssignCpiLog pool u s v w root.pre (pre.map Entry.pool) := by
                              rw [← hPreEq]; exact zeroAssignCpiLog_prefix hZ
                            have hOk1 : ∀ c ∈ pre, CallSucceeded c := fun c hc =>
                              hOk (Entry.pool c) (by simp only [List.append_assoc, List.mem_append, hPreEq]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
                            have hPreF : ∀ c ∈ pre, (instruction c).program_id ≠ pool := by
                              intro c hc
                              exact hPoolCpi c (by simp only [List.append_assoc, List.mem_append, hPreEq]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))
                            have hInvMid : CheckpointHistoryInv pool master masterBytes history (fold u s v w root.pre log1) := by
                              rw [hPreEq]
                              exact foreign_pool_calls_preserve_checkpoint_history_row pool master masterBytes u s v w
                                ownerRow writeFrame root.pre pre history hPreF hZ1 hOk1 hInv
                            let st0 := fold u s v w root.pre log1
                            let st1 := w aiCa 0#usize
                              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES sCk st0
                            have hBCkInB : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES).val ≤
                                (st0 aiCa.key).copied_data.deref.val.length := hBSuf.1
                            have hBMsInB : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES).val ≤
                                (st1 aiMa.key).copied_data.deref.val.length := hBSuf.2.1
                            -- Step 2: checkpoint write `aiCa` (0..192, `plan.checkpoint_image`)
                            have hWdCk := writeData aiCa 0#usize
                              aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                              sCk st0 (Nat.zero_le _) hCkSub hBCkInB hCkWr
                            -- Case split on whether this checkpoint targets `master` or another pool!
                            have hSCkLen192 : sCk.val.length = 192 := by
                              rw [hSCkEq]; simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
                            by_cases hMasterEq : aiMa.key = master
                            · subst hMasterEq
                              have hInvAfterCk : CheckpointHistoryInv pool aiMa.key masterBytes (rec :: history) st1 := by
                                intro k ck' hDec'
                                by_cases hk : k = aiCa.key
                                · subst hk
                                  have hLen192 := decode_checkpoint_len_192 _ ck' hDec'.2.1
                                  have hExact := write_zero_exact_slice_of_len w writeData aiCa
                                    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                    sCk st0 (by simpa using hCkSub) hBCkInB hCkWr (hLen192.trans hSCkLen192.symm)
                                  have hDecEq := hDec'.2.1
                                  change aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
                                    (w aiCa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                      sCk st0 aiCa.key).copied_data.deref = .ok (.Ok ck') at hDecEq
                                  rw [hExact, hSCkEq] at hDecEq
                                  have hCkEq : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective (hDecEq.symm.trans hDecImg))
                                  subst hCkEq
                                  exact ⟨rec, List.mem_cons_self, hRecRoot, hRecSeq⟩
                                · have hSame : st1 k = fold u s v w root.pre log1 k := hWdCk.2.2.2 k hk
                                  obtain ⟨r', hr'Mem, hr'Root, hr'Seq⟩ := hInvMid k ck'
                                    ⟨by rw [← hSame]; exact hDec'.1, by rw [← hSame]; exact hDec'.2.1, hDec'.2.2⟩
                                  exact ⟨r', List.mem_cons_of_mem rec hr'Mem, hr'Root, hr'Seq⟩
                              -- Step 3: master write `aiMa` (0..384, `384 > 192`) preserves `rec :: history`!
                              refine ⟨[rec], fun r hr => by
                                simp only [List.mem_singleton] at hr; rw [hr]; exact hRecPre, ?_⟩
                              have hAfterMs := write_step_preserves_checkpoint_history pool aiMa.key masterBytes w writeData
                                aiMa 0#usize
                                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                                sMs st1 (rec :: history) hInvAfterCk
                                (Nat.zero_le _) hMsSub hBMsInB hMsWr
                                (Or.inl (by simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]))
                              exact hAfterMs
                            · -- Different pool (`aiMa.key ≠ master`): `ck.master ≠ masterBytes`!
                              have hCkMasterNe : ck.master ≠ masterBytes := by
                                intro hEqB
                                have hNew1 := bytesRow.1 aiMa.key ck.master hToB
                                have hNew2 := bytesRow.1 master masterBytes hMasterBytes
                                rw [hEqB] at hNew1
                                exact hMasterEq (Result.ok_injective (hNew1.symm.trans hNew2))
                              have hInvAfterCk : CheckpointHistoryInv pool master masterBytes history st1 := by
                                intro k ck' hDec'
                                by_cases hk : k = aiCa.key
                                · subst hk
                                  have hLen192 := decode_checkpoint_len_192 _ ck' hDec'.2.1
                                  have hExact := write_zero_exact_slice_of_len w writeData aiCa
                                    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                    sCk st0 (by simpa using hCkSub) hBCkInB hCkWr (hLen192.trans hSCkLen192.symm)
                                  have hDecEq := hDec'.2.1
                                  change aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
                                    (w aiCa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
                                      sCk st0 aiCa.key).copied_data.deref = .ok (.Ok ck') at hDecEq
                                  rw [hExact, hSCkEq] at hDecEq
                                  have hCkEq : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective (hDecEq.symm.trans hDecImg))
                                  subst hCkEq
                                  exact False.elim (hCkMasterNe hDec'.2.2)
                                · have hSame : st1 k = fold u s v w root.pre log1 k := hWdCk.2.2.2 k hk
                                  exact hInvMid k ck'
                                    ⟨by rw [← hSame]; exact hDec'.1, by rw [← hSame]; exact hDec'.2.1, hDec'.2.2⟩
                              refine ⟨[], fun _ h => False.elim (List.not_mem_nil h), ?_⟩
                              exact write_step_preserves_checkpoint_history pool master masterBytes w writeData
                                aiMa 0#usize
                                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
                                sMs st1 history hInvAfterCk
                                (Nat.zero_le _) hMsSub hBMsInB hMsWr
                                (Or.inl (by simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]))
  obtain ⟨extra, hExtraPre, hFoldInv⟩ := hFoldRes
  refine ⟨extra, hExtraPre, fun k ck hDec => ?_⟩
  exact hFoldInv k ck (checkpointAccountDecodes_of_data_owner_eq (hEp k).1 (hEp k).2 hDec)

/-! ### Helper: Foreign CPIs in `ASQ8` (`prepare`, `verify`, `settle`, `fee`) -/

#print axioms checkpoint_step_checkpoint_history_row

end AspisE2E.PortH.M2
