import E2EPortHM2CkptC
import E2ELeafProvenanceInvariant

/-!
# E2EPortHM2Tree: the tree-invariant handlers (initialize, deposit, checkpoint) with the zero-assign row

Task M2 of `docs/end-to-end/F16-PORTH-RESULT.md` section 13.3, tree side (the side the headline consumes).  Row versions
of `foreign_cpis_preserve_tree_inv` (`E2ELeafTreeCore`) and of `initialize_establishes_tree_inv`,
`initialize_later_preserves_tree_inv`, `deposit_preserves_tree_inv` and `checkpoint_preserves_tree_inv`
(`E2ELeafProvenanceInvariant`).  The premise `zeroAssign : ForeignZeroAssignCpi pool u s v` is replaced by
`hZ : ZeroAssignCpiLog pool u s v w root.pre log` and `hOk : ∀ e ∈ log, EntryCpiOk e`; statements otherwise identical.
The originals are untouched.  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
set_option maxHeartbeats 2000000

namespace AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter
open AspisE2E.LeafProvenance AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
/-- Generic foreign-CPI preservation of `PoolTreeStateInv` across a list of foreign `.pool` calls
(adopted `PoolCpiOwnerWriteRow` + open `ForeignZeroAssignCpi`, via `fold_preserves_unwritten_pool_key`). -/
theorem foreign_cpis_preserve_tree_inv_row {R : Type}
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (es : List (Entry R)) (before : PhysicalAccountState)
    (hZ : ZeroAssignCpiLog pool u s v w before es)
    (hOk : ∀ e ∈ es, EntryCpiOk e)
    (hForeign : ∀ e ∈ es, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool)
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots before) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
      (fold u s v w before es) := by
  have hUnwr : ∀ k,
      ((before k).copied_owner = pool →
        (fold u s v w before es k).copied_owner = pool ∧
        (fold u s v w before es k).copied_data = (before k).copied_data) ∧
      ((before k).copied_owner ≠ pool →
        (fold u s v w before es k).copied_owner = pool →
        ∀ x ∈ (fold u s v w before es k).copied_data.deref.val, x = 0#u8) := by
    intro k
    exact fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame before es k hZ hOk
      (fun e he => by obtain ⟨c, rfl, hNe⟩ := hForeign e he; exact hNe)
  refine {
    masterPresent := by
      obtain ⟨hO, hD⟩ := (hUnwr master).1 hInv.masterPresent.1
      exact ⟨hO, hD.symm ▸ hInv.masterPresent.2⟩
    masterLen := by
      obtain ⟨_, hD⟩ := (hUnwr master).1 hInv.masterPresent.1
      rw [hD]; exact hInv.masterLen
    lanesDistinct := hInv.lanesDistinct
    lanesValid := by
      intro i
      obtain ⟨lane, ⟨hLO, hLD, hLM, hLI, hLB, hMNz, hLLt⟩, hV⟩ := hInv.lanesValid i
      obtain ⟨hO, hD⟩ := (hUnwr (laneKeys i)).1 hLO
      exact ⟨lane, ⟨hO, hD.symm ▸ hLD, hLM, hLI, hD.symm ▸ hLB, hMNz, hLLt⟩, hV⟩
    noOtherMasterLanes := by
      intro k hAO hAHdr
      by_cases hBO : (before k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO
        exact hInv.noOtherMasterLanes k hBO (hD ▸ hAHdr)
      · obtain ⟨x, hxM, hxN⟩ := hasMasterLaneHeader_nonzero masterBytes _ hAHdr
        exact False.elim (hxN ((hUnwr k).2 hBO hAO x hxM))
    leavesFromEvents := hInv.leavesFromEvents
    eventsCanonical := hInv.eventsCanonical
    snapshotsValid := hInv.snapshotsValid
    checkpointsBacked := by
      intro k ck hCk
      by_cases hBO : (before k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO
        exact hInv.checkpointsBacked k ck ⟨hBO, hD ▸ hCk.2.1, hCk.2.2⟩
      · obtain ⟨x, hxM, hxN⟩ := decode_checkpoint_nonzero _ ck hCk.2.1
        exact False.elim (hxN ((hUnwr k).2 hBO hCk.1 x hxM))
  }


private theorem page_bytes_const_8256 :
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
    have hPow : 256 < 2 ^ UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, Usize.numBits, *]
    rw [h1, h8, h256, Nat.mod_eq_of_lt (by omega)]
    decide
  unfold aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_HEADER_BYTES
  rw [hCap, bind_ok, AspisRefine.Parser.usize_mul_result 32#usize 256#usize 8192#usize (by scalar_tac), bind_ok]
  exact AspisRefine.Parser.usize_add_result 64#usize 8192#usize 8256#usize (by scalar_tac)

private theorem wrapping_add_1_k (k : Nat) (hk : k < 8) :
    Std.Usize.wrapping_add 1#usize (Usize.ofNatCore k (by scalar_tac)) =
      Usize.ofNatCore (1 + k) (by scalar_tac) := by
  apply UScalar.eq_of_val_eq
  have hSz : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_add_val_eq, h1]
  have hkV : (Usize.ofNatCore k (by scalar_tac)).val = k := rfl
  have h1kV : (Usize.ofNatCore (1 + k) (by scalar_tac)).val = 1 + k := rfl
  rw [hkV, h1kV, Nat.mod_eq_of_lt (by omega)]

/-- Helper: extract `plan_fresh_program_pda` from `pair_forest.plan_initialize_lane_v1`. -/
private theorem plan_initialize_lane_fresh
    (pool expM : solana_pubkey.Pubkey) (acc : solana_account_info.AccountInfo) (lid : U8)
    (out : processor.FreshPdaPreparationV1 × U8)
    (h : pair_forest.plan_initialize_lane_v1 pool expM acc lid = .ok (.Ok out)) :
    ∃ expL prep,
      processor.plan_fresh_program_pda acc pool expL 768#usize = .ok (.Ok prep) := by
  unfold pair_forest.plan_initialize_lane_v1 at h
  obtain ⟨rA, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cfA, _, h⟩ := bind_ok_inv _ _ _ h
  cases cfA with
  | Break res => exact False.elim (from_residual_not_ok _ _ _ h)
  | Continue pairA =>
    rcases pairA with ⟨expL, bmp⟩
    obtain ⟨sz, hSz, h⟩ := bind_ok_inv _ _ _ h
    have h768 : sz = 768#usize := Result.ok_injective (hSz.symm.trans LeafTreeCore.lane_bytes_const_768)
    subst h768
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv _ _ _ h
    cases cf with
    | Break res => exact False.elim (from_residual_not_ok _ _ _ h)
    | Continue prep =>
      have hOk := try_branch_continue_inv r prep hcf
      rw [hOk] at hr
      exact ⟨expL, prep, hr⟩

/-- Helper: `account_is_zeroed_program_page acc pool = .ok (.Ok true)` implies `acc` is Pool-owned
with ALL bytes equal to `0#u8` at `before` (using ONLY `eqRow`, `PoolBorrowCarried`, and
`page_bytes_are_zero_all_zero`)! -/
private theorem account_is_zeroed_program_page_all_zero
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (before : PhysicalAccountState) (pool : solana_pubkey.Pubkey)
    (acc : solana_account_info.AccountInfo)
    (hOwn : acc.owner = (before acc.key).copied_owner)
    (hData : cellBytes acc.data = (before acc.key).copied_data.deref)
    (hZ : pair_forest.account_is_zeroed_program_page acc pool = .ok (.Ok true)) :
    (before acc.key).copied_owner = pool ∧
    ∀ x ∈ (before acc.key).copied_data.deref.val, x = 0#u8 := by
  unfold pair_forest.account_is_zeroed_program_page at hZ
  obtain ⟨bNe, hbNe, hZ⟩ := bind_ok_inv _ _ _ hZ
  cases bNe with
  | true => simp at hZ
  | false =>
    have hOwnerEq : acc.owner = pool := by
      simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at hbNe
      obtain ⟨bEq, hbEq, hbNe⟩ := bind_ok_inv _ _ _ hbNe
      rw [eqRow] at hbEq
      have hBEq : bEq = decide (acc.owner = pool) := (Result.ok_injective hbEq).symm
      subst hBEq
      have hNot := Result.ok_injective hbNe
      have hEqTrue : decide (acc.owner = pool) = true := by cases h : decide (acc.owner = pool) <;> simp_all
      exact of_decide_eq_true hEqTrue
    obtain ⟨dl, _, hZ⟩ := bind_ok_inv _ _ _ hZ
    rw [page_bytes_const_8256, bind_ok] at hZ
    split at hZ; · simp at hZ
    obtain ⟨⟨rB, rel⟩, hBor, hZ⟩ := bind_ok_inv _ _ _ hZ
    cases rB with
    | Err _ => simp at hZ
    | Ok ref =>
      obtain ⟨sl, hDeref, hZ⟩ := bind_ok_inv _ _ _ hZ
      obtain ⟨bZero, hbZero, hZ⟩ := bind_ok_inv _ _ _ hZ
      have hbT : bZero = true := core.result.Result.Ok.inj (Result.ok_injective hZ)
      subst hbT
      have hSlEq : sl = (before acc.key).copied_data.deref :=
        borrow_data_carried cellBytes carried before acc hData ref rel sl hBor hDeref
      rw [hSlEq] at hbZero
      exact ⟨hOwn.symm.trans hOwnerEq, page_bytes_are_zero_all_zero _ hbZero⟩

/-- Direct, fast, heartbeat-free extraction of the common post-plan / post-CPI / write-log
structure from `initializeTrace` (covering both SPL and native initialize branches). -/
private theorem init_trace_extract
    (pool : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
    (hSrc : initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log))
    (hPoolCpi : ∀ c, Entry.pool c ∈ log → (instruction c).program_id ≠ pool) :
    ∃ (plan : pair_forest.InitializePlanV1) (created : pair_forest.InitializeCreatedV1)
      (masterImg : Array U8 384#usize) (images : alloc.vec.Vec (Array U8 768#usize))
      (cpiLog writeLog : List (Entry Unit)),
      processor.require_unique_accounts accounts = .ok (.Ok ()) ∧
      (∃ a0 prep0, Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = plan.expected_master ∧
        processor.plan_fresh_program_pda a0 pool plan.expected_master
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep0)) ∧
      (∀ i : Fin 8, ∃ ai expL prepL,
        Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok ai ∧
        processor.plan_fresh_program_pda ai pool expL 768#usize = .ok (.Ok prepL)) ∧
      HasNonzeroByte (Array.to_slice masterImg).val ∧ (Array.to_slice masterImg).val[2]? = some 77#u8 ∧
      pair_forest.genesis_lane_images_v1 plan.expected_master plan.lane_bumps = .ok (.Ok images) ∧
      log = cpiLog ++ writeLog ∧
      (∀ e ∈ cpiLog, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool) ∧
      initializeWrites accounts created masterImg (alloc.vec.Vec.deref images) cpiLog = .ok (.Ok (), log) := by
  unfold initializeTrace at hSrc
  obtain ⟨b, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
  cases b with
  | true =>
    simp only [↓reduceIte] at hSrc
    obtain ⟨rDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cfDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cfDec with
    | Break _ =>
      dsimp only at hSrc
      obtain ⟨rFR, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1
      rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue val =>
      dsimp only at hSrc
      unfold nativeInitializeTrace at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf0 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rU, hrU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cfU, hcfU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cfU with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by
        rw [← try_branch_continue_inv rU () hcfU]; exact hrU
      dsimp only at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf2 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rPl, hrPl, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rPl with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok plan =>
      dsimp only at hSrc
      obtain ⟨rM, hrM, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rM with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok masterImg =>
      dsimp only at hSrc
      obtain ⟨rI, hrI, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rI with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok images =>
      dsimp only at hSrc
      obtain ⟨⟨rCr, rt1⟩, lCpi, hCr, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      cases rCr with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok created =>
      dsimp only at hSrc
      obtain ⟨rZ, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rZ with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok _ =>
      dsimp only at hSrc
      obtain ⟨rW, lW, hW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      have hEnd := trace_pure_ok_inv _ _ _ _ hSrc
      have hRWOk : rW = .Ok () := (Prod.mk.inj hEnd.1).1
      have hLWEq : lW = log := hEnd.2
      subst hRWOk; subst lW
      unfold create_native_initialize_accounts_v1Trace at hCr
      obtain ⟨pre, _, hCpiEq⟩ := collect_inv _ Entry.pool [] lCpi _ _ hCr
      simp only [List.nil_append] at hCpiEq
      subst hCpiEq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, hLogSplit⟩ :=
        initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) (pre.map Entry.pool) log hW
      obtain ⟨hMNz, hM2⟩ := forest_master_image_magic _ _ _ masterImg hrM
      obtain ⟨hP1, hP2⟩ := plan_initialize_native_extract eqRow pool accounts rent plan hrPl
      refine ⟨plan, created, masterImg, images, pre.map Entry.pool, _, hUniq, hP1, hP2, hMNz, hM2, hrI, hLogSplit, ?_, hW⟩
      intro e heMem; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp heMem
      exact ⟨c, rfl, hPoolCpi c (by rw [hLogSplit]; exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf0 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨rU, hrU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cfU, hcfU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cfU with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by
      rw [← try_branch_continue_inv rU () hcfU]; exact hrU
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf2 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue val =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf3, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf3 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf4, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf4 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cf5, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cf5 with
    | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue _ =>
    dsimp only at hSrc
    obtain ⟨rPl, hrPl, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rPl with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok plan =>
    dsimp only at hSrc
    obtain ⟨rM, hrM, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rM with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok masterImg =>
    dsimp only at hSrc
    obtain ⟨rI, hrI, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rI with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok images =>
    dsimp only at hSrc
    obtain ⟨⟨rCr, rt1⟩, lCpi, hCr, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
    cases rCr with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok created =>
    dsimp only at hSrc
    obtain ⟨rZ, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases rZ with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok _ =>
    dsimp only at hSrc
    obtain ⟨rW, lW, hW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
    have hEnd := trace_pure_ok_inv _ _ _ _ hSrc
    have hRWOk : rW = .Ok () := (Prod.mk.inj hEnd.1).1
    have hLWEq : lW = log := hEnd.2
    subst hRWOk; subst lW
    unfold create_initialize_accounts_v1Trace at hCr
    obtain ⟨pre, _, hCpiEq⟩ := collect_inv _ Entry.pool [] lCpi _ _ hCr
    simp only [List.nil_append] at hCpiEq
    subst hCpiEq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, hLogSplit⟩ :=
      initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) (pre.map Entry.pool) log hW
    obtain ⟨hMNz, hM2⟩ := forest_master_image_magic _ _ _ masterImg hrM
    obtain ⟨hP1, hP2⟩ := plan_initialize_spl_extract eqRow pool accounts plan hrPl
    refine ⟨plan, created, masterImg, images, pre.map Entry.pool, _, hUniq, hP1, hP2, hMNz, hM2, hrI, hLogSplit, ?_, hW⟩
    intro e heMem; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp heMem
    exact ⟨c, rfl, hPoolCpi c (by rw [hLogSplit]; exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩

/-- Factor out the 9-write final-state projection (master + 8 distinct lanes + all other keys)
so `initialize_establishes_tree_inv` stays compact and well below the default 200k heartbeat cap. -/
private theorem nine_writes_final_state
    (pool master : solana_pubkey.Pubkey)
    (w : WriteDataPostState)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (a0 l0 l1 l2 l3 l4 l5 l6 l7 : solana_account_info.AccountInfo)
    (masterImg : Array U8 384#usize) (im0 im1 im2 im3 im4 im5 im6 im7 : Array U8 768#usize)
    (sMid : PhysicalAccountState)
    (hA0Key : a0.key = master)
    (laneAcc : Fin 8 → solana_account_info.AccountInfo)
    (laneImg : Fin 8 → Array U8 768#usize)
    (hAcc0 : laneAcc ⟨0, by decide⟩ = l0) (hAcc1 : laneAcc ⟨1, by decide⟩ = l1)
    (hAcc2 : laneAcc ⟨2, by decide⟩ = l2) (hAcc3 : laneAcc ⟨3, by decide⟩ = l3)
    (hAcc4 : laneAcc ⟨4, by decide⟩ = l4) (hAcc5 : laneAcc ⟨5, by decide⟩ = l5)
    (hAcc6 : laneAcc ⟨6, by decide⟩ = l6) (hAcc7 : laneAcc ⟨7, by decide⟩ = l7)
    (hImg0 : laneImg ⟨0, by decide⟩ = im0) (hImg1 : laneImg ⟨1, by decide⟩ = im1)
    (hImg2 : laneImg ⟨2, by decide⟩ = im2) (hImg3 : laneImg ⟨3, by decide⟩ = im3)
    (hImg4 : laneImg ⟨4, by decide⟩ = im4) (hImg5 : laneImg ⟨5, by decide⟩ = im5)
    (hImg6 : laneImg ⟨6, by decide⟩ = im6) (hImg7 : laneImg ⟨7, by decide⟩ = im7)
    (hDistinctLanes : ∀ i j : Fin 8, (laneAcc i).key = (laneAcc j).key → i = j)
    (hDistinctMaster : ∀ i : Fin 8, (laneAcc i).key ≠ master)
    (hMidM : (sMid master).copied_owner = pool ∧ (sMid master).copied_data.deref.val.length = 384)
    (hMidL : ∀ i : Fin 8, (sMid (laneAcc i).key).copied_owner = pool ∧ (sMid (laneAcc i).key).copied_data.deref.val.length = 768)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 : PhysicalAccountState)
    (hs0 : s0 = w a0 0#usize 384#usize (Array.to_slice masterImg) sMid)
    (hs1 : s1 = w l0 0#usize 768#usize (Array.to_slice im0) s0)
    (hs2 : s2 = w l1 0#usize 768#usize (Array.to_slice im1) s1)
    (hs3 : s3 = w l2 0#usize 768#usize (Array.to_slice im2) s2)
    (hs4 : s4 = w l3 0#usize 768#usize (Array.to_slice im3) s3)
    (hs5 : s5 = w l4 0#usize 768#usize (Array.to_slice im4) s4)
    (hs6 : s6 = w l5 0#usize 768#usize (Array.to_slice im5) s5)
    (hs7 : s7 = w l6 0#usize 768#usize (Array.to_slice im6) s6)
    (hs8 : s8 = w l7 0#usize 768#usize (Array.to_slice im7) s7)
    (hb0 : (384#usize).val ≤ (sMid a0.key).copied_data.deref.val.length)
    (hb1 : (768#usize).val ≤ (s0 l0.key).copied_data.deref.val.length)
    (hb2 : (768#usize).val ≤ (s1 l1.key).copied_data.deref.val.length)
    (hb3 : (768#usize).val ≤ (s2 l2.key).copied_data.deref.val.length)
    (hb4 : (768#usize).val ≤ (s3 l3.key).copied_data.deref.val.length)
    (hb5 : (768#usize).val ≤ (s4 l4.key).copied_data.deref.val.length)
    (hb6 : (768#usize).val ≤ (s5 l5.key).copied_data.deref.val.length)
    (hb7 : (768#usize).val ≤ (s6 l6.key).copied_data.deref.val.length)
    (hb8 : (768#usize).val ≤ (s7 l7.key).copied_data.deref.val.length)
    (hw0 : account_write.write_account_data_v1 a0 0#usize 384#usize (Array.to_slice masterImg) = .ok (.Ok ()))
    (hw1 : account_write.write_account_data_v1 l0 0#usize 768#usize (Array.to_slice im0) = .ok (.Ok ()))
    (hw2 : account_write.write_account_data_v1 l1 0#usize 768#usize (Array.to_slice im1) = .ok (.Ok ()))
    (hw3 : account_write.write_account_data_v1 l2 0#usize 768#usize (Array.to_slice im2) = .ok (.Ok ()))
    (hw4 : account_write.write_account_data_v1 l3 0#usize 768#usize (Array.to_slice im3) = .ok (.Ok ()))
    (hw5 : account_write.write_account_data_v1 l4 0#usize 768#usize (Array.to_slice im4) = .ok (.Ok ()))
    (hw6 : account_write.write_account_data_v1 l5 0#usize 768#usize (Array.to_slice im5) = .ok (.Ok ()))
    (hw7 : account_write.write_account_data_v1 l6 0#usize 768#usize (Array.to_slice im6) = .ok (.Ok ()))
    (hw8 : account_write.write_account_data_v1 l7 0#usize 768#usize (Array.to_slice im7) = .ok (.Ok ())) :
    ((s8 master).copied_owner = pool ∧ (s8 master).copied_data.deref = Array.to_slice masterImg) ∧
    (∀ i : Fin 8, (s8 (laneAcc i).key).copied_owner = pool ∧ (s8 (laneAcc i).key).copied_data.deref = Array.to_slice (laneImg i)) ∧
    (∀ k, k ≠ master → (∀ i : Fin 8, k ≠ (laneAcc i).key) → s8 k = sMid k) := by
  have hSub384 : (384#usize).val - (0#usize).val = (Array.to_slice masterImg).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hSub768 : ∀ (im : Array U8 768#usize), (768#usize).val - (0#usize).val = (Array.to_slice im).val.length := fun im => by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hwd0 := writeData a0 0#usize 384#usize (Array.to_slice masterImg) sMid (Nat.zero_le _) hSub384 hb0 hw0
  have hwd1 := writeData l0 0#usize 768#usize (Array.to_slice im0) s0 (Nat.zero_le _) (hSub768 im0) hb1 hw1
  have hwd2 := writeData l1 0#usize 768#usize (Array.to_slice im1) s1 (Nat.zero_le _) (hSub768 im1) hb2 hw2
  have hwd3 := writeData l2 0#usize 768#usize (Array.to_slice im2) s2 (Nat.zero_le _) (hSub768 im2) hb3 hw3
  have hwd4 := writeData l3 0#usize 768#usize (Array.to_slice im3) s3 (Nat.zero_le _) (hSub768 im3) hb4 hw4
  have hwd5 := writeData l4 0#usize 768#usize (Array.to_slice im4) s4 (Nat.zero_le _) (hSub768 im4) hb5 hw5
  have hwd6 := writeData l5 0#usize 768#usize (Array.to_slice im5) s5 (Nat.zero_le _) (hSub768 im5) hb6 hw6
  have hwd7 := writeData l6 0#usize 768#usize (Array.to_slice im6) s6 (Nat.zero_le _) (hSub768 im6) hb7 hw7
  have hwd8 := writeData l7 0#usize 768#usize (Array.to_slice im7) s7 (Nat.zero_le _) (hSub768 im7) hb8 hw8
  have hw0s : ∀ k, k ≠ a0.key → s0 k = sMid k := fun k hk => hs0 ▸ hwd0.2.2.2 k hk
  have hw1s : ∀ k, k ≠ l0.key → s1 k = s0 k := fun k hk => hs1 ▸ hwd1.2.2.2 k hk
  have hw2s : ∀ k, k ≠ l1.key → s2 k = s1 k := fun k hk => hs2 ▸ hwd2.2.2.2 k hk
  have hw3s : ∀ k, k ≠ l2.key → s3 k = s2 k := fun k hk => hs3 ▸ hwd3.2.2.2 k hk
  have hw4s : ∀ k, k ≠ l3.key → s4 k = s3 k := fun k hk => hs4 ▸ hwd4.2.2.2 k hk
  have hw5s : ∀ k, k ≠ l4.key → s5 k = s4 k := fun k hk => hs5 ▸ hwd5.2.2.2 k hk
  have hw6s : ∀ k, k ≠ l5.key → s6 k = s5 k := fun k hk => hs6 ▸ hwd6.2.2.2 k hk
  have hw7s : ∀ k, k ≠ l6.key → s7 k = s6 k := fun k hk => hs7 ▸ hwd7.2.2.2 k hk
  have hw8s : ∀ k, k ≠ l7.key → s8 k = s7 k := fun k hk => hs8 ▸ hwd8.2.2.2 k hk
  have hNeL : ∀ p q : Fin 8, p ≠ q → (laneAcc p).key ≠ (laneAcc q).key := fun p q h he => h (hDistinctLanes p q he)
  have hNeMA : ∀ p : Fin 8, (laneAcc p).key ≠ a0.key := fun p he => hDistinctMaster p (he.trans hA0Key)
  have hDM0 : l0.key ≠ master := hAcc0 ▸ hDistinctMaster ⟨0, by decide⟩
  have hDM1 : l1.key ≠ master := hAcc1 ▸ hDistinctMaster ⟨1, by decide⟩
  have hDM2 : l2.key ≠ master := hAcc2 ▸ hDistinctMaster ⟨2, by decide⟩
  have hDM3 : l3.key ≠ master := hAcc3 ▸ hDistinctMaster ⟨3, by decide⟩
  have hDM4 : l4.key ≠ master := hAcc4 ▸ hDistinctMaster ⟨4, by decide⟩
  have hDM5 : l5.key ≠ master := hAcc5 ▸ hDistinctMaster ⟨5, by decide⟩
  have hDM6 : l6.key ≠ master := hAcc6 ▸ hDistinctMaster ⟨6, by decide⟩
  have hDM7 : l7.key ≠ master := hAcc7 ▸ hDistinctMaster ⟨7, by decide⟩
  have hFinalMaster : (s8 master).copied_owner = pool ∧ (s8 master).copied_data.deref = Array.to_slice masterImg := by
    have hSkip : s8 master = s0 master := by
      rw [hw8s master hDM7.symm, hw7s master hDM6.symm, hw6s master hDM5.symm, hw5s master hDM4.symm,
          hw4s master hDM3.symm, hw3s master hDM2.symm, hw2s master hDM1.symm, hw1s master hDM0.symm]
    rw [hSkip, hs0, ← hA0Key]
    have hLen384 : (384#usize).val = (Array.to_slice masterImg).val.length := by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    exact ⟨hwd0.1.trans (hA0Key ▸ hMidM.1),
      write_zero_exact_slice_of_len w writeData a0 384#usize (Array.to_slice masterImg) sMid
        hLen384 hb0 hw0 (by rw [hwd0.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hA0Key, hMidM.2]; simp)⟩
  have hExact768 : ∀ (acc : solana_account_info.AccountInfo) (im : Array U8 768#usize) (st : PhysicalAccountState),
      (st acc.key).copied_owner = pool → (st acc.key).copied_data.deref.val.length = 768 →
      (768#usize).val ≤ (st acc.key).copied_data.deref.val.length →
      account_write.write_account_data_v1 acc 0#usize 768#usize (Array.to_slice im) = .ok (.Ok ()) →
      (w acc 0#usize 768#usize (Array.to_slice im) st acc.key).copied_owner = pool ∧
      (w acc 0#usize 768#usize (Array.to_slice im) st acc.key).copied_data.deref = Array.to_slice im := by
    intro acc im st hO hL hB hW
    have hwd := writeData acc 0#usize 768#usize (Array.to_slice im) st (Nat.zero_le _) (hSub768 im) hB hW
    have hLen768 : (768#usize).val = (Array.to_slice im).val.length := by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    exact ⟨hwd.1.trans hO, write_zero_exact_slice_of_len w writeData acc 768#usize (Array.to_slice im) st
      hLen768 hB hW
      (by rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hL]; simp)⟩
  have hFinalLane : ∀ i : Fin 8, (s8 (laneAcc i).key).copied_owner = pool ∧
      (s8 (laneAcc i).key).copied_data.deref = Array.to_slice (laneImg i) := by
    intro ⟨idx, hIdx⟩
    interval_cases idx
    · rw [hAcc0, hImg0]
      have hPost : s8 l0.key = s1 l0.key := by
        rw [hw8s l0.key (hAcc7 ▸ hAcc0 ▸ (hNeL ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw7s l0.key (hAcc6 ▸ hAcc0 ▸ (hNeL ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw6s l0.key (hAcc5 ▸ hAcc0 ▸ (hNeL ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw5s l0.key (hAcc4 ▸ hAcc0 ▸ (hNeL ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw4s l0.key (hAcc3 ▸ hAcc0 ▸ (hNeL ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw3s l0.key (hAcc2 ▸ hAcc0 ▸ (hNeL ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).symm),
            hw2s l0.key (hAcc1 ▸ hAcc0 ▸ (hNeL ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).symm)]
      have hPre : s0 l0.key = sMid l0.key := hw0s l0.key (hAcc0 ▸ hNeMA ⟨0, by decide⟩)
      rw [hPost, hs1]; exact hExact768 l0 im0 s0 (hPre ▸ hAcc0 ▸ (hMidL ⟨0, by decide⟩).1) (hPre ▸ hAcc0 ▸ (hMidL ⟨0, by decide⟩).2) hb1 hw1
    · rw [hAcc1, hImg1]
      have hPost : s8 l1.key = s2 l1.key := by
        rw [hw8s l1.key (hAcc7 ▸ hAcc1 ▸ (hNeL ⟨7, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw7s l1.key (hAcc6 ▸ hAcc1 ▸ (hNeL ⟨6, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw6s l1.key (hAcc5 ▸ hAcc1 ▸ (hNeL ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw5s l1.key (hAcc4 ▸ hAcc1 ▸ (hNeL ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw4s l1.key (hAcc3 ▸ hAcc1 ▸ (hNeL ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).symm),
            hw3s l1.key (hAcc2 ▸ hAcc1 ▸ (hNeL ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).symm)]
      have hPre : s1 l1.key = sMid l1.key := by
        rw [hw1s l1.key (hAcc0 ▸ hAcc1 ▸ (hNeL ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).symm), hw0s l1.key (hAcc1 ▸ hNeMA ⟨1, by decide⟩)]
      rw [hPost, hs2]; exact hExact768 l1 im1 s1 (hPre ▸ hAcc1 ▸ (hMidL ⟨1, by decide⟩).1) (hPre ▸ hAcc1 ▸ (hMidL ⟨1, by decide⟩).2) hb2 hw2
    · rw [hAcc2, hImg2]
      have hPost : s8 l2.key = s3 l2.key := by
        rw [hw8s l2.key (hAcc7 ▸ hAcc2 ▸ (hNeL ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw7s l2.key (hAcc6 ▸ hAcc2 ▸ (hNeL ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw6s l2.key (hAcc5 ▸ hAcc2 ▸ (hNeL ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw5s l2.key (hAcc4 ▸ hAcc2 ▸ (hNeL ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw4s l2.key (hAcc3 ▸ hAcc2 ▸ (hNeL ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).symm)]
      have hPre : s2 l2.key = sMid l2.key := by
        rw [hw2s l2.key (hAcc1 ▸ hAcc2 ▸ (hNeL ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)).symm),
            hw1s l2.key (hAcc0 ▸ hAcc2 ▸ (hNeL ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)).symm), hw0s l2.key (hAcc2 ▸ hNeMA ⟨2, by decide⟩)]
      rw [hPost, hs3]; exact hExact768 l2 im2 s2 (hPre ▸ hAcc2 ▸ (hMidL ⟨2, by decide⟩).1) (hPre ▸ hAcc2 ▸ (hMidL ⟨2, by decide⟩).2) hb3 hw3
    · rw [hAcc3, hImg3]
      have hPost : s8 l3.key = s4 l3.key := by
        rw [hw8s l3.key (hAcc7 ▸ hAcc3 ▸ (hNeL ⟨7, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw7s l3.key (hAcc6 ▸ hAcc3 ▸ (hNeL ⟨6, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw6s l3.key (hAcc5 ▸ hAcc3 ▸ (hNeL ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw5s l3.key (hAcc4 ▸ hAcc3 ▸ (hNeL ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)).symm)]
      have hPre : s3 l3.key = sMid l3.key := by
        rw [hw3s l3.key (hAcc2 ▸ hAcc3 ▸ (hNeL ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw2s l3.key (hAcc1 ▸ hAcc3 ▸ (hNeL ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)).symm),
            hw1s l3.key (hAcc0 ▸ hAcc3 ▸ (hNeL ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)).symm), hw0s l3.key (hAcc3 ▸ hNeMA ⟨3, by decide⟩)]
      rw [hPost, hs4]; exact hExact768 l3 im3 s3 (hPre ▸ hAcc3 ▸ (hMidL ⟨3, by decide⟩).1) (hPre ▸ hAcc3 ▸ (hMidL ⟨3, by decide⟩).2) hb4 hw4
    · rw [hAcc4, hImg4]
      have hPost : s8 l4.key = s5 l4.key := by
        rw [hw8s l4.key (hAcc7 ▸ hAcc4 ▸ (hNeL ⟨7, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw7s l4.key (hAcc6 ▸ hAcc4 ▸ (hNeL ⟨6, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw6s l4.key (hAcc5 ▸ hAcc4 ▸ (hNeL ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide)).symm)]
      have hPre : s4 l4.key = sMid l4.key := by
        rw [hw4s l4.key (hAcc3 ▸ hAcc4 ▸ (hNeL ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw3s l4.key (hAcc2 ▸ hAcc4 ▸ (hNeL ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw2s l4.key (hAcc1 ▸ hAcc4 ▸ (hNeL ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)).symm),
            hw1s l4.key (hAcc0 ▸ hAcc4 ▸ (hNeL ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)).symm), hw0s l4.key (hAcc4 ▸ hNeMA ⟨4, by decide⟩)]
      rw [hPost, hs5]; exact hExact768 l4 im4 s4 (hPre ▸ hAcc4 ▸ (hMidL ⟨4, by decide⟩).1) (hPre ▸ hAcc4 ▸ (hMidL ⟨4, by decide⟩).2) hb5 hw5
    · rw [hAcc5, hImg5]
      have hPost : s8 l5.key = s6 l5.key := by
        rw [hw8s l5.key (hAcc7 ▸ hAcc5 ▸ (hNeL ⟨7, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw7s l5.key (hAcc6 ▸ hAcc5 ▸ (hNeL ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide)).symm)]
      have hPre : s5 l5.key = sMid l5.key := by
        rw [hw5s l5.key (hAcc4 ▸ hAcc5 ▸ (hNeL ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw4s l5.key (hAcc3 ▸ hAcc5 ▸ (hNeL ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw3s l5.key (hAcc2 ▸ hAcc5 ▸ (hNeL ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw2s l5.key (hAcc1 ▸ hAcc5 ▸ (hNeL ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)).symm),
            hw1s l5.key (hAcc0 ▸ hAcc5 ▸ (hNeL ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)).symm), hw0s l5.key (hAcc5 ▸ hNeMA ⟨5, by decide⟩)]
      rw [hPost, hs6]; exact hExact768 l5 im5 s5 (hPre ▸ hAcc5 ▸ (hMidL ⟨5, by decide⟩).1) (hPre ▸ hAcc5 ▸ (hMidL ⟨5, by decide⟩).2) hb6 hw6
    · rw [hAcc6, hImg6]
      have hPost : s8 l6.key = s7 l6.key :=
        hw8s l6.key (hAcc7 ▸ hAcc6 ▸ (hNeL ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)).symm)
      have hPre : s6 l6.key = sMid l6.key := by
        rw [hw6s l6.key (hAcc5 ▸ hAcc6 ▸ (hNeL ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw5s l6.key (hAcc4 ▸ hAcc6 ▸ (hNeL ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw4s l6.key (hAcc3 ▸ hAcc6 ▸ (hNeL ⟨3, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw3s l6.key (hAcc2 ▸ hAcc6 ▸ (hNeL ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw2s l6.key (hAcc1 ▸ hAcc6 ▸ (hNeL ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)).symm),
            hw1s l6.key (hAcc0 ▸ hAcc6 ▸ (hNeL ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)).symm), hw0s l6.key (hAcc6 ▸ hNeMA ⟨6, by decide⟩)]
      rw [hPost, hs7]; exact hExact768 l6 im6 s6 (hPre ▸ hAcc6 ▸ (hMidL ⟨6, by decide⟩).1) (hPre ▸ hAcc6 ▸ (hMidL ⟨6, by decide⟩).2) hb7 hw7
    · rw [hAcc7, hImg7]
      have hPre : s7 l7.key = sMid l7.key := by
        rw [hw7s l7.key (hAcc6 ▸ hAcc7 ▸ (hNeL ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw6s l7.key (hAcc5 ▸ hAcc7 ▸ (hNeL ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw5s l7.key (hAcc4 ▸ hAcc7 ▸ (hNeL ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw4s l7.key (hAcc3 ▸ hAcc7 ▸ (hNeL ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw3s l7.key (hAcc2 ▸ hAcc7 ▸ (hNeL ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw2s l7.key (hAcc1 ▸ hAcc7 ▸ (hNeL ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)).symm),
            hw1s l7.key (hAcc0 ▸ hAcc7 ▸ (hNeL ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)).symm), hw0s l7.key (hAcc7 ▸ hNeMA ⟨7, by decide⟩)]
      rw [hs8]; exact hExact768 l7 im7 s7 (hPre ▸ hAcc7 ▸ (hMidL ⟨7, by decide⟩).1) (hPre ▸ hAcc7 ▸ (hMidL ⟨7, by decide⟩).2) hb8 hw8
  have hFinalOther : ∀ k, k ≠ master → (∀ i : Fin 8, k ≠ (laneAcc i).key) → s8 k = sMid k := by
    intro k hNeM hNeLs
    rw [hw8s k (hAcc7 ▸ hNeLs ⟨7, by decide⟩), hw7s k (hAcc6 ▸ hNeLs ⟨6, by decide⟩),
        hw6s k (hAcc5 ▸ hNeLs ⟨5, by decide⟩), hw5s k (hAcc4 ▸ hNeLs ⟨4, by decide⟩),
        hw4s k (hAcc3 ▸ hNeLs ⟨3, by decide⟩), hw3s k (hAcc2 ▸ hNeLs ⟨2, by decide⟩),
        hw2s k (hAcc1 ▸ hNeLs ⟨1, by decide⟩), hw1s k (hAcc0 ▸ hNeLs ⟨0, by decide⟩),
        hw0s k (hA0Key ▸ hNeM)]
  exact ⟨hFinalMaster, hFinalLane, hFinalOther⟩

/-- **Handler 1a (Initial `AS8I` `initialize`, SPL & native)**: establishes `PoolTreeStateInv` from
`PreInitClean` with empty `laneLeaves := fun _ => []`, `events := []`, `snapshots := []`! -/
theorem initialize_establishes_tree_inv_row
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (builders : SystemBuilders12)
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
    (hInitCopy : InitializeCreatedCopyFaithful pool u s v w accounts data rent r0 r1 log root.pre)
    (hMasterKey : ∃ a0, Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = master)
    (hPreClean : PreInitClean pool masterBytes root.pre) :
    ∃ laneKeys : Fin 8 → solana_pubkey.Pubkey,
      (∀ i : Fin 8, ∃ ai, Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok ai ∧
        ai.key = laneKeys i) ∧
      PoolTreeStateInv pool master masterBytes laneKeys (fun _ => []) [] [] root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := initialize_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  obtain ⟨plan, created, masterImg, images, cpiLog, writeLog, hUniq, ⟨a0', _, hA0', hExpKey, _⟩, _,
    hMNz, hM2, hLIR, hOutSplit, hCpiPool, hWFull⟩ :=
    init_trace_extract pool eqRow accounts data rent r0 r1 log hSrc hPoolCpi
  obtain ⟨a0'', hA0'', hA0Master⟩ := hMasterKey
  have hA0Same : a0' = a0'' := Result.ok_injective (hA0'.symm.trans hA0'')
  have hExpMaster : plan.expected_master = master := hExpKey.symm.trans (hA0Same ▸ hA0Master)
  rw [hExpMaster] at hLIR
  obtain ⟨a0, l0, l1, l2, l3, l4, l5, l6, l7, im0, im1, im2, im3, im4, im5, im6, im7,
    hA0, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7,
    hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hLogAll⟩ :=
    initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) cpiLog log hWFull
  have hWLEq : writeLog = [
      Entry.WRITE a0 0#usize 384#usize (Array.to_slice masterImg) (.Ok ()),
      Entry.WRITE l0 0#usize 768#usize (Array.to_slice im0) (.Ok ()),
      Entry.WRITE l1 0#usize 768#usize (Array.to_slice im1) (.Ok ()),
      Entry.WRITE l2 0#usize 768#usize (Array.to_slice im2) (.Ok ()),
      Entry.WRITE l3 0#usize 768#usize (Array.to_slice im3) (.Ok ()),
      Entry.WRITE l4 0#usize 768#usize (Array.to_slice im4) (.Ok ()),
      Entry.WRITE l5 0#usize 768#usize (Array.to_slice im5) (.Ok ()),
      Entry.WRITE l6 0#usize 768#usize (Array.to_slice im6) (.Ok ()),
      Entry.WRITE l7 0#usize 768#usize (Array.to_slice im7) (.Ok ())] :=
    List.append_cancel_left (hOutSplit.symm.trans hLogAll)
  have hA0Key : a0.key = master := by
    have := Result.ok_injective (hA0.symm.trans hA0'')
    rw [this]; exact hA0Master
  let laneAcc : Fin 8 → solana_account_info.AccountInfo := fun ⟨idx, _⟩ =>
    match idx with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5 | 6 => l6 | _ => l7
  let laneImg : Fin 8 → Array U8 768#usize := fun ⟨idx, _⟩ =>
    match idx with | 0 => im0 | 1 => im1 | 2 => im2 | 3 => im3 | 4 => im4 | 5 => im5 | 6 => im6 | _ => im7
  let laneKeys : Fin 8 → solana_pubkey.Pubkey := fun i => (laneAcc i).key
  have hLaneIdx : ∀ i : Fin 8, Slice.index_usize accounts (Usize.ofNatCore (1 + i.val) (by scalar_tac)) = .ok (laneAcc i) := by
    intro ⟨idx, hIdx⟩; interval_cases idx <;> assumption
  have hImgIdx : ∀ i : Fin 8, Slice.index_usize (alloc.vec.Vec.deref images) (Usize.ofNatCore i.val (by scalar_tac)) = .ok (laneImg i) := by
    intro ⟨idx, hIdx⟩; interval_cases idx <;> assumption
  have hDistinctLanes : ∀ i j : Fin 8, laneKeys i = laneKeys j → i = j := by
    intro i j hEq; by_contra hNe
    have hIdxNe : Usize.ofNatCore (1 + i.val) (by scalar_tac) ≠ Usize.ofNatCore (1 + j.val) (by scalar_tac) := by
      intro hU; have := congrArg UScalar.val hU; simp at this; exact hNe (Fin.ext (by omega))
    exact require_unique_accounts_ne eqRow accounts hUniq _ _ (by simp; omega) (by simp; omega)
      (laneAcc i) (laneAcc j) (hLaneIdx i) (hLaneIdx j) hIdxNe hEq
  have hDistinctMaster : ∀ i : Fin 8, laneKeys i ≠ master := by
    intro i hEq
    have hIdxNe : Usize.ofNatCore (1 + i.val) (by scalar_tac) ≠ 0#usize := by
      intro hU; have := congrArg UScalar.val hU; simp at this
    exact require_unique_accounts_ne eqRow accounts hUniq _ _ (by simp; omega) (by decide)
      (laneAcc i) a0 (hLaneIdx i) hA0 hIdxNe (hEq.trans hA0Key.symm)
  have hZc : ZeroAssignCpiLog pool u s v w root.pre cpiLog := by
    rw [hOutSplit] at hZ; exact zeroAssignCpiLog_prefix hZ
  have hOkc : ∀ e ∈ cpiLog, EntryCpiOk e := fun e he => hOk e (by rw [hOutSplit]; exact List.mem_append_left _ he)
  -- Pre-write state `sMid = fold u s v w root.pre cpiLog`
  have hWriteEntries : ∀ e ∈ writeLog, ∃ acc st sp sl res, e = .WRITE acc st sp sl res := by
    rw [hWLEq]; intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
  have hInitMid := hInitCopy hSrc cpiLog writeLog hOutSplit
    (fun e he => let ⟨c, hc, _⟩ := hCpiPool e he; ⟨c, hc⟩) hWriteEntries
  obtain ⟨sMid, hsMid⟩ : ∃ sMid, sMid = fold u s v w root.pre cpiLog := ⟨_, rfl⟩
  have hMidM : (sMid master).copied_owner = pool ∧ (sMid master).copied_data.deref.val.length = 384 := by
    rw [hsMid, ← hA0Key]; exact hInitMid.1 a0 hA0
  have hMidL : ∀ i : Fin 8, (sMid (laneKeys i)).copied_owner = pool ∧ (sMid (laneKeys i)).copied_data.deref.val.length = 768 :=
    fun i => by rw [hsMid]; exact hInitMid.2 i (laneAcc i) (hLaneIdx i)
  -- `sMid` preserves `PreInitClean` across foreign CPIs `cpiLog`
  have hMidClean : PreInitClean pool masterBytes sMid := by
    have hUnwr : ∀ k,
        ((root.pre k).copied_owner = pool →
          (sMid k).copied_owner = pool ∧ (sMid k).copied_data = (root.pre k).copied_data) ∧
        ((root.pre k).copied_owner ≠ pool →
          (sMid k).copied_owner = pool →
          ∀ x ∈ (sMid k).copied_data.deref.val, x = 0#u8) := by
      intro k
      rw [hsMid]
      exact fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame root.pre cpiLog k hZc hOkc
        (fun e he => by obtain ⟨c, rfl, hNe⟩ := hCpiPool e he; exact hNe)
    refine ⟨?_, ?_⟩
    · intro k ck hCk
      by_cases hBO : (root.pre k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO; exact hPreClean.1 k ck ⟨hBO, hD ▸ hCk.2.1, hCk.2.2⟩
      · obtain ⟨x, hxM, hxN⟩ := decode_checkpoint_nonzero _ ck hCk.2.1
        exact hxN ((hUnwr k).2 hBO hCk.1 x hxM)
    · intro k hAO hAHdr
      by_cases hBO : (root.pre k).copied_owner = pool
      · obtain ⟨_, hD⟩ := (hUnwr k).1 hBO; exact hPreClean.2 k hBO (hD ▸ hAHdr)
      · obtain ⟨x, hxM, hxN⟩ := hasMasterLaneHeader_nonzero masterBytes _ hAHdr
        exact hxN ((hUnwr k).2 hBO hAO x hxM)
  -- Track the 9 sequential writes from `sMid` to `sFinal` using opaque free variables (O(1) kernel check!)
  have hSub384 : (384#usize).val - (0#usize).val = (Array.to_slice masterImg).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hSub768 : ∀ (im : Array U8 768#usize), (768#usize).val - (0#usize).val = (Array.to_slice im).val.length := fun im => by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hWB : WriteLogInBounds u s v w sMid writeLog := by
    rw [hOutSplit] at hBounds
    rw [hsMid]
    exact (writeLogInBounds_append u s v w root.pre cpiLog writeLog).mp hBounds |>.2
  rw [hWLEq] at hWB
  rcases hWB with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = w a0 0#usize 384#usize (Array.to_slice masterImg) sMid := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = w l0 0#usize 768#usize (Array.to_slice im0) s0 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = w l1 0#usize 768#usize (Array.to_slice im1) s1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = w l2 0#usize 768#usize (Array.to_slice im2) s2 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = w l3 0#usize 768#usize (Array.to_slice im3) s3 := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = w l4 0#usize 768#usize (Array.to_slice im4) s4 := ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = w l5 0#usize 768#usize (Array.to_slice im5) s5 := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = w l6 0#usize 768#usize (Array.to_slice im6) s6 := ⟨_, rfl⟩
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = w l7 0#usize 768#usize (Array.to_slice im7) s7 := ⟨_, rfl⟩
  simp only [fold, List.foldl, effect] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs0] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs1] at hb2 hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs2] at hb3 hb4 hb5 hb6 hb7 hb8
  rw [← hs3] at hb4 hb5 hb6 hb7 hb8
  rw [← hs4] at hb5 hb6 hb7 hb8
  rw [← hs5] at hb6 hb7 hb8
  rw [← hs6] at hb7 hb8
  rw [← hs7] at hb8
  have hFoldFinal : fold u s v w root.pre log = s8 := by
    rw [hOutSplit, fold_append, hWLEq, ← hsMid]
    simp only [fold, List.foldl, effect, ← hs0, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7, ← hs8]
  obtain ⟨hFinalMaster, hFinalLane, hFinalOther⟩ :=
    nine_writes_final_state pool master w writeData a0 l0 l1 l2 l3 l4 l5 l6 l7
      masterImg im0 im1 im2 im3 im4 im5 im6 im7 sMid hA0Key laneAcc laneImg
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hDistinctLanes hDistinctMaster hMidM hMidL
      s0 s1 s2 s3 s4 s5 s6 s7 s8 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
      hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8
  have hGenAll := genesis_lane_images_extract master plan.lane_bumps images hLIR
  have hLaneDecEmpty : ∀ i : Fin 8, ∃ lane : Lane12,
      lane.master = masterBytes ∧ lane.lane_id = UScalar.ofNatCore i.val (by have := i.isLt; change i.val < 2 ^ 8; omega) ∧
      IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree lane.tree) [] ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice (laneImg i)) EmptyTable = .ok (.Ok lane) ∧
      laneImg i = laneBytes3 masterBytes (UScalar.ofNatCore i.val (by have := i.isLt; change i.val < 2 ^ 8; omega)) lane.bump lane.tree ∧
      masterBytes.val ≠ List.replicate 32 (0#u8) ∧
      (UScalar.ofNatCore i.val (by have := i.isLt; change i.val < 2 ^ 8; omega) : U8).val < 8 := by
    intro i
    obtain ⟨img', bmp, hIdx', hGenBox⟩ := hGenAll i
    have hSameImg : img' = laneImg i := Result.ok_injective (hIdx'.symm.trans (hImgIdx i))
    subst hSameImg
    obtain ⟨lane, _, hM, hLid, hV, hDec, hImgBytes, hMNz', hLidLt'⟩ :=
      genesis_lane_image_decodes_empty master masterBytes hMasterBytes _ bmp (laneImg i) hGenBox
    exact ⟨lane, hM, hLid, hV, hDec, by rw [← hM, ← hLid]; exact hImgBytes, hM ▸ hMNz', hLid ▸ hLidLt'⟩
  have hMImgLen : (Array.to_slice masterImg).val.length = 384 := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  refine ⟨laneKeys, fun i => ⟨laneAcc i, hLaneIdx i, rfl⟩,
    poolTreeStateInv_of_data_owner_eq (s1 := s8) ?_ (fun k => by rw [← hFoldFinal]; exact hEp k)⟩
  refine {
    masterPresent := ⟨hFinalMaster.1, hFinalMaster.2 ▸ hMNz⟩
    masterLen := by rw [hFinalMaster.2]; exact hMImgLen
    lanesDistinct := ⟨hDistinctLanes, hDistinctMaster⟩
    lanesValid := fun i => by
      obtain ⟨lane, hM, hLid, hV, hDec, hImgBytes, hMNz', hLidLt'⟩ := hLaneDecEmpty i
      obtain ⟨hLO, hLD⟩ := hFinalLane i
      exact ⟨lane, ⟨hLO, hLD ▸ hDec, hM, hLid, by rw [hLD, hImgBytes], hMNz', hLidLt'⟩, hV⟩
    noOtherMasterLanes := by
      intro k hAO hAHdr
      by_cases hEx : ∃ i : Fin 8, k = laneKeys i
      · exact hEx
      · push_neg at hEx
        by_cases hkM : k = master
        · subst hkM; rw [hFinalMaster.2] at hAHdr
          have h2 := hAHdr.2.1; rw [hM2] at h2; simp at h2
        · rw [hFinalOther k hkM hEx] at hAO hAHdr
          exact False.elim (hMidClean.2 k hAO hAHdr)
    leavesFromEvents := fun _ _ hx => nomatch hx
    eventsCanonical := fun _ he => nomatch he
    snapshotsValid := fun _ hs => nomatch hs
    checkpointsBacked := by
      intro k ck hCk
      by_cases hEx : ∃ i : Fin 8, k = laneKeys i
      · obtain ⟨i, rfl⟩ := hEx
        obtain ⟨_, hLD⟩ := hFinalLane i
        obtain ⟨_, _, _, _, hDecL, _, _, _⟩ := hLaneDecEmpty i
        have hLen768 := decode_lane_len_768 _ EmptyTable _ hDecL
        have hLen192 := decode_checkpoint_len_192 _ ck (hLD ▸ hCk.2.1)
        omega
      · push_neg at hEx
        by_cases hkM : k = master
        · subst hkM
          have hLen192 := decode_checkpoint_len_192 _ ck (hFinalMaster.2 ▸ hCk.2.1)
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at hLen192
        · have hSame := hFinalOther k hkM hEx
          exact False.elim (hMidClean.1 k ck ⟨hSame ▸ hCk.1, hSame ▸ hCk.2.1, hCk.2.2⟩)
  }

/-- **Handler 1b (Later `AS8I` `initialize`, SPL & native)**: preserves `PoolTreeStateInv` UNCHANGED!
Zero PDA-uniqueness axiom: `plan_fresh_program_pda` rejects `master` and all `laneKeys i` since they
are `PoolNonzeroAccount`, and for `expM ≠ master`, adopted `SdkTypeModels.poolPubkeyBytes` guarantees
`expBytes ≠ masterBytes`! -/
theorem initialize_later_preserves_tree_inv_row
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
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
    (hEntryOwner : EntryOwner8 accounts root.pre)
    (hEntryData : AspisContracts.EntryData cellBytes accounts root)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := initialize_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  obtain ⟨plan, created, masterImg, images, cpiLog, writeLog, _,
    ⟨a0', prep0, hA0', hA0Key, hFresh0⟩, hFreshLanes, hMNz, hM2, hLIR, hOutSplit, hCpiPool, hWFull⟩ :=
    init_trace_extract pool eqRow accounts data rent r0 r1 log hSrc hPoolCpi
  obtain ⟨a0, l0, l1, l2, l3, l4, l5, l6, l7, im0, im1, im2, im3, im4, im5, im6, im7,
    hA0, hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7,
    hI0, hI1, hI2, hI3, hI4, hI5, hI6, hI7,
    hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hLogAll⟩ :=
    initializeWrites_exact_entries accounts created masterImg (alloc.vec.Vec.deref images) cpiLog log hWFull
  have hWLEq : writeLog = [
      Entry.WRITE a0 0#usize 384#usize (Array.to_slice masterImg) (.Ok ()),
      Entry.WRITE l0 0#usize 768#usize (Array.to_slice im0) (.Ok ()),
      Entry.WRITE l1 0#usize 768#usize (Array.to_slice im1) (.Ok ()),
      Entry.WRITE l2 0#usize 768#usize (Array.to_slice im2) (.Ok ()),
      Entry.WRITE l3 0#usize 768#usize (Array.to_slice im3) (.Ok ()),
      Entry.WRITE l4 0#usize 768#usize (Array.to_slice im4) (.Ok ()),
      Entry.WRITE l5 0#usize 768#usize (Array.to_slice im5) (.Ok ()),
      Entry.WRITE l6 0#usize 768#usize (Array.to_slice im6) (.Ok ()),
      Entry.WRITE l7 0#usize 768#usize (Array.to_slice im7) (.Ok ())] :=
    List.append_cancel_left (hOutSplit.symm.trans hLogAll)
  have hZc : ZeroAssignCpiLog pool u s v w root.pre cpiLog := by
    rw [hOutSplit] at hZ; exact zeroAssignCpiLog_prefix hZ
  have hOkc : ∀ e ∈ cpiLog, EntryCpiOk e := fun e he => hOk e (by rw [hOutSplit]; exact List.mem_append_left _ he)
  let sMid := fold u s v w root.pre cpiLog
  have hInvMid : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots sMid :=
    foreign_cpis_preserve_tree_inv_row pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow writeFrame cpiLog root.pre hZc hOkc hCpiPool hInv
  have hA0Same : a0 = a0' := Result.ok_injective (hA0.symm.trans hA0')
  subst hA0Same
  have hNotMaster0 : a0.key ≠ master := fun he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool a0
      (hEntryOwner 0#usize a0 hA0) (hEntryData 0#usize a0 hA0) plan.expected_master _ prep0 hFresh0
      (he ▸ hInv.masterPresent)
  have hExpNeMaster : plan.expected_master ≠ master := hA0Key ▸ hNotMaster0
  obtain ⟨expBytes, hExpBytesOk⟩ : ∃ eb, solana_pubkey.Pubkey.to_bytes plan.expected_master = .ok eb := by
    obtain ⟨_, _, _, hBox0⟩ := (genesis_lane_images_extract plan.expected_master plan.lane_bumps images hLIR) ⟨0, by decide⟩
    unfold pair_forest.genesis_lane_image_box_v1 at hBox0
    obtain ⟨ls, hLs, _⟩ := bind_ok_inv _ _ _ hBox0
    unfold pair_forest.genesis_lane_state at hLs
    obtain ⟨eb, heb, _⟩ := bind_ok_inv _ _ _ hLs
    exact ⟨eb, heb⟩
  have hExpBytesNe : expBytes ≠ masterBytes := by
    intro hSame
    have hNew1 := bytesRow.1 plan.expected_master expBytes hExpBytesOk
    have hNew2 := bytesRow.1 master masterBytes hMasterBytes
    rw [hSame] at hNew1
    exact hExpNeMaster (Result.ok_injective (hNew1.symm.trans hNew2))
  have hNotLane0 : ∀ i : Fin 8, a0.key ≠ laneKeys i := fun i he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool a0
      (hEntryOwner 0#usize a0 hA0) (hEntryData 0#usize a0 hA0) plan.expected_master _ prep0 hFresh0
      (he ▸ poolTreeStateInv_lane_nonzero hInv i)
  have hFreshNotTarget : ∀ (j : Fin 8) (aj : solana_account_info.AccountInfo),
      Slice.index_usize accounts (Usize.ofNatCore (1 + j.val) (by scalar_tac)) = .ok aj →
      aj.key ≠ master ∧ ∀ i : Fin 8, aj.key ≠ laneKeys i := by
    intro j aj hAj
    obtain ⟨aj', expL, prepL, hAj', hFr⟩ := hFreshLanes j
    have hSame : aj = aj' := Result.ok_injective (hAj.symm.trans hAj')
    subst hSame
    exact ⟨fun he => fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aj
        (hEntryOwner _ aj hAj) (hEntryData _ aj hAj) expL 768#usize prepL hFr (he ▸ hInv.masterPresent),
      fun i he => fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aj
        (hEntryOwner _ aj hAj) (hEntryData _ aj hAj) expL 768#usize prepL hFr (he ▸ poolTreeStateInv_lane_nonzero hInv i)⟩
  have hGenAll := genesis_lane_images_extract plan.expected_master plan.lane_bumps images hLIR
  have hGenOtherMaster : ∀ (j : Fin 8) (im : Array U8 768#usize),
      Slice.index_usize (alloc.vec.Vec.deref images) (Usize.ofNatCore j.val (by scalar_tac)) = .ok im →
      ¬ HasMasterLaneHeader masterBytes (Array.to_slice im) := by
    intro j im hIm
    obtain ⟨im', bmp, hIm', hBox⟩ := hGenAll j
    have hSame : im = im' := Result.ok_injective (hIm.symm.trans hIm')
    subst hSame
    obtain ⟨lane', _, hM', _, _, _, hImgBytes, _, _⟩ :=
      genesis_lane_image_decodes_empty plan.expected_master expBytes hExpBytesOk _ bmp im hBox
    rw [hImgBytes, hM']
    exact not_hasMasterLaneHeader_of_laneBytes3_ne masterBytes expBytes lane'.lane_id lane'.bump lane'.tree hExpBytesNe
  have hWritePres : ∀ (acc : solana_account_info.AccountInfo) (sp : Usize) (sl : Slice U8)
      (st : PhysicalAccountState),
      acc.key ≠ master → (∀ i : Fin 8, acc.key ≠ laneKeys i) →
      sp.val ≤ (st acc.key).copied_data.deref.val.length →
      sl.val.length = sp.val →
      account_write.write_account_data_v1 acc 0#usize sp sl = .ok (.Ok ()) →
      ((sp = 384#usize ∧ sl.val[2]? = some 77#u8) ∨
       (sp = 768#usize ∧ ¬ HasMasterLaneHeader masterBytes sl)) →
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st →
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots (w acc 0#usize sp sl st) := by
    intro acc sp sl st hNeM hNeL hInB hSlLen hWrOk hKind hI
    have hSub : sp.val - (0#usize).val = sl.val.length := by simpa using hSlLen.symm
    have hwd := writeData acc 0#usize sp sl st (Nat.zero_le _) hSub hInB hWrOk
    refine {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hI.masterPresent
      masterLen := by rw [hwd.2.2.2 master (Ne.symm hNeM)]; exact hI.masterLen
      lanesDistinct := hI.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hI.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwd.2.2.2 (laneKeys i) (Ne.symm (hNeL i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = acc.key
        · subst hk
          rcases hKind with ⟨rfl, hByte2⟩ | ⟨rfl, hNotHdr⟩
          · exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes acc 384#usize sl st hSlLen.symm hInB hWrOk
              ⟨77#u8, hByte2, by decide⟩ hAHdr)
          · have hExact := write_zero_exact_slice_of_len w writeData acc 768#usize sl st hSlLen.symm hInB hWrOk
              (hAHdr.1.trans (by simpa using hSlLen.symm))
            rw [hExact] at hAHdr; exact False.elim (hNotHdr hAHdr)
        · rw [hwd.2.2.2 k hk] at hAO hAHdr
          exact hI.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hI.leavesFromEvents
      eventsCanonical := hI.eventsCanonical
      snapshotsValid := hI.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = acc.key
        · subst hk
          have hLen192 := decode_checkpoint_len_192 _ ck hCk.2.1
          have hPostLen : (w acc 0#usize sp sl st acc.key).copied_data.deref.val.length ≥ sp.val := by
            rw [hwd.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
          rcases hKind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp at hPostLen; omega)
        · have hSame := hwd.2.2.2 k hk
          exact hI.checkpointsBacked k ck ⟨hSame ▸ hCk.1, hSame ▸ hCk.2.1, hCk.2.2⟩
    }
  have hWB : WriteLogInBounds u s v w sMid writeLog := by
    rw [hOutSplit] at hBounds
    exact (writeLogInBounds_append u s v w root.pre cpiLog writeLog).mp hBounds |>.2
  have hFoldInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
      (fold u s v w sMid writeLog) := by
    rw [hWLEq] at hWB ⊢
    rcases hWB with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩
    simp only [fold, List.foldl, effect] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 ⊢
    have hL384 : (Array.to_slice masterImg).val.length = (384#usize).val := by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    have hL768 : ∀ (im : Array U8 768#usize), (Array.to_slice im).val.length = (768#usize).val := fun im => by
      simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
    have hS0 := hWritePres a0 384#usize (Array.to_slice masterImg) sMid hNotMaster0 hNotLane0 hb0 hL384 hw0 (Or.inl ⟨rfl, hM2⟩) hInvMid
    have hS1 := hWritePres l0 768#usize (Array.to_slice im0) _ (hFreshNotTarget ⟨0, by decide⟩ l0 hL0).1
      (hFreshNotTarget ⟨0, by decide⟩ l0 hL0).2 hb1 (hL768 im0) hw1 (Or.inr ⟨rfl, hGenOtherMaster ⟨0, by decide⟩ im0 hI0⟩) hS0
    have hS2 := hWritePres l1 768#usize (Array.to_slice im1) _ (hFreshNotTarget ⟨1, by decide⟩ l1 hL1).1
      (hFreshNotTarget ⟨1, by decide⟩ l1 hL1).2 hb2 (hL768 im1) hw2 (Or.inr ⟨rfl, hGenOtherMaster ⟨1, by decide⟩ im1 hI1⟩) hS1
    have hS3 := hWritePres l2 768#usize (Array.to_slice im2) _ (hFreshNotTarget ⟨2, by decide⟩ l2 hL2).1
      (hFreshNotTarget ⟨2, by decide⟩ l2 hL2).2 hb3 (hL768 im2) hw3 (Or.inr ⟨rfl, hGenOtherMaster ⟨2, by decide⟩ im2 hI2⟩) hS2
    have hS4 := hWritePres l3 768#usize (Array.to_slice im3) _ (hFreshNotTarget ⟨3, by decide⟩ l3 hL3).1
      (hFreshNotTarget ⟨3, by decide⟩ l3 hL3).2 hb4 (hL768 im3) hw4 (Or.inr ⟨rfl, hGenOtherMaster ⟨3, by decide⟩ im3 hI3⟩) hS3
    have hS5 := hWritePres l4 768#usize (Array.to_slice im4) _ (hFreshNotTarget ⟨4, by decide⟩ l4 hL4).1
      (hFreshNotTarget ⟨4, by decide⟩ l4 hL4).2 hb5 (hL768 im4) hw5 (Or.inr ⟨rfl, hGenOtherMaster ⟨4, by decide⟩ im4 hI4⟩) hS4
    have hS6 := hWritePres l5 768#usize (Array.to_slice im5) _ (hFreshNotTarget ⟨5, by decide⟩ l5 hL5).1
      (hFreshNotTarget ⟨5, by decide⟩ l5 hL5).2 hb6 (hL768 im5) hw6 (Or.inr ⟨rfl, hGenOtherMaster ⟨5, by decide⟩ im5 hI5⟩) hS5
    have hS7 := hWritePres l6 768#usize (Array.to_slice im6) _ (hFreshNotTarget ⟨6, by decide⟩ l6 hL6).1
      (hFreshNotTarget ⟨6, by decide⟩ l6 hL6).2 hb7 (hL768 im6) hw7 (Or.inr ⟨rfl, hGenOtherMaster ⟨6, by decide⟩ im6 hI6⟩) hS6
    exact hWritePres l7 768#usize (Array.to_slice im7) _ (hFreshNotTarget ⟨7, by decide⟩ l7 hL7).1
      (hFreshNotTarget ⟨7, by decide⟩ l7 hL7).2 hb8 (hL768 im7) hw8 (Or.inr ⟨rfl, hGenOtherMaster ⟨7, by decide⟩ im7 hI7⟩) hS7
  have hFoldSplit : fold u s v w root.pre log = fold u s v w sMid writeLog := by
    rw [hOutSplit]; exact fold_append u s v w root.pre cpiLog writeLog
  exact poolTreeStateInv_of_data_owner_eq hFoldInv (fun k => by simpa only [hFoldSplit] using hEp k)

/-- **Handler 2 (`AS8D` `deposit`, SPL & native)**: advances `PoolTreeStateInv` by appending the
exact deposit pair-leaf `poolCompress commitment poolEmptyLeaf` to the deposit lane (and recording
`InsertedLeafEvent.deposit`) when targeting `master`, or preserves `PoolTreeStateInv` unchanged
when targeting another Pool! -/
theorem deposit_preserves_tree_inv_row_lane
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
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
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.DepositInputsV1) (drv : deposit.DepositRequestV1)
          (a0 : solana_account_info.AccountInfo) (commitment leaf : Digest12) (laneId : U8) (hLt : laneId.val < 8)
          (hComm : aspis_statement.pool_v1.format.pool_v1_note_commitment drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt = .ok commitment)
          (hDepLane : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
            .ok (.Ok (UScalar.ofNatCore laneId.val (by scalar_tac))))
          (hPair : ∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
                        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)),
          pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv) ∧
          Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = master ∧
          ev = .deposit ⟨laneId.val, hLt⟩ drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt commitment leaf hComm hDepLane hPair) ∧
      (∃ a0, Slice.index_usize accounts 0#usize = .ok a0 ∧
        (newEvents.length = 1 ↔ a0.key = master)) ∧
      AspisE2E.LeafProvenance.LaneHistoryStep laneLeaves nextLeaves newEvents ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := deposit_cpis_foreign builders pool token hPoolNeSys hPoolNeTok tokenId
    solana accounts data rent r0 r1 log hSrc
  have hSrc' := hSrc
  unfold depositTrace at hSrc'
  obtain ⟨rLoad, hLoad, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases rLoad with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok inputs =>
  dsimp only at hSrc'
  obtain ⟨aiLa, hAiLa, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨aiPa0, hAiPa0, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨isNat, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨rSel, hSel, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases rSel with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok selected =>
  rcases selected with ⟨mode, tokStart, expCnt⟩; dsimp only at hSrc'
  obtain ⟨rPlan, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases rPlan with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok plan =>
  dsimp only at hSrc'
  obtain ⟨⟨r3, rt1⟩, log1, hPrepT, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  cases r3 with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok prepared =>
  rcases prepared with ⟨wPageIdx, createdLen, updNat⟩; dsimp only at hSrc'
  obtain ⟨r4, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases r4 with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok plan1 =>
  dsimp only at hSrc'
  obtain ⟨⟨r5, rt2⟩, log2, hSettleT, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  cases r5 with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok _ =>
  dsimp only at hSrc'
  obtain ⟨r6, log3, hDW, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc'
  have hR6Ok : r6 = .Ok () := (Prod.mk.inj hEnd).1
  subst hR6Ok; subst hLogEq
  unfold prepare_deposit_writable_page_v1Trace at hPrepT
  unfold settle_deposit_transfer_v1Trace at hSettleT
  obtain ⟨pre, hPrepRun, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hPrepT
  obtain ⟨post, _, hPostEq⟩ := collect_inv _ Entry.pool log1 _ _ _ hSettleT
  simp only [List.nil_append] at hPreEq
  have hMidLog : log2 = (pre ++ post).map Entry.pool := by rw [hPostEq, hPreEq, List.map_append]
  have hWPage : (∀ prep b, mode = .FreshGenesis prep b → wPageIdx = 2#usize) ∧
      (∀ hdr, mode = .ExistingSamePage hdr → wPageIdx = 2#usize) ∧
      (∀ prep pn b, mode = .FreshRollover prep pn b → wPageIdx = 3#usize) := by
    refine ⟨?_, ?_, ?_⟩
    · intro prep b hM
      rw [hM] at hPrepRun
      unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hPrepRun
      cases isNat with
      | true =>
        simp only [↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
    · intro hdr hM
      rw [hM] at hPrepRun
      unfold pair_forest.prepare_deposit_writable_page_v1 pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hPrepRun
      have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
      exact (congrArg Prod.fst hp).symm
    · intro prep pn b hM
      rw [hM] at hPrepRun
      unfold pair_forest.prepare_deposit_writable_page_v1 at hPrepRun
      cases isNat with
      | true =>
        simp only [↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨_, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨⟨rP, _⟩, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        obtain ⟨cfP, _, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
        cases cfP with
        | Break res =>
          obtain ⟨_, hFR, hPrepRun⟩ := bind_ok_inv _ _ _ hPrepRun
          have hOk := (Prod.mk.inj (Result.ok_injective hPrepRun)).1
          rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
        | Continue _ =>
          have hp := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepRun))
          exact (congrArg Prod.fst hp).symm
  -- Peel `depositWrites` into lane write + `rootWrites`
  unfold depositWrites at hDW
  obtain ⟨aiLane, hAiLane, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hMode, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨aiPage, hAiPage, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨rL0, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases rL0 with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok len0 =>
  dsimp only at hDW
  obtain ⟨rL1, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases rL1 with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok len1 =>
  dsimp only at hDW
  obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨laneLen, hLaneLen, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  obtain ⟨bF0, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  cases bF0 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hDW; obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | true =>
  simp only [↓reduceIte] at hDW
  obtain ⟨bF1, hFits1, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  cases bF1 with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hDW; obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | true =>
  simp only [↓reduceIte] at hDW
  obtain ⟨laneSlice, hLaneSlice, hDW⟩ := trace_lift_inv _ _ _ _ hDW
  unfold AspisRefine.Pool.Combined30.write at hDW
  obtain ⟨rLaneWr, hLaneWr, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
  cases rLaneWr with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok _ =>
  dsimp only at hDW
  have hL768 : laneLen = 768#usize := Result.ok_injective (hLaneLen.symm.trans LeafTreeCore.lane_bytes_const_768)
  subst hL768
  have hLSVal : laneSlice = Array.to_slice inputs.next_lane_image := (Result.ok_injective hLaneSlice).symm
  subst hLSVal
  -- Step 1: Extract `deposit_load_extract` & `deposit_page_safe_extract`
  obtain ⟨a0, a1, maBytes, commitment, leaf, laneId, drv, hA0, hA1, hDrv, hToB, hComm, hDepLane, hLidLt,
    hA1Own, hA1Dec, hA1Master, hA1Lid, hCapLt, hLeafEq, hLeafCanon, hPrepApp⟩ :=
    deposit_load_extract eqRow cellBytes carried root pool accounts data hEntryOwner hEntryData inputs hLoad
  unfold pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX at hAiLa hAiLane
  unfold pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX at hAiPa0
  have hAiLaEq : aiLa = a1 := Result.ok_injective (hAiLa.symm.trans hA1)
  have hAiLaneEq : aiLane = a1 := Result.ok_injective (hAiLane.symm.trans hA1)
  subst aiLa; subst aiLane
  obtain ⟨hPageNe, hPageAppendOL, hPagePref1, hPagePref2⟩ :=
    deposit_page_safe_extract eqRow cellBytes carried pool master masterBytes laneKeys laneLeaves events snapshots
      root.pre hInv accounts a1 aiPa0 inputs isNat mode tokStart expCnt wPageIdx
      hEntryOwner hEntryData hAiPa0 hSel hWPage pageIdx pageWrite pageErr aiPage hMode hAiPage
  -- Step 2: Extract `rwLog` and `log3 = log2 ++ (laneWrite :: rwLog)` via `rootWrites` shape!
  have hRWShape : ∃ rwLog, log3 = log2 ++ (Entry.WRITE a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) (.Ok ()) :: rwLog) := by
    cases pageWrite with
    | AppendOne app =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hDW; try dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨r1, _, hDW⟩ := trace_emit_inv _ _ _ _ _ hDW
      cases r1 with | Err _ => dsimp only at hDW; cases (trace_pure_ok_inv _ _ _ _ hDW).1 | Ok _ =>
      dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hDW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | OneRootPrefix pref =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hDW; try dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hDW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
    | TwoRootPrefix pref =>
      unfold rootWrites AspisRefine.Pool.Combined30.write at hDW; try dsimp only at hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, _, hDW⟩ := trace_lift_inv _ _ _ _ hDW
      obtain ⟨_, hLE⟩ := trace_emit_end _ _ _ _ _ hDW
      exact ⟨_, by simpa [List.append_assoc] using hLE⟩
  obtain ⟨rwLog0, hLogSplit0⟩ := hRWShape
  have hCpiF : ∀ e ∈ log2, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    intro e he; rw [hMidLog] at he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact ⟨c, rfl, hPoolCpi c (by rw [hLogSplit0]; exact List.mem_append_left _ (by rw [hMidLog]; exact List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
  have hZ2 : ZeroAssignCpiLog pool u s v w root.pre log2 := by
    rw [hLogSplit0] at hZ; exact zeroAssignCpiLog_prefix hZ
  have hOk2 : ∀ e ∈ log2, EntryCpiOk e := fun e he => hOk e (by rw [hLogSplit0]; exact List.mem_append_left _ he)
  let st2 := fold u s v w root.pre log2
  have hInv2 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st2 :=
    foreign_cpis_preserve_tree_inv_row pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow writeFrame log2 root.pre hZ2 hOk2 hCpiF hInv
  have hPoolStable2 : ∀ k, (root.pre k).copied_owner = pool →
      (st2 k).copied_owner = pool ∧ (st2 k).copied_data = (root.pre k).copied_data := by
    intro k hkO
    exact (fold_preserves_unwritten_pool_key_ofRow pool u s v w ownerRow writeFrame root.pre log2 k hZ2 hOk2
      (fun e he => by obtain ⟨c, rfl, hNe⟩ := hCpiF e he; exact hNe)).1 hkO
  -- Step 3: Case split on `a0.key = master` vs `a0.key ≠ master`!
  rw [hLogSplit0] at hBounds
  obtain ⟨_, hBSuf⟩ := (writeLogInBounds_append u s v w root.pre log2 _).mp hBounds
  obtain ⟨hBLane, hBRW⟩ := hBSuf
  have hLSub : (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hL768Len : (Array.to_slice inputs.next_lane_image).val.length = (768#usize).val := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  let stL := w a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) st2
  have hwdL := writeData a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) st2 (by scalar_tac) hLSub hBLane hLaneWr
  have hwdLs : ∀ k, k ≠ a1.key → stL k = st2 k := fun k hk => hwdL.2.2.2 k hk
  -- `a1` had length 768 at `st2` (Pool-owned `ASL8` at `root.pre`, stable across `log2`!), so `stL a1.key` = `Array.to_slice inputs.next_lane_image`!
  have hA1PreLen : (root.pre a1.key).copied_data.deref.val.length = 768 :=
    decode_lane_len_768 _ EmptyTable inputs.lane hA1Dec
  have hA1St2 := hPoolStable2 a1.key hA1Own
  have hStLA1Data : (stL a1.key).copied_data.deref = Array.to_slice inputs.next_lane_image :=
    write_zero_exact_slice_of_len w writeData a1 768#usize (Array.to_slice inputs.next_lane_image) st2
      hL768Len.symm hBLane hLaneWr
      (by rw [hwdL.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, hA1St2.2, hA1PreLen]; simp)
  have hStLA1Own : (stL a1.key).copied_owner = pool := hwdL.1.trans hA1St2.1
  have hA1NeM : a1.key ≠ master := fun he => by
    rw [he, hInv.masterLen] at hA1PreLen; omega
  have hPageLenStL : ∀ app, pageWrite = .AppendOne app → (stL aiPage.key).copied_data.deref.val.length = 8256 := by
    intro app hA
    obtain ⟨hPO, hPL⟩ := hPageAppendOL app hA
    have hPSt2 := hPoolStable2 aiPage.key hPO
    have hPageNeA1 : aiPage.key ≠ a1.key := fun he => by rw [he, hA1PreLen] at hPL; omega
    rw [hwdLs aiPage.key hPageNeA1, hPSt2.2]; exact hPL
  by_cases hTarget : a0.key = master
  · -- Target Pool `master`!
    subst hTarget
    have hMaBytesEq : maBytes = masterBytes := Result.ok_injective (hToB.symm.trans hMasterBytes)
    subst hMaBytesEq
    obtain ⟨i', hIdEq, hKeyEq, hOldDec', hOldValid'⟩ :=
      poolTreeStateInv_decode_lane_strict_eq hInv a1.key inputs.lane hA1Own hA1Dec hA1Master
    have hIVal : i'.val = laneId.val := by rw [← hIdEq, hA1Lid]
    have hA1IsLane : a1.key = laneKeys i' := hKeyEq
    obtain ⟨laneOld, hOldDec, hOldValid⟩ := hInv.lanesValid i'
    have hLaneSame : inputs.lane = laneOld :=
      core.result.Result.Ok.inj (Result.ok_injective ((hA1IsLane ▸ hA1Dec).symm.trans hOldDec.2.1))
    rw [hLaneSame] at hPrepApp hCapLt hA1Dec hA1Master hA1Lid
    have hOldCanon : ∀ x ∈ laneLeaves i', CanonicalWords11 x := fun x hx => by
      obtain ⟨ev, hev, _, rfl⟩ := hInv.leavesFromEvents i' x hx
      exact hInv.eventsCanonical ev hev
    have hMasterNz : laneOld.master.val ≠ List.replicate 32 (0#u8) :=
      (decode_lane_field_bounds _ EmptyTable laneOld hOldDec.2.1).2.1
    obtain ⟨nextTree, hNextValid, hNextDec, hNextImgEq⟩ :=
      prepare_deposit_append_valid laneOld laneId leaf (laneLeaves i') inputs.append inputs.next_lane_image
        hOldValid hCapLt hOldCanon hLeafCanon hMasterNz hLidLt hPrepApp
    have hIValLt : i'.val < 2 ^ UScalarTy.U8.numBits := by
      have := i'.isLt; change i'.val < 2 ^ 8; omega
    have hLidEqU : laneId = UScalar.ofNatCore i'.val hIValLt := by
      apply UScalar.eq_of_val_eq; exact hIVal.symm
    have hDepLane' : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
        .ok (.Ok (UScalar.ofNatCore i'.val hIValLt)) := by
      rw [← hLidEqU]; exact hDepLane
    let evNew : InsertedLeafEvent :=
      .deposit i' drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt commitment leaf hComm hDepLane' hLeafEq
    let nextLeaves : Fin 8 → List Digest12 := fun i => if i = i' then laneLeaves i' ++ [leaf] else laneLeaves i
    have hInvStL : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs a0.key (Ne.symm hA1NeM)]; exact hInv2.masterPresent
      masterLen := by rw [hwdLs a0.key (Ne.symm hA1NeM)]; exact hInv2.masterLen
      lanesDistinct := hInv2.lanesDistinct
      lanesValid := fun i => by
        by_cases hi : i = i'
        · subst hi
          refine ⟨{ laneOld with lane_id := laneId, tree := nextTree }, ?_, by simp only [nextLeaves, ↓reduceIte]; exact hNextValid⟩
          refine ⟨hA1IsLane ▸ hStLA1Own, ?_, hOldDec.2.2.1, hLidEqU, ?_, hOldDec.2.2.2.2.2.1, hOldDec.2.2.2.2.2.2⟩
          · rw [← hA1IsLane, hStLA1Data]; exact hNextDec
          · rw [← hA1IsLane, hStLA1Data, hNextImgEq, hOldDec.2.2.1, hLidEqU]
        · have hNeKey : laneKeys i ≠ a1.key := fun he => hi (hInv2.lanesDistinct.1 i i' (he.trans hA1IsLane))
          obtain ⟨l, hD, hV⟩ := hInv2.lanesValid i
          exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) hNeKey]; exact hD, by simpa [nextLeaves, hi] using hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a1.key
        · subst hk; exact ⟨i', hA1IsLane⟩
        · rw [hwdLs k hk] at hAO hAHdr
          exact hInv2.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := by
        intro i x hx
        by_cases hi : i = i'
        · subst hi; simp only [nextLeaves, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hOld | rfl
          · obtain ⟨ev, hev, h1, h2⟩ := hInv2.leavesFromEvents i x hOld
            exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
          · exact ⟨evNew, List.mem_cons_self, rfl, rfl⟩
        · simp only [nextLeaves, hi, ↓reduceIte] at hx
          obtain ⟨ev, hev, h1, h2⟩ := hInv2.leavesFromEvents i x hx
          exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      eventsCanonical := by
        intro ev hev; rcases List.mem_cons.mp hev with rfl | hOld
        · exact hLeafCanon
        · exact hInv2.eventsCanonical ev hOld
      snapshotsValid := by
        intro snap hSnap i x hx
        obtain ⟨ev, hev, h1, h2⟩ := hInv2.snapshotsValid snap hSnap i x hx
        exact ⟨ev, List.mem_cons_of_mem _ hev, h1, h2⟩
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a1.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA1Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk
          exact hInv2.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEq, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        aiPage pageWrite len1 (log2 ++ [Entry.WRITE a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) (.Ok ())])
        log3 stL hFits1 hDW ⟨hPageNe, hPageLenStL, hPagePref1, hPagePref2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := by
      have h := hLogEq.symm.trans hLogSplit0
      rw [List.append_assoc] at h
      exact (List.cons.inj (List.append_cancel_left h)).2
    subst hRWLogSame
    have hInvFinal : PoolTreeStateInv pool a0.key maBytes laneKeys nextLeaves (evNew :: events) snapshots
        (fold u s v w root.pre log3) := by
      rw [hLogSplit0, fold_append]
      simpa [fold, List.foldl, effect, st2, stL] using hRWPres hBRW
    have hStep : AspisE2E.LeafProvenance.LaneHistoryStep laneLeaves nextLeaves [evNew] := by
      simpa only [nextLeaves, evNew, InsertedLeafEvent.lane, InsertedLeafEvent.pairLeaf] using
        AspisE2E.LeafProvenance.LaneHistoryStep.append (before := laneLeaves) evNew
    refine ⟨nextLeaves, [evNew], ?_, ⟨a0, hA0, by simp⟩, hStep, poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩
    intro ev hev; simp only [List.mem_singleton] at hev; subst hev
    have hFinSame : i' = ⟨laneId.val, hLidLt⟩ := Fin.ext hIVal
    have hDepLaneId : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
        .ok (.Ok (UScalar.ofNatCore laneId.val (by have := hLidLt; change laneId.val < 2 ^ 8; omega))) := by
      have hEqU : UScalar.ofNatCore laneId.val (by have := hLidLt; change laneId.val < 2 ^ 8; omega) = laneId :=
        UScalar.eq_of_val_eq rfl
      rw [hEqU]; exact hDepLane
    exact ⟨inputs, drv, a0, commitment, leaf, laneId, hLidLt, hComm, hDepLaneId, hLeafEq, hLoad, hDrv, hA0, rfl,
      by subst hFinSame; rfl⟩
  · -- Different Pool (`a0.key ≠ master`): `maBytes ≠ masterBytes` via adopted `SdkTypeModels.poolPubkeyBytes`!
    have hMaNe : maBytes ≠ masterBytes := by
      intro hSame
      have hNew1 := bytesRow.1 a0.key maBytes hToB
      have hNew2 := bytesRow.1 master masterBytes hMasterBytes
      rw [hSame] at hNew1
      exact hTarget (Result.ok_injective (hNew1.symm.trans hNew2))
    have hA1NeLane : ∀ i : Fin 8, a1.key ≠ laneKeys i := by
      intro i he
      obtain ⟨l, hD, _⟩ := hInv.lanesValid i
      rw [he] at hA1Dec
      have hSame := core.result.Result.Ok.inj (Result.ok_injective (hA1Dec.symm.trans hD.2.1))
      exact hMaNe (hA1Master.symm.trans (hSame ▸ hD.2.2.1))
    -- `inputs.next_lane_image = laneBytes3 maBytes ...` fails `HasMasterLaneHeader masterBytes`!
    have hNextNotHdr : ¬ HasMasterLaneHeader masterBytes (Array.to_slice inputs.next_lane_image) := by
      unfold pair_forest.prepare_deposit_append_v1 at hPrepApp
      rw [pair_table_image3, bind_ok] at hPrepApp
      obtain ⟨rA, _, hP1⟩ := bind_ok_inv _ _ _ hPrepApp
      obtain ⟨rA1, _, hP2⟩ := bind_ok_inv _ _ _ hP1
      obtain ⟨cfA, _, hP3⟩ := bind_ok_inv _ _ _ hP2
      cases cfA with | Break res => exact False.elim (from_residual_not_ok _ _ _ hP3) | Continue pVal =>
      rcases pVal with ⟨nt, app'⟩; dsimp only at hP3
      obtain ⟨rE, hEnc, hP4⟩ := bind_ok_inv _ _ _ hP3
      obtain ⟨rE1, hM3, hP5⟩ := bind_ok_inv _ _ _ hP4
      obtain ⟨cfE, hcfE, hP6⟩ := bind_ok_inv _ _ _ hP5
      cases cfE with | Break res => exact False.elim (from_residual_not_ok _ _ _ hP6) | Continue img =>
      have hR3 := try_branch_continue_inv rE1 img hcfE
      have hR2 := map_err_ok_inv _ rE () img (hM3.trans (congrArg Result.ok hR3))
      subst hR2
      have hPair := core.result.Result.Ok.inj (Result.ok_injective hP6)
      have hImgSame : img = inputs.next_lane_image := congrArg Prod.snd hPair
      rw [hImgSame] at hEnc
      have hEnc0 := hEnc
      unfold aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 at hEnc
      dsimp only at hEnc
      simp only [lift, bind_ok] at hEnc
      split at hEnc; · simp at hEnc
      obtain ⟨bz, hbz, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      cases bz with | true => simp at hEnc | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hEnc
      obtain ⟨cap, hCap, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      have hCapEq : cap = 1048576#u64 := Result.ok_injective (hCap.symm.trans pair_capacity_value3)
      subst hCapEq
      split at hEnc; · simp at hEnc
      rename_i hIdxLe
      obtain ⟨rV, hrV, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      obtain ⟨cfV, hcfV, hEnc⟩ := bind_ok_inv _ _ _ hEnc
      cases cfV with | Break res => exact False.elim (from_residual_not_ok _ _ _ hEnc) | Continue treeImg =>
      have hTreeEncOk : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots nt EmptyTable = .ok (.Ok treeImg) := by
        rw [← try_branch_continue_inv rV treeImg hcfV]; exact hrV
      have hVOk : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots nt EmptyTable = .ok (.Ok ()) := by
        unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots at hTreeEncOk
        obtain ⟨rv0, hrv0, hT⟩ := bind_ok_inv _ _ _ hTreeEncOk
        obtain ⟨cf0, hcf0, hT⟩ := bind_ok_inv _ _ _ hT
        cases cf0 with | Break _ => exact False.elim (from_residual_not_ok _ _ _ hT) | Continue _ =>
        rw [← try_branch_continue_inv rv0 () hcf0]; exact hrv0
      have hMNz : inputs.lane.master.val ≠ List.replicate 32 (0#u8) :=
        (decode_lane_field_bounds _ EmptyTable inputs.lane hA1Dec).2.1
      have hIdxLe' : nt.next_leaf_index.val ≤ 2 ^ 20 := by
        simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at hIdxLe; omega
      have hEncExact := lane_encode3 inputs.lane.master laneId inputs.lane.bump nt EmptyTable hMNz hLidLt hIdxLe' hVOk
      have hImgExact : inputs.next_lane_image = laneBytes3 inputs.lane.master laneId inputs.lane.bump nt :=
        core.result.Result.Ok.inj (Result.ok_injective (hEnc0.symm.trans hEncExact))
      rw [hImgExact, hA1Master]
      exact not_hasMasterLaneHeader_of_laneBytes3_ne masterBytes maBytes laneId inputs.lane.bump nt hMaNe
    have hInvStL : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots stL := {
      masterPresent := by unfold PoolNonzeroAccount; rw [hwdLs master (Ne.symm hA1NeM)]; exact hInv2.masterPresent
      masterLen := by rw [hwdLs master (Ne.symm hA1NeM)]; exact hInv2.masterLen
      lanesDistinct := hInv2.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv2.lanesValid i
        exact ⟨l, by unfold LaneAccountDecodesAs; rw [hwdLs (laneKeys i) (Ne.symm (hA1NeLane i))]; exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hk : k = a1.key
        · subst hk; rw [hStLA1Data] at hAHdr
          exact False.elim (hNextNotHdr hAHdr)
        · rw [hwdLs k hk] at hAO hAHdr
          exact hInv2.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv2.leavesFromEvents
      eventsCanonical := hInv2.eventsCanonical
      snapshotsValid := hInv2.snapshotsValid
      checkpointsBacked := by
        intro k ck hCk
        by_cases hk : k = a1.key
        · subst hk; have h192 := decode_checkpoint_len_192 _ ck hCk.2.1
          rw [hStLA1Data] at h192
          simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse] at h192
        · have hS := hwdLs k hk
          exact hInv2.checkpointsBacked k ck ⟨hS ▸ hCk.1, hS ▸ hCk.2.1, hCk.2.2⟩
    }
    obtain ⟨rwLog, hLogEq, hRWPres⟩ :=
      rootWrites_preserves_tree_inv u s v w writeData pool master masterBytes laneKeys laneLeaves events snapshots
        aiPage pageWrite len1 (log2 ++ [Entry.WRITE a1 0#usize 768#usize (Array.to_slice inputs.next_lane_image) (.Ok ())])
        log3 stL hFits1 hDW ⟨hPageNe, hPageLenStL, hPagePref1, hPagePref2⟩ hInvStL
    have hRWLogSame : rwLog = rwLog0 := by
      have h := hLogEq.symm.trans hLogSplit0
      rw [List.append_assoc] at h
      exact (List.cons.inj (List.append_cancel_left h)).2
    subst hRWLogSame
    have hInvFinal : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots
        (fold u s v w root.pre log3) := by
      rw [hLogSplit0, fold_append]
      simpa [fold, List.foldl, effect, st2, stL] using hRWPres hBRW
    exact ⟨laneLeaves, [], (fun _ h => nomatch h), ⟨a0, hA0, by simp [hTarget]⟩,
      .unchanged, poolTreeStateInv_of_data_owner_eq hInvFinal hEp⟩

theorem deposit_preserves_tree_inv_row
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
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
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    ∃ (nextLeaves : Fin 8 → List Digest12) (newEvents : List InsertedLeafEvent),
      (∀ ev ∈ newEvents, ∃ (inputs : pair_forest.DepositInputsV1) (drv : deposit.DepositRequestV1)
          (a0 : solana_account_info.AccountInfo) (commitment leaf : Digest12) (laneId : U8) (hLt : laneId.val < 8)
          (hComm : aspis_statement.pool_v1.format.pool_v1_note_commitment drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt = .ok commitment)
          (hDepLane : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
            .ok (.Ok (UScalar.ofNatCore laneId.val (by scalar_tac))))
          (hPair : ∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
                        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)),
          pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
          pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv) ∧
          Slice.index_usize accounts 0#usize = .ok a0 ∧ a0.key = master ∧
          ev = .deposit ⟨laneId.val, hLt⟩ drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt commitment leaf hComm hDepLane hPair) ∧
      PoolTreeStateInv pool master masterBytes laneKeys nextLeaves (newEvents ++ events) snapshots root.post := by

  obtain ⟨ls, es, source, _, _, inv⟩ :=
    deposit_preserves_tree_inv_row_lane pool token system master masterBytes hMasterBytes eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w ownerRow writeData writeFrame root hSucc accounts data rent r0 r1 log hSrc hFaithful hBounds hZ hOk hEntryOwner hEntryData laneKeys laneLeaves events snapshots hInv
  exact ⟨ls, es, source, inv⟩

#print axioms deposit_preserves_tree_inv_row_lane
#print axioms deposit_preserves_tree_inv_row


/-- **Handler 3 (`AS8C` `checkpoint`)**: records a `RecordedForestSnapshot` whose `globalRoot`
equals `forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves` when `accounts[0].key = master`,
or preserves `PoolTreeStateInv` unchanged when targeting another Pool! -/
theorem checkpoint_preserves_tree_inv_row
    (pool system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 Lane12)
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
    (laneKeys : Fin 8 → solana_pubkey.Pubkey) (laneLeaves : Fin 8 → List Digest12)
    (events : List InsertedLeafEvent) (snapshots : List (RecordedForestSnapshot pool master))
    (hInv : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots root.pre) :
    ∃ (extraSnaps : List (RecordedForestSnapshot pool master)),
      (∀ snap ∈ extraSnaps, snap.laneLeaves = laneLeaves) ∧
      PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events (extraSnaps ++ snapshots) root.post := by
  have hEp := hFaithful hSucc log ⟨r1, hSrc⟩
  obtain ⟨hPoolCpi, _⟩ := checkpoint_cpis_foreign builders pool hPoolNeSys
    solana accounts data rent r0 r1 log hSrc
  have hSrc' := hSrc
  unfold checkpointTrace at hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf0, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf0 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf1, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf1 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf2, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf2 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨aiMa, hAiMa, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨iEnd, hIEnd, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨lanes, hLanes, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨aiCa, hAiCa, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf3, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf3 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨r4c, hR4c, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf4, hcf4, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf4 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue plan =>
  dsimp only at hSrc'
  have hPlan : pair_forest.plan_pair_forest_checkpoint_accounts_v1 pool aiMa lanes aiCa = .ok (.Ok plan) := by
    rw [← try_branch_continue_inv r4c plan hcf4]; exact hR4c
  obtain ⟨_, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  obtain ⟨cf5, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases cf5 with | Break res => dsimp only at hSrc'; obtain ⟨rE, hrE, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'; have hOk : rE = .Ok () := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hSrc'
  obtain ⟨⟨r6c, _⟩, log1, hCreateT, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  cases r6c with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok _ =>
  dsimp only at hSrc'
  obtain ⟨r7c, _, hSrc'⟩ := trace_lift_inv _ _ _ _ hSrc'
  cases r7c with | Err _ => dsimp only at hSrc'; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc').1).1 | Ok ckLen =>
  dsimp only at hSrc'
  obtain ⟨r8c, log2, hCW, hSrc'⟩ := trace_bind_inv _ _ _ _ hSrc'
  have ⟨hEnd, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hSrc'
  have hR8Ok : r8c = .Ok () := (Prod.mk.inj hEnd).1
  subst hR8Ok; subst hLogEq
  unfold create_checkpoint_account_if_needed_v1Trace at hCreateT
  obtain ⟨pre, _, hPreEq⟩ := collect_inv _ Entry.pool [] _ _ _ hCreateT
  simp only [List.nil_append] at hPreEq
  -- Map `lanes[i]` to `accounts[1 + i]`
  have hLaneIdxMap : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = .ok a →
      ∃ j : Usize, Slice.index_usize accounts j = .ok a := by
    intro i a hIdx
    have h1Eq : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX = 1#usize := by
      unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
    have h8Eq : aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT = 8#usize := by
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT; rfl
    have hEnd9 : iEnd = 9#usize := by
      have hI := Result.ok_injective hIEnd; subst hI; rw [h1Eq, h8Eq]
      apply UScalar.val_eq_imp
      have hSz : 9 < UScalar.size .Usize := by simpa [Usize.size] using (9#usize).hSize
      have h1 : (1#usize).val = 1 := rfl; have h8 : (8#usize).val = 8 := rfl
      rw [Usize.wrapping_add_val_eq, h1, h8, Nat.mod_eq_of_lt (by omega)]; rfl
    have hLR := hLanes; rw [h1Eq, hEnd9] at hLR
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hLR
    by_cases hOkR : (1#usize : Usize) ≤ 9#usize ∧ (9#usize).val ≤ accounts.val.length
    · have hEqS : Slice.from (List.slice (1#usize).val (9#usize).val accounts.val) (by
        have := accounts.property; simp [List.slice]; omega) = lanes := by
        rw [if_pos ⟨hOkR.1, by simpa [Slice.len] using hOkR.2⟩] at hLR; exact Result.ok_injective hLR
      have hiLt : i.val < 8 := i.isLt
      let j : Usize := UScalar.ofNatCore (1 + i.val) (by scalar_tac)
      refine ⟨j, ?_⟩; rw [← hEqS] at hIdx
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hIdx ⊢
      simpa [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, List.slice,
        List.getElem?_take, hiLt, List.getElem?_drop, j, UScalar.ofNatCore_val_eq, Nat.add_comm] using hIdx
    · rw [if_neg (by simpa [Slice.len] using hOkR)] at hLR; exact False.elim (fail_not_ok hLR)
  have hLanesOwn : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by scalar_tac)) = .ok a →
      a.owner = (root.pre a.key).copied_owner := fun i a hIdx =>
    let ⟨j, hj⟩ := hLaneIdxMap i a hIdx; hEntryOwner j a hj
  have hLanesData : ∀ (i : Fin 8) (a : solana_account_info.AccountInfo),
      Slice.index_usize lanes (UScalar.ofNatCore i.val (by scalar_tac)) = .ok a →
      cellBytes a.data = (root.pre a.key).copied_data.deref := fun i a hIdx =>
    let ⟨j, hj⟩ := hLaneIdxMap i a hIdx; hEntryData j a hj
  obtain ⟨ck, rec, hToB, hRecPre, hRecRoot, hRecSeq, hDecImg⟩ :=
    checkpoint_plan_extract eqRow boxFromVec cellBytes carried root.pre pool aiMa aiCa lanes
      hLanesOwn hLanesData plan hPlan
  obtain ⟨hMNz, hM2, prepCk, hFrCk⟩ := checkpoint_plan_magic_and_fresh pool aiMa aiCa lanes plan hPlan
  -- Peel `checkpointWrites`
  unfold checkpointWrites at hCW
  obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨cfM, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  cases cfM with | Break res => dsimp only at hCW; obtain ⟨rE, hrE, heq⟩ := bind_ok_inv _ _ _ hCW; have hOk : rE = .Ok () := (Prod.mk.inj (Result.ok_injective heq)).1; subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE) | Continue _ =>
  dsimp only at hCW
  obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨bCk, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  cases bCk with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hCW; obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW; cases (trace_pure_ok_inv _ _ _ _ hCW).1 | true =>
  simp only [↓reduceIte] at hCW
  obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨bMs, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  cases bMs with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hCW; obtain ⟨_, _, hCW⟩ := trace_lift_inv _ _ _ _ hCW; cases (trace_pure_ok_inv _ _ _ _ hCW).1 | true =>
  simp only [↓reduceIte] at hCW
  obtain ⟨sCk, hSCk, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  unfold AspisRefine.Pool.Combined30.write at hCW
  obtain ⟨rCkWr, hCkWr, hCW⟩ := trace_emit_inv _ _ _ _ _ hCW
  cases rCkWr with | Err _ => dsimp only at hCW; cases (trace_pure_ok_inv _ _ _ _ hCW).1 | Ok _ =>
  dsimp only at hCW
  obtain ⟨sMs, hSMs, hCW⟩ := trace_lift_inv _ _ _ _ hCW
  obtain ⟨hMsWr, hLogForm⟩ := trace_emit_end _ _ _ _ _ hCW
  rw [hLogForm] at hBounds hZ hOk hPoolCpi
  have hSCkEq : sCk = Array.to_slice plan.checkpoint_image := (Result.ok_injective hSCk).symm
  have hSMsEq : sMs = Array.to_slice plan.next_master_image := (Result.ok_injective hSMs).symm
  subst hSCkEq; subst hSMsEq
  have hCkSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES).val -
      (0#usize).val = (Array.to_slice plan.checkpoint_image).val.length := by
    simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,
      Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hMsSub : (aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES).val -
      (0#usize).val = (Array.to_slice plan.next_master_image).val.length := by
    simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
      Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hCkLen192 : (Array.to_slice plan.checkpoint_image).val.length = 192 := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have hMsLen384 : (Array.to_slice plan.next_master_image).val.length = 384 := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  -- Step 1: Foreign CPIs `log1 = pre.map Entry.pool` preserve `PoolTreeStateInv`
  simp only [List.append_assoc] at hBounds hZ hOk ⊢
  rw [writeLogInBounds_append] at hBounds
  obtain ⟨_, hBSuf⟩ := hBounds
  have hCpiF : ∀ e ∈ log1, ∃ c, e = .pool c ∧ (instruction c).program_id ≠ pool := by
    intro e he; rw [hPreEq] at he; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact ⟨c, rfl, hPoolCpi c (by simp only [List.append_assoc, List.mem_append, hPreEq]; exact Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
  have hZ1 : ZeroAssignCpiLog pool u s v w root.pre log1 := zeroAssignCpiLog_prefix hZ
  have hOk1 : ∀ e ∈ log1, EntryCpiOk e := fun e he => hOk e (by simp only [List.append_assoc, List.mem_append]; exact Or.inl he)
  let st0 := fold u s v w root.pre log1
  have hInv0 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st0 :=
    foreign_cpis_preserve_tree_inv_row pool master masterBytes laneKeys laneLeaves events snapshots
      u s v w ownerRow writeFrame log1 root.pre hZ1 hOk1 hCpiF hInv
  -- `aiCa` is a fresh PDA -> `aiCa.key ≠ master` AND `∀ i, aiCa.key ≠ laneKeys i`!
  have hCaNeM : aiCa.key ≠ master := fun he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aiCa
      (hEntryOwner _ aiCa hAiCa) (hEntryData _ aiCa hAiCa) plan.checkpoint _ prepCk hFrCk (he ▸ hInv.masterPresent)
  have hCaNeL : ∀ i : Fin 8, aiCa.key ≠ laneKeys i := fun i he =>
    fresh_pda_not_pool_nonzero eqRow cellBytes carried root.pre pool aiCa
      (hEntryOwner _ aiCa hAiCa) (hEntryData _ aiCa hAiCa) plan.checkpoint _ prepCk hFrCk (he ▸ poolTreeStateInv_lane_nonzero hInv i)
  -- `aiMa` cannot be any `laneKeys i` (since `aiMa` decodes as master = 384 B, or check via `plan_pair_forest_checkpoint_accounts_v1`!)
  -- Even cleaner: in `hCW`, `aiMa` is written with `next_master_image` (byte 2 = 77 `'M'`) and `aiMa.key` cannot be `laneKeys i` because `decode_master_account` in `plan_pair_forest_checkpoint_accounts_v1` checked `len = 384 ≠ 768`!
  have hMaLen384 : (root.pre aiMa.key).copied_data.deref.val.length = 384 := by
    unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at hPlan
    by_cases hLNe : (Slice.len lanes != aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT) = true
    · rw [if_pos hLNe] at hPlan; dsimp only at hPlan; split at hPlan <;> simp at hPlan
    · rw [if_neg hLNe] at hPlan
      obtain ⟨rU, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      obtain ⟨cfU, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      cases cfU with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue _ =>
      obtain ⟨rDM, hrDM, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      obtain ⟨cfDM, hcfDM, hPlan⟩ := bind_ok_inv _ _ _ hPlan
      cases cfDM with | Break res => exact False.elim (from_residual_not_ok _ _ _ hPlan) | Continue mVal =>
      have hDMBox : pair_forest.decode_checkpoint_master_box_v1 pool aiMa = .ok (.Ok mVal) := by
        rw [← try_branch_continue_inv rDM mVal hcfDM]; exact hrDM
      have hDMOk : pair_forest.decode_master_account pool aiMa true = .ok (.Ok mVal) := by
        unfold pair_forest.decode_checkpoint_master_box_v1 at hDMBox
        obtain ⟨rM0, hrM0, hDMBox⟩ := bind_ok_inv _ _ _ hDMBox
        obtain ⟨cfM0, hcfM0, hDMBox⟩ := bind_ok_inv _ _ _ hDMBox
        cases cfM0 with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDMBox) | Continue v =>
        have hv := core.result.Result.Ok.inj (Result.ok_injective hDMBox); subst hv
        rw [← try_branch_continue_inv rM0 v hcfM0]; exact hrM0
      unfold pair_forest.decode_master_account at hDMOk
      obtain ⟨rO, _, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
      obtain ⟨cfO, _, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
      cases cfO with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDMOk) | Continue _ =>
      by_cases hSig : aiMa.is_signer = true
      · rw [if_pos hSig] at hDMOk; simp at hDMOk
      · rw [if_neg hSig] at hDMOk
        obtain ⟨⟨rB, _⟩, hBor, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        cases rB with | Err _ => simp at hDMOk | Ok ref =>
        obtain ⟨sl, hDeref, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        obtain ⟨rDec, hrDec, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        obtain ⟨rMap, hrMap, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        obtain ⟨cfD, hcfD, hDMOk⟩ := bind_ok_inv _ _ _ hDMOk
        cases cfD with | Break res => exact False.elim (from_residual_not_ok _ _ _ hDMOk) | Continue mv =>
        have hDecM : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 sl = .ok (.Ok mv) := by
          have h1 := try_branch_continue_inv rMap mv hcfD
          have h0 := map_err_ok_inv _ rDec () mv (hrMap.trans (congrArg Result.ok h1))
          rw [← h0]; exact hrDec
        have hSlEq : sl = (root.pre aiMa.key).copied_data.deref :=
          (carried aiMa ref _ sl hBor hDeref).trans (hEntryData _ aiMa hAiMa)
        rw [← hSlEq]
        unfold aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 at hDecM
        by_cases hNe384 : (Slice.len sl != aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES) = true
        · rw [if_pos hNe384] at hDecM; simp at hDecM
        · have hF := Bool.eq_false_iff.mpr hNe384
          have hEq := bne_eq_false_iff_eq.mp hF
          have hv := congrArg UScalar.val hEq
          simpa [Slice.len, aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES] using hv
  have hMaNeL : ∀ i : Fin 8, aiMa.key ≠ laneKeys i := fun i he => by
    have := poolTreeStateInv_lane_len hInv i; rw [he, this] at hMaLen384; omega
  let st1 := w aiCa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
    (Array.to_slice plan.checkpoint_image) st0
  let st2 := w aiMa 0#usize aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
    (Array.to_slice plan.next_master_image) st1
  have hFoldEq2 : fold u s v w root.pre log2 = st2 := by
    rw [hLogForm, List.append_assoc, fold_append]; rfl
  have hwdCk := writeData aiCa 0#usize _ (Array.to_slice plan.checkpoint_image) st0 (Nat.zero_le _) hCkSub hBSuf.1 hCkWr
  have hwdMs := writeData aiMa 0#usize _ (Array.to_slice plan.next_master_image) st1 (Nat.zero_le _) hMsSub hBSuf.2.1 hMsWr
  have hwdCks : ∀ k, k ≠ aiCa.key → st1 k = st0 k := fun k hk => hwdCk.2.2.2 k hk
  have hwdMss : ∀ k, k ≠ aiMa.key → st2 k = st1 k := fun k hk => hwdMs.2.2.2 k hk
  have hCkByte67 : (Array.to_slice plan.checkpoint_image).val[2]? = some 67#u8 :=
    decode_checkpoint_byte2_67 _ ck hDecImg
  -- Step 2: Case split on `aiMa.key = master` vs `aiMa.key ≠ master`!
  by_cases hMasterEq : aiMa.key = master
  · subst hMasterEq
    -- Prove `rec.globalRoot = forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves`!
    have hGlobalEq : rec.globalRoot = forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves := by
      have hRootEq := pool_global_root_ok_eq_forestSuperRoot
        (arrayOfFin8 (fun i => (rec.laneStates i).tree.root)) rec.globalRoot rec.globalRootEq
      rw [hRootEq]
      unfold forestGlobalRoot
      congr 1; funext i
      have hLD := rec.lanesHeld i
      rw [hRecPre] at hLD
      obtain ⟨hOwnI, bmpI, hDecInvI⟩ := hLD
      obtain ⟨j, hjId, _, _, hValidJ⟩ :=
        poolTreeStateInv_decode_lane_inv_eq hInv hMasterBytes (rec.laneKeys i)
          (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) bmpI (rec.laneStates i) hOwnI hDecInvI
      have hji : j = i := Fin.ext (by simpa using hjId.symm)
      subst j
      have hAtI : (arrayOfFin8 (fun k => (rec.laneStates k).tree.root)).val[i.val]'(by simp) =
          (rec.laneStates i).tree.root := by
        rcases i with ⟨idx, hIdx⟩; interval_cases idx <;> rfl
      rw [hAtI]
      exact hValidJ.2.2.1
    let newSnap : RecordedForestSnapshot pool aiMa.key := {
      globalRoot := rec.globalRoot
      checkpointSeq := rec.checkpointSeq
      laneLeaves := laneLeaves
      hGlobal := hGlobalEq
      hCap := fun i => by obtain ⟨_, _, hV⟩ := hInv.lanesValid i; exact hV.1 ▸ hV.2.1
    }
    -- Build `PoolTreeStateInv` on `st2` with `newSnap :: snapshots`!
    have hMasterPostLen : (st2 aiMa.key).copied_data.deref.val.length = 384 := by
      have h1Len : (st1 aiMa.key).copied_data.deref.val.length = 384 := by
        rw [hwdCks aiMa.key (Ne.symm hCaNeM)]; exact hInv0.masterLen
      rw [hwdMs.2.2.1, List.length_append, List.length_append, List.length_take, List.length_drop, h1Len, hMsLen384]
      simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]
    have hMasterPostExact : (st2 aiMa.key).copied_data.deref = Array.to_slice plan.next_master_image :=
      write_zero_exact_slice_of_len w writeData aiMa _ (Array.to_slice plan.next_master_image) st1
        (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
        hBSuf.2.1 hMsWr (hMasterPostLen.trans hMsLen384.symm)
    have hInv2 : PoolTreeStateInv pool aiMa.key masterBytes laneKeys laneLeaves events (newSnap :: snapshots) st2 := {
      masterPresent := ⟨hwdMs.1.trans (by rw [hwdCks aiMa.key (Ne.symm hCaNeM)]; exact hInv0.masterPresent.1),
        hMasterPostExact ▸ hMNz⟩
      masterLen := hMasterPostLen
      lanesDistinct := hInv0.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv0.lanesValid i
        exact ⟨l, by
          unfold LaneAccountDecodesAs
          rw [hwdMss (laneKeys i) (Ne.symm (hMaNeL i)), hwdCks (laneKeys i) (Ne.symm (hCaNeL i))]
          exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiMa _ (Array.to_slice plan.next_master_image)
            st1 (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ hAHdr)
        · rw [hwdMss k hkM] at hAO hAHdr
          by_cases hkC : k = aiCa.key
          · subst hkC
            exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiCa _ (Array.to_slice plan.checkpoint_image)
              st0 (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr ⟨67#u8, hCkByte67, by decide⟩ hAHdr)
          · rw [hwdCks k hkC] at hAO hAHdr
            exact hInv0.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv0.leavesFromEvents
      eventsCanonical := hInv0.eventsCanonical
      snapshotsValid := by
        intro snap hSnap i x hx
        rcases List.mem_cons.mp hSnap with rfl | hOld
        · exact hInv0.leavesFromEvents i x hx
        · exact hInv0.snapshotsValid snap hOld i x hx
      checkpointsBacked := by
        intro k ck' hCk'
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData aiMa _
            (Array.to_slice plan.next_master_image) st1
            (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ ck' hCk'.2.1)
        · have hS1 := hwdMss k hkM
          have hCk1 : CheckpointAccountDecodes pool masterBytes st1 k ck' := ⟨hS1 ▸ hCk'.1, hS1 ▸ hCk'.2.1, hCk'.2.2⟩
          by_cases hkC : k = aiCa.key
          · subst hkC
            have hLen192 := decode_checkpoint_len_192 _ ck' hCk1.2.1
            have hExact := write_zero_exact_slice_of_len w writeData aiCa _ (Array.to_slice plan.checkpoint_image) st0
              (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr (hLen192.trans hCkLen192.symm)
            have hSameCk : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective ((hExact ▸ hCk1.2.1).symm.trans hDecImg))
            subst hSameCk
            exact ⟨newSnap, List.mem_cons_self, hRecRoot.symm, hRecSeq.symm⟩
          · have hS0 := hwdCks k hkC
            obtain ⟨sn, hSn, h1, h2⟩ := hInv0.checkpointsBacked k ck' ⟨hS0 ▸ hCk1.1, hS0 ▸ hCk1.2.1, hCk1.2.2⟩
            exact ⟨sn, List.mem_cons_of_mem _ hSn, h1, h2⟩
    }
    refine ⟨[newSnap], fun sn h => by simp at h; subst h; rfl,
      poolTreeStateInv_of_data_owner_eq hInv2 (fun k => by rw [← hFoldEq2]; exact hEp k)⟩
  · -- Different Pool (`aiMa.key ≠ master`): `ck.master ≠ masterBytes` via `bytesRow`!
    have hMaNeBytes : ck.master ≠ masterBytes := by
      intro hSame
      have hNew1 := bytesRow.1 aiMa.key ck.master hToB
      have hNew2 := bytesRow.1 master masterBytes hMasterBytes
      rw [hSame] at hNew1
      exact hMasterEq (Result.ok_injective (hNew1.symm.trans hNew2))
    have hInv2 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves events snapshots st2 := {
      masterPresent := by
        unfold PoolNonzeroAccount
        rw [hwdMss master (Ne.symm hMasterEq), hwdCks master (Ne.symm hCaNeM)]
        exact hInv0.masterPresent
      masterLen := by
        rw [hwdMss master (Ne.symm hMasterEq), hwdCks master (Ne.symm hCaNeM)]
        exact hInv0.masterLen
      lanesDistinct := hInv0.lanesDistinct
      lanesValid := fun i => by
        obtain ⟨l, hD, hV⟩ := hInv0.lanesValid i
        exact ⟨l, by
          unfold LaneAccountDecodesAs
          rw [hwdMss (laneKeys i) (Ne.symm (hMaNeL i)), hwdCks (laneKeys i) (Ne.symm (hCaNeL i))]
          exact hD, hV⟩
      noOtherMasterLanes := by
        intro k hAO hAHdr
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiMa _ (Array.to_slice plan.next_master_image)
            st1 (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ hAHdr)
        · rw [hwdMss k hkM] at hAO hAHdr
          by_cases hkC : k = aiCa.key
          · subst hkC
            exact False.elim (write_zero_non_lane_byte2_not_header w writeData masterBytes aiCa _ (Array.to_slice plan.checkpoint_image)
              st0 (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr ⟨67#u8, hCkByte67, by decide⟩ hAHdr)
          · rw [hwdCks k hkC] at hAO hAHdr
            exact hInv0.noOtherMasterLanes k hAO hAHdr
      leavesFromEvents := hInv0.leavesFromEvents
      eventsCanonical := hInv0.eventsCanonical
      snapshotsValid := hInv0.snapshotsValid
      checkpointsBacked := by
        intro k ck' hCk'
        by_cases hkM : k = aiMa.key
        · subst hkM
          exact False.elim (write_zero_non_checkpoint_byte2_not_checkpoint w writeData aiMa _
            (Array.to_slice plan.next_master_image) st1
            (by rw [hMsLen384]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES])
            hBSuf.2.1 hMsWr ⟨77#u8, hM2, by decide⟩ ck' hCk'.2.1)
        · have hS1 := hwdMss k hkM
          have hCk1 : CheckpointAccountDecodes pool masterBytes st1 k ck' := ⟨hS1 ▸ hCk'.1, hS1 ▸ hCk'.2.1, hCk'.2.2⟩
          by_cases hkC : k = aiCa.key
          · subst hkC
            have hLen192 := decode_checkpoint_len_192 _ ck' hCk1.2.1
            have hExact := write_zero_exact_slice_of_len w writeData aiCa _ (Array.to_slice plan.checkpoint_image) st0
              (by rw [hCkLen192]; simp [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES])
              hBSuf.1 hCkWr (hLen192.trans hCkLen192.symm)
            have hSameCk : ck' = ck := core.result.Result.Ok.inj (Result.ok_injective ((hExact ▸ hCk1.2.1).symm.trans hDecImg))
            exact False.elim (hMaNeBytes (hSameCk ▸ hCk1.2.2))
          · have hS0 := hwdCks k hkC
            exact hInv0.checkpointsBacked k ck' ⟨hS0 ▸ hCk1.1, hS0 ▸ hCk1.2.1, hCk1.2.2⟩
    }
    exact ⟨[], (fun _ h => nomatch h), poolTreeStateInv_of_data_owner_eq hInv2 (fun k => by rw [← hFoldEq2]; exact hEp k)⟩


#print axioms checkpoint_preserves_tree_inv_row

end AspisE2E.PortH.M2
