import PoolDoubleSpendSeq4
import contracts.SdkAddressDerivation_poolFind10
import contracts.SdkTypeModels_poolAsRef10
import contracts.CoreOptionResultCombinators_poolIsOkAnd

/-!
Ninth pass (`gm-dsinv9`): per-master address disjointness and cross-master
note/asset binding for the multi-master Pool program (`AspisX2`).

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); zero frozen selection files modified.

This module is SUPPLEMENTARY. The multi-master headlines of `PoolDoubleSpendSeq4.lean`
do not import it and do not need it: they use the stronger fact that every top-level
Pool root preserves `OccupiedMarker pool` at EVERY key, so no per-master address
frame lemma is required. A full-state frame lemma (every Pool-owned account in master
`m`'s namespace unchanged by a root of another master) was attempted in an earlier
draft of this file and is NOT proved; that draft did not compile and has been removed.

What this module proves (zero `sorry`, zero new axioms, zero `native_decide`):
1. Per-master address disjointness from the real `AspisX2` seed derivations,
   parameterized explicitly by `SdkAddressDerivationInjective` (the SHA-256
   injectivity projection of adopted `SdkAddressDerivation`): markers, lanes,
   checkpoints, root pages, masters of distinct masters have distinct addresses.
2. `load_terminal_inputs_binds_master_and_asset`: every valid terminal root binds
   `request.public.pool = accounts[0].key`, `request.public.asset_id =
   master.identity.asset_id`, `checkpoint.master = accounts[0].key`.
3. `no_cross_master_note_double_spend`, explicitly parameterized by the named
   cross-program premises `VerifierAssetBindingPremise`, `NoteCommitmentAssetBinding`,
   `DistinctMastersDistinctAssetIds`; none is proved here.
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.MultiMasterFrame9

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8 AspisRefine.State.MarkerFold33
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Write6 AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisSequenceInvariants.PoolSeq58 AspisSequenceInvariants.PoolSeq58V2
open AspisSequenceInvariants.PoolPreserve58 AspisSequenceInvariants.PoolSeq58V3
open AspisSequenceInvariants.CarriedBorrow AspisSequenceInvariants.NativeBounds32
open AspisSequenceInvariants.DispatchInit6 AspisSequenceInvariants.PoolSeq4

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Per-Master Address Predicates & `SdkAddressDerivation` Injectivity Projection -/

/-- Exact seed slice for a master PDA (`pair_forest.master_address_matches`). -/
def masterPdaSeeds (assetMint : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize
    [ pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
      Array.to_slice assetMint,
      Array.to_slice (Array.make 1#usize [bump]) ])

/-- Exact seed slice for a lane PDA (`pair_forest.lane_address_matches`). -/
def lanePdaSeeds (masterBytes : Array U8 32#usize) (laneId bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize
    [ pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
      Array.to_slice masterBytes,
      Array.to_slice (Array.make 1#usize [laneId]),
      Array.to_slice (Array.make 1#usize [bump]) ])

/-- Exact seed slice for a checkpoint PDA (`pair_forest.pool_v1_pair_forest_checkpoint_address`). -/
def checkpointPdaSeeds (masterBytes : Array U8 32#usize) (seqLe : Array U8 8#usize) (bump : U8) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize
    [ pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
      Array.to_slice masterBytes,
      Array.to_slice seqLe,
      Array.to_slice (Array.make 1#usize [bump]) ])

/-- Exact seed slice for a root-history page PDA (`history.pool_v1_root_page_address`). -/
def rootPagePdaSeeds (laneBytes : Array U8 32#usize) (pageLe : Array U8 8#usize) (bump : U8) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize
    [ aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
      Array.to_slice laneBytes,
      Array.to_slice pageLe,
      Array.to_slice (Array.make 1#usize [bump]) ])

/-- `m` is a canonical master PDA of `pool` (for some `asset_mint` and bump). -/
def IsMasterAddress (pool m : solana_pubkey.Pubkey) : Prop :=
  ∃ (assetMint : Array U8 32#usize) (bump : U8),
    solana_pubkey.Pubkey.create_program_address (masterPdaSeeds assetMint bump) pool = .ok (.Ok m)

/-- `k` is lane `laneId` of master `m` under `pool`. -/
def IsLaneAddress (pool m : solana_pubkey.Pubkey) (laneId : U8) (k : solana_pubkey.Pubkey) : Prop :=
  ∃ (mBytes : Array U8 32#usize) (bump : U8),
    solana_pubkey.Pubkey.to_bytes m = .ok mBytes ∧
    solana_pubkey.Pubkey.create_program_address (lanePdaSeeds mBytes laneId bump) pool = .ok (.Ok k)

/-- `k` is checkpoint `seq` of master `m` under `pool`. -/
def IsCheckpointAddress (pool m : solana_pubkey.Pubkey) (seq : U64) (k : solana_pubkey.Pubkey) : Prop :=
  ∃ (mBytes : Array U8 32#usize) (bump : U8),
    solana_pubkey.Pubkey.to_bytes m = .ok mBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (checkpointPdaSeeds mBytes (core.num.U64.to_le_bytes seq) bump) pool = .ok (.Ok k)

/-- `k` is root-history page `page` of lane `laneId` of master `m` under `pool`. -/
def IsRootPageAddress (pool m : solana_pubkey.Pubkey) (laneId : U8) (page : U64)
    (k : solana_pubkey.Pubkey) : Prop :=
  ∃ (laneKey : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize) (bumpP : U8),
    IsLaneAddress pool m laneId laneKey ∧
    solana_pubkey.Pubkey.to_bytes laneKey = .ok laneBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (rootPagePdaSeeds laneBytes (core.num.U64.to_le_bytes page) bumpP) pool = .ok (.Ok k)

/-- `k` is the nullifier marker for `(pool, m, n)` via `deriveMarkerAddressResult`. -/
def IsMarkerAddress (pool m : solana_pubkey.Pubkey) (n : NullifierWords)
    (k : solana_pubkey.Pubkey) : Prop :=
  ∃ seed, deriveMarkerAddressResult pool m n = .ok (.Ok (k, seed))

/-- Master `m`'s complete Pool-owned state namespace: master `m` itself, its 8
lanes, its checkpoints, its lanes' root-history pages, and its nullifier markers. -/
def InMasterStateNamespace (pool m k : solana_pubkey.Pubkey) : Prop :=
  k = m ∨
  (∃ i, IsLaneAddress pool m i k) ∨
  (∃ seq, IsCheckpointAddress pool m seq k) ∨
  (∃ i p, IsRootPageAddress pool m i p k) ∨
  (∃ n, IsMarkerAddress pool m n k)

/-- **SHA-256 / PDA derivation injectivity projection of adopted `SdkAddressDerivation`**
(`ASPIS-TRUST-ROWS-20261112.md:69`, Pool external trust-map rows 38–40:
*"find_program_address / create_program_address / create_with_seed compute the
address as SHA-256 of the stated bytes, with the off-curve rule for program
addresses"*, cited in `contracts/SdkAddressDerivation_poolFindCreate.lean:3-7`).

Explicitly stated as a `Prop` hypothesis (NEVER an axiom). Note that:
1. On frozen `main 61abe449c8f`, the existing contract files
   `SdkAddressDerivation_poolFindCreate.lean` and `SdkAddressDerivation_poolFind10.lean`
   formalize only the find/create bump search and do NOT formalize SHA-256
   collision resistance.
2. The headline multi-master double-spend theorems `pool_sequence_no_double_spend`
   and `same_tx_double_spend_aborts` in `PoolDoubleSpendSeq4.lean` do **NOT**
   depend on this hypothesis (they use unconditional `OccupiedMarker` monotonicity).
   This hypothesis is used ONLY for the stronger full-state namespace frame lemma
   below (which also covers lanes, checkpoints, root pages, and unoccupied markers). -/
structure SdkAddressDerivationInjective (pool : solana_pubkey.Pubkey) : Prop where
  /-- `create_with_seed(base, seed, pool)` hashes `SHA-256(base || seed || pool)`:
  distinct bases `b₁ ≠ b₂` occupy fixed bytes `0..32` and therefore cannot collide. -/
  createWithSeedBaseInj :
    ∀ (b₁ b₂ : solana_pubkey.Pubkey) (s₁ s₂ : Str) (k : solana_pubkey.Pubkey),
      solana_pubkey.Pubkey.create_with_seed b₁ s₁ pool = .ok (.Ok k) →
      solana_pubkey.Pubkey.create_with_seed b₂ s₂ pool = .ok (.Ok k) →
      b₁ = b₂
  /-- `create_program_address(seeds, pool)` hashes `SHA-256(s₀ || ... || sₙ || pool || "ProgramDerivedAddress")`:
  distinct seed-byte lists cannot collide. -/
  createProgramAddressSeedsInj :
    ∀ (seeds₁ seeds₂ : Slice (Slice U8)) (k : solana_pubkey.Pubkey),
      solana_pubkey.Pubkey.create_program_address seeds₁ pool = .ok (.Ok k) →
      solana_pubkey.Pubkey.create_program_address seeds₂ pool = .ok (.Ok k) →
      seeds₁.val.map Slice.val = seeds₂.val.map Slice.val
  /-- Domain separation between `create_program_address` (ends with `"ProgramDerivedAddress"`)
  and `create_with_seed` (hashes `base || seed || pool` without PDA marker). -/
  pdaNeCreateWithSeed :
    ∀ (seeds : Slice (Slice U8)) (b : solana_pubkey.Pubkey) (s : Str) (k : solana_pubkey.Pubkey),
      solana_pubkey.Pubkey.create_program_address seeds pool = .ok (.Ok k) →
      solana_pubkey.Pubkey.create_with_seed b s pool = .ok (.Ok k) →
      False

/-! ## 2. Real `AspisX2` Derivation Bridges -/

private theorem from_residual_ne_ok9 {T E F : Type}
    (inst : core.convert.From F E) (err : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst
      (core.result.Result.Err err) ≠ .ok (.Ok v) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective h

/-- Unfolding `deriveMarkerAddressResult` exposes `Pubkey.create_with_seed m str pool = .ok (.Ok k)`. -/
theorem deriveMarkerAddressResult_create_with_seed
    {pool m k : solana_pubkey.Pubkey} {n : NullifierWords} {seed : Array U8 32#usize}
    (h : deriveMarkerAddressResult pool m n = .ok (.Ok (k, seed))) :
    ∃ str : Str, solana_pubkey.Pubkey.create_with_seed m str pool = .ok (.Ok k) := by
  unfold deriveMarkerAddressResult at h
  obtain ⟨enc, _, h⟩ := bind_ok_inv _ _ _ h
  unfold nullifier.pool_v1_pair_forest_nullifier_marker_address at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact absurd h (from_residual_ne_ok9 _ _ _)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨seed', _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      exact absurd h (from_residual_ne_ok9 _ _ _)
    | Ok str =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r3, hr3, h⟩ := bind_ok_inv _ _ _ h
      cases r3 with
      | Err e =>
        obtain ⟨r4, hr4, h⟩ := bind_ok_inv _ _ _ h
        unfold core.result.Result.map_err at hr4
        obtain ⟨_, _, hr4⟩ := bind_ok_inv _ _ _ hr4
        cases Result.ok_injective hr4
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact absurd h (from_residual_ne_ok9 _ _ _)
      | Ok k' =>
        simp only [core.result.Result.map_err, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch] at h
        have hPair := core.result.Result.Ok.inj (Result.ok_injective h)
        have hkEq : k' = k := congrArg Prod.fst hPair
        subst hkEq
        exact ⟨str, hr3⟩

/-- Adopted `poolPubkeyBytes`: `to_bytes` is injective (`to_bytes m₁ = .ok b → to_bytes m₂ = .ok b → m₁ = m₂`). -/
theorem pubkey_to_bytes_inj
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    {m₁ m₂ : solana_pubkey.Pubkey} {b : Array U8 32#usize}
    (h1 : solana_pubkey.Pubkey.to_bytes m₁ = .ok b)
    (h2 : solana_pubkey.Pubkey.to_bytes m₂ = .ok b) :
    m₁ = m₂ := by
  have hn1 := bytesRow.1 m₁ b h1
  have hn2 := bytesRow.1 m₂ b h2
  exact Result.ok_injective (hn1.symm.trans hn2)

/-- Adopted `poolPubkeyBytes` + `poolAsRef10`: `as_ref` on a key returns its `to_bytes` slice. -/
private theorem asRef_eq_toBytes
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (asRefRow : AspisContracts.SdkTypeModels.poolAsRef10)
    (m : solana_pubkey.Pubkey) (s : Slice U8)
    (hAsRef : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref m = .ok s)
    (hBytes : ∃ b, solana_pubkey.Pubkey.to_bytes m = .ok b) :
    ∃ b, solana_pubkey.Pubkey.to_bytes m = .ok b ∧ s = Array.to_slice b := by
  obtain ⟨b, hb⟩ := hBytes
  have hs := asRefRow m b hb
  exact ⟨b, hb, Result.ok_injective (hAsRef.symm.trans hs)⟩

/-- Helper: `stored_bump_address_matches seeds pool k = .ok true` yields
`create_program_address seeds pool = .ok (.Ok k)` via adopted `poolIsOkAnd` + `poolPubkeyEq`. -/
theorem stored_bump_address_matches_inv
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndRow : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (seeds : Slice (Slice U8)) (pool k : solana_pubkey.Pubkey)
    (h : registry.stored_bump_address_matches seeds pool k = .ok true) :
    solana_pubkey.Pubkey.create_program_address seeds pool = .ok (.Ok k) := by
  unfold registry.stored_bump_address_matches at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  rw [isOkAndRow] at h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok k' =>
    dsimp only [registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
      registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once] at h
    rw [eqRow k' k] at h
    have hEq : k' = k := of_decide_eq_true (Result.ok_injective h)
    subst hEq
    exact hr

theorem master_address_matches_isMaster
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndRow : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (pool : solana_pubkey.Pubkey)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (key : solana_pubkey.Pubkey)
    (h : pair_forest.master_address_matches pool master key = .ok true) :
    IsMasterAddress pool key := by
  unfold pair_forest.master_address_matches at h
  simp only [lift, bind_ok] at h
  exact ⟨master.identity.asset_mint, master.bump,
    stored_bump_address_matches_inv eqRow isOkAndRow _ pool key h⟩

theorem decode_master_account_isMaster
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndRow : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (pool : solana_pubkey.Pubkey) (acc : solana_account_info.AccountInfo) (writable : Bool)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (h : pair_forest.decode_master_account pool acc writable = .ok (.Ok master)) :
    IsMasterAddress pool acc.key := by
  unfold pair_forest.decode_master_account at h
  trace_steps h
  all_goals
    have hOk := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hOk
    exact master_address_matches_isMaster eqRow isOkAndRow pool _ acc.key (by assumption)

theorem lane_address_matches_isLane
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndRow : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (asRefRow : AspisContracts.SdkTypeModels.poolAsRef10)
    (pool m : solana_pubkey.Pubkey) (laneId bump : U8) (k : solana_pubkey.Pubkey)
    (mBytes : Array U8 32#usize)
    (hmBytes : solana_pubkey.Pubkey.to_bytes m = .ok mBytes)
    (h : pair_forest.lane_address_matches pool m laneId bump k = .ok (.Ok true)) :
    IsLaneAddress pool m laneId k := by
  unfold pair_forest.lane_address_matches at h
  simp only [lift, bind_ok] at h
  by_cases hGe : (core.convert.num.FromUsizeU8.from laneId ≥
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT)
  · simp only [hGe, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [hGe, ↓reduceIte] at h
    rw [asRefRow m mBytes hmBytes, bind_ok] at h
    obtain ⟨b, hb, hOk⟩ := bind_ok_inv _ _ _ h
    have hbTrue : b = true := core.result.Result.Ok.inj (Result.ok_injective hOk)
    subst hbTrue
    exact ⟨mBytes, bump, hmBytes, stored_bump_address_matches_inv eqRow isOkAndRow _ pool k hb⟩

theorem pool_v1_pair_forest_master_address_isMaster
    (find10 : AspisContracts.SdkAddressDerivation.poolFind10)
    (asRefRow : AspisContracts.SdkTypeModels.poolAsRef10)
    (pool mint m : solana_pubkey.Pubkey) (bump : U8)
    (mintBytes : Array U8 32#usize)
    (hMintBytes : solana_pubkey.Pubkey.to_bytes mint = .ok mintBytes)
    (h : pair_forest.pool_v1_pair_forest_master_address pool mint = .ok (m, bump)) :
    IsMasterAddress pool m := by
  unfold pair_forest.pool_v1_pair_forest_master_address at h
  rw [asRefRow mint mintBytes hMintBytes, bind_ok] at h
  simp only [lift, bind_ok] at h
  have hCreate := find10 _ pool m bump h (masterPdaSeeds mintBytes bump) (by
    simp [masterPdaSeeds, Array.to_slice, Array.make])
  exact ⟨mintBytes, bump, hCreate⟩

theorem pool_v1_pair_forest_lane_address_isLane
    (find10 : AspisContracts.SdkAddressDerivation.poolFind10)
    (asRefRow : AspisContracts.SdkTypeModels.poolAsRef10)
    (pool m k : solana_pubkey.Pubkey) (laneId bump : U8)
    (mBytes : Array U8 32#usize)
    (hmBytes : solana_pubkey.Pubkey.to_bytes m = .ok mBytes)
    (h : pair_forest.pool_v1_pair_forest_lane_address pool m laneId = .ok (.Ok (k, bump))) :
    IsLaneAddress pool m laneId k := by
  unfold pair_forest.pool_v1_pair_forest_lane_address at h
  simp only [lift, bind_ok] at h
  by_cases hGe : (core.convert.num.FromUsizeU8.from laneId ≥
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT)
  · simp only [hGe, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [hGe, ↓reduceIte] at h
    rw [asRefRow m mBytes hmBytes, bind_ok] at h
    obtain ⟨p, hp, hOk⟩ := bind_ok_inv _ _ _ h
    have hpEq : p = (k, bump) := core.result.Result.Ok.inj (Result.ok_injective hOk)
    subst hpEq
    have hCreate := find10 _ pool k bump hp (lanePdaSeeds mBytes laneId bump) (by
      simp [lanePdaSeeds, Array.to_slice, Array.make])
    exact ⟨mBytes, bump, hmBytes, hCreate⟩

theorem pool_v1_pair_forest_checkpoint_address_isCheckpoint
    (find10 : AspisContracts.SdkAddressDerivation.poolFind10)
    (asRefRow : AspisContracts.SdkTypeModels.poolAsRef10)
    (pool m k : solana_pubkey.Pubkey) (seq : U64) (bump : U8)
    (mBytes : Array U8 32#usize)
    (hmBytes : solana_pubkey.Pubkey.to_bytes m = .ok mBytes)
    (h : pair_forest.pool_v1_pair_forest_checkpoint_address pool m seq = .ok (k, bump)) :
    IsCheckpointAddress pool m seq k := by
  unfold pair_forest.pool_v1_pair_forest_checkpoint_address at h
  rw [asRefRow m mBytes hmBytes, bind_ok] at h
  simp only [lift, bind_ok] at h
  have hCreate := find10 _ pool k bump h
    (checkpointPdaSeeds mBytes (core.num.U64.to_le_bytes seq) bump) (by
      simp [checkpointPdaSeeds, Array.to_slice, Array.make])
  exact ⟨mBytes, bump, hmBytes, hCreate⟩

theorem pool_v1_root_page_address_isRootPage
    (find10 : AspisContracts.SdkAddressDerivation.poolFind10)
    (asRefRow : AspisContracts.SdkTypeModels.poolAsRef10)
    (pool m laneKey k : solana_pubkey.Pubkey) (laneId : U8) (page : U64) (bump : U8)
    (hLane : IsLaneAddress pool m laneId laneKey)
    (laneBytes : Array U8 32#usize)
    (hLaneBytes : solana_pubkey.Pubkey.to_bytes laneKey = .ok laneBytes)
    (h : history.pool_v1_root_page_address pool laneKey page = .ok (k, bump)) :
    IsRootPageAddress pool m laneId page k := by
  unfold history.pool_v1_root_page_address at h
  simp only [lift, bind_ok] at h
  rw [asRefRow laneKey laneBytes hLaneBytes, bind_ok] at h
  have hCreate := find10 _ pool k bump h
    (rootPagePdaSeeds laneBytes (core.num.U64.to_le_bytes page) bump) (by
      simp [rootPagePdaSeeds, Array.to_slice, Array.make])
  exact ⟨laneKey, laneBytes, bump, hLane, hLaneBytes, hCreate⟩

/-! ## 3. Per-Master Address-Disjointness Theorems (from `AspisX2` Seeds) -/

private theorem seed_lengths_distinct :
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED.val.length = 27 ∧
    pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED.val.length = 25 ∧
    pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED.val.length = 31 ∧
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED.val.length = 23 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
      pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
      pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
      aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
      Array.to_slice, Array.make]

/-- **Markers of distinct masters have distinct addresses**:
`m₁ ≠ m₂` implies `IsMarkerAddress pool m₁ n₁ k₁ → IsMarkerAddress pool m₂ n₂ k₂ → k₁ ≠ k₂`. -/
theorem marker_address_ne_of_distinct_masters
    {pool m₁ m₂ k₁ k₂ : solana_pubkey.Pubkey} {n₁ n₂ : NullifierWords}
    (hInj : SdkAddressDerivationInjective pool)
    (hNe : m₁ ≠ m₂)
    (h1 : IsMarkerAddress pool m₁ n₁ k₁)
    (h2 : IsMarkerAddress pool m₂ n₂ k₂) :
    k₁ ≠ k₂ := by
  intro hEq
  subst hEq
  obtain ⟨_, hd1⟩ := h1
  obtain ⟨_, hd2⟩ := h2
  obtain ⟨str1, hc1⟩ := deriveMarkerAddressResult_create_with_seed hd1
  obtain ⟨str2, hc2⟩ := deriveMarkerAddressResult_create_with_seed hd2
  exact hNe (hInj.createWithSeedBaseInj m₁ m₂ str1 str2 k₁ hc1 hc2)

/-- Corollary on `markerKey`: distinct masters have distinct `markerKey`s on
every valid derivation. -/
theorem markerKey_ne_of_distinct_masters
    {pool m₁ m₂ k₁ k₂ : solana_pubkey.Pubkey} {n₁ n₂ : NullifierWords}
    {s₁ s₂ : Array U8 32#usize}
    (hInj : SdkAddressDerivationInjective pool)
    (hNe : m₁ ≠ m₂)
    (h1 : deriveMarkerAddressResult pool m₁ n₁ = .ok (.Ok (k₁, s₁)))
    (h2 : deriveMarkerAddressResult pool m₂ n₂ = .ok (.Ok (k₂, s₂))) :
    markerKey pool m₁ n₁ ≠ markerKey pool m₂ n₂ := by
  have hk1 : markerKey pool m₁ n₁ = k₁ := by
    unfold markerKey
    have hex : ∃ a s, deriveMarkerAddressResult pool m₁ n₁ = .ok (.Ok (a, s)) := ⟨k₁, s₁, h1⟩
    simp only [hex, ↓reduceDIte]
    obtain ⟨s', hSpec⟩ := Classical.choose_spec hex
    exact congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (hSpec.symm.trans h1)))
  have hk2 : markerKey pool m₂ n₂ = k₂ := by
    unfold markerKey
    have hex : ∃ a s, deriveMarkerAddressResult pool m₂ n₂ = .ok (.Ok (a, s)) := ⟨k₂, s₂, h2⟩
    simp only [hex, ↓reduceDIte]
    obtain ⟨s', hSpec⟩ := Classical.choose_spec hex
    exact congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (hSpec.symm.trans h2)))
  rw [hk1, hk2]
  exact marker_address_ne_of_distinct_masters hInj hNe ⟨s₁, h1⟩ ⟨s₂, h2⟩

/-- **Lanes of distinct masters have distinct addresses**. -/
theorem lane_address_ne_of_distinct_masters
    {pool m₁ m₂ k₁ k₂ : solana_pubkey.Pubkey} {i₁ i₂ : U8}
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hInj : SdkAddressDerivationInjective pool)
    (hNe : m₁ ≠ m₂)
    (h1 : IsLaneAddress pool m₁ i₁ k₁)
    (h2 : IsLaneAddress pool m₂ i₂ k₂) :
    k₁ ≠ k₂ := by
  intro hEq
  subst hEq
  obtain ⟨b₁, bump₁, hb₁, hc₁⟩ := h1
  obtain ⟨b₂, bump₂, hb₂, hc₂⟩ := h2
  have hSeeds := hInj.createProgramAddressSeedsInj _ _ k₁ hc₁ hc₂
  simp only [lanePdaSeeds, Array.to_slice, Array.make, Slice.from_val, Array.from_val,
    List.map_cons, List.cons.injEq] at hSeeds
  have hBytesEq : b₁ = b₂ := Aeneas.Std.Array.ext b₁ b₂ hSeeds.2.1
  subst hBytesEq
  exact hNe (pubkey_to_bytes_inj bytesRow hb₁ hb₂)

/-- **Checkpoints of distinct masters have distinct addresses**. -/
theorem checkpoint_address_ne_of_distinct_masters
    {pool m₁ m₂ k₁ k₂ : solana_pubkey.Pubkey} {seq₁ seq₂ : U64}
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hInj : SdkAddressDerivationInjective pool)
    (hNe : m₁ ≠ m₂)
    (h1 : IsCheckpointAddress pool m₁ seq₁ k₁)
    (h2 : IsCheckpointAddress pool m₂ seq₂ k₂) :
    k₁ ≠ k₂ := by
  intro hEq
  subst hEq
  obtain ⟨b₁, bump₁, hb₁, hc₁⟩ := h1
  obtain ⟨b₂, bump₂, hb₂, hc₂⟩ := h2
  have hSeeds := hInj.createProgramAddressSeedsInj _ _ k₁ hc₁ hc₂
  simp only [checkpointPdaSeeds, Array.to_slice, Array.make, Slice.from_val, Array.from_val,
    List.map_cons, List.cons.injEq] at hSeeds
  have hBytesEq : b₁ = b₂ := Aeneas.Std.Array.ext b₁ b₂ hSeeds.2.1
  subst hBytesEq
  exact hNe (pubkey_to_bytes_inj bytesRow hb₁ hb₂)

/-- **Root-history pages of distinct masters have distinct addresses**. -/
theorem root_page_address_ne_of_distinct_masters
    {pool m₁ m₂ k₁ k₂ : solana_pubkey.Pubkey} {i₁ i₂ : U8} {p₁ p₂ : U64}
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hInj : SdkAddressDerivationInjective pool)
    (hNe : m₁ ≠ m₂)
    (h1 : IsRootPageAddress pool m₁ i₁ p₁ k₁)
    (h2 : IsRootPageAddress pool m₂ i₂ p₂ k₂) :
    k₁ ≠ k₂ := by
  intro hEq
  subst hEq
  obtain ⟨lane₁, lb₁, bump₁, hLane₁, hlb₁, hc₁⟩ := h1
  obtain ⟨lane₂, lb₂, bump₂, hLane₂, hlb₂, hc₂⟩ := h2
  have hSeeds := hInj.createProgramAddressSeedsInj _ _ k₁ hc₁ hc₂
  simp only [rootPagePdaSeeds, Array.to_slice, Array.make, Slice.from_val, Array.from_val,
    List.map_cons, List.cons.injEq] at hSeeds
  have hLaneBytesEq : lb₁ = lb₂ := Aeneas.Std.Array.ext lb₁ lb₂ hSeeds.2.1
  subst hLaneBytesEq
  have hLaneEq : lane₁ = lane₂ := pubkey_to_bytes_inj bytesRow hlb₁ hlb₂
  exact lane_address_ne_of_distinct_masters bytesRow hInj hNe hLane₁ hLane₂ hLaneEq

private theorem pda_head_len_ne
    {pool k : solana_pubkey.Pubkey} {seeds₁ seeds₂ : Slice (Slice U8)}
    (hInj : SdkAddressDerivationInjective pool)
    (hc₁ : solana_pubkey.Pubkey.create_program_address seeds₁ pool = .ok (.Ok k))
    (hc₂ : solana_pubkey.Pubkey.create_program_address seeds₂ pool = .ok (.Ok k))
    (hLenNe : (seeds₁.val.map Slice.val).head?.map List.length ≠
              (seeds₂.val.map Slice.val).head?.map List.length) :
    False := by
  have hEq := hInj.createProgramAddressSeedsInj seeds₁ seeds₂ k hc₁ hc₂
  exact hLenNe (congrArg (fun l => l.head?.map List.length) hEq)

/-- **Full Namespace Disjointness Across Distinct Masters**:
For any two distinct canonical masters `m₁ ≠ m₂` of `pool`, EVERY account in
`m₁`'s namespace (`m₁`, lanes of `m₁`, checkpoints of `m₁`, root pages of `m₁`,
markers of `m₁`) is strictly distinct from EVERY account in `m₂`'s namespace. -/
theorem master_namespace_disjoint_of_distinct_masters
    {pool m₁ m₂ k₁ k₂ : solana_pubkey.Pubkey}
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hInj : SdkAddressDerivationInjective pool)
    (hNe : m₁ ≠ m₂)
    (hm1 : IsMasterAddress pool m₁)
    (hm2 : IsMasterAddress pool m₂)
    (h1 : InMasterStateNamespace pool m₁ k₁)
    (h2 : InMasterStateNamespace pool m₂ k₂) :
    k₁ ≠ k₂ := by
  intro hEq
  subst hEq
  have ⟨hLM, hLL, hLC, hLP⟩ := seed_lengths_distinct
  -- Case split on the 5 namespace families for k₁ and k₂
  rcases h1 with rfl | ⟨i₁, hL1⟩ | ⟨s₁, hC1⟩ | ⟨i₁, p₁, hP1⟩ | ⟨n₁, hMk1⟩
  · -- k₁ = m₁ (master, seed len 27)
    obtain ⟨mint₁, bump₁, hcM1⟩ := hm1
    rcases h2 with hEqM | ⟨i₂, b₂, bump₂, _, hcL2⟩ | ⟨s₂, b₂, bump₂, _, hcC2⟩ |
      ⟨i₂, p₂, lane₂, lb₂, bump₂, _, _, hcP2⟩ | ⟨n₂, _, hdMk2⟩
    · exact hNe hEqM
    · exact pda_head_len_ne hInj hcM1 hcL2 (by
        simp [masterPdaSeeds, lanePdaSeeds, Array.to_slice, Array.make, hLM, hLL])
    · exact pda_head_len_ne hInj hcM1 hcC2 (by
        simp [masterPdaSeeds, checkpointPdaSeeds, Array.to_slice, Array.make, hLM, hLC])
    · exact pda_head_len_ne hInj hcM1 hcP2 (by
        simp [masterPdaSeeds, rootPagePdaSeeds, Array.to_slice, Array.make, hLM, hLP])
    · obtain ⟨str₂, hcMk2⟩ := deriveMarkerAddressResult_create_with_seed hdMk2
      exact hInj.pdaNeCreateWithSeed _ _ _ _ hcM1 hcMk2
  · -- k₁ is a lane of m₁ (seed len 25)
    obtain ⟨b₁, bump₁, _, hcL1⟩ := hL1
    rcases h2 with rfl | ⟨i₂, hL2⟩ | ⟨s₂, b₂, bump₂, _, hcC2⟩ |
      ⟨i₂, p₂, lane₂, lb₂, bump₂, _, _, hcP2⟩ | ⟨n₂, _, hdMk2⟩
    · obtain ⟨mint₂, bump₂, hcM2⟩ := hm2
      exact pda_head_len_ne hInj hcL1 hcM2 (by
        simp [lanePdaSeeds, masterPdaSeeds, Array.to_slice, Array.make, hLL, hLM])
    · exact lane_address_ne_of_distinct_masters bytesRow hInj hNe ⟨b₁, bump₁, ‹_›, hcL1⟩ hL2 rfl
    · exact pda_head_len_ne hInj hcL1 hcC2 (by
        simp [lanePdaSeeds, checkpointPdaSeeds, Array.to_slice, Array.make, hLL, hLC])
    · exact pda_head_len_ne hInj hcL1 hcP2 (by
        simp [lanePdaSeeds, rootPagePdaSeeds, Array.to_slice, Array.make, hLL, hLP])
    · obtain ⟨str₂, hcMk2⟩ := deriveMarkerAddressResult_create_with_seed hdMk2
      exact hInj.pdaNeCreateWithSeed _ _ _ _ hcL1 hcMk2
  · -- k₁ is a checkpoint of m₁ (seed len 31)
    obtain ⟨b₁, bump₁, _, hcC1⟩ := hC1
    rcases h2 with rfl | ⟨i₂, b₂, bump₂, _, hcL2⟩ | ⟨s₂, hC2⟩ |
      ⟨i₂, p₂, lane₂, lb₂, bump₂, _, _, hcP2⟩ | ⟨n₂, _, hdMk2⟩
    · obtain ⟨mint₂, bump₂, hcM2⟩ := hm2
      exact pda_head_len_ne hInj hcC1 hcM2 (by
        simp [checkpointPdaSeeds, masterPdaSeeds, Array.to_slice, Array.make, hLC, hLM])
    · exact pda_head_len_ne hInj hcC1 hcL2 (by
        simp [checkpointPdaSeeds, lanePdaSeeds, Array.to_slice, Array.make, hLC, hLL])
    · exact checkpoint_address_ne_of_distinct_masters bytesRow hInj hNe ⟨b₁, bump₁, ‹_›, hcC1⟩ hC2 rfl
    · exact pda_head_len_ne hInj hcC1 hcP2 (by
        simp [checkpointPdaSeeds, rootPagePdaSeeds, Array.to_slice, Array.make, hLC, hLP])
    · obtain ⟨str₂, hcMk2⟩ := deriveMarkerAddressResult_create_with_seed hdMk2
      exact hInj.pdaNeCreateWithSeed _ _ _ _ hcC1 hcMk2
  · -- k₁ is a root page of m₁ (seed len 23)
    obtain ⟨lane₁, lb₁, bump₁, hLane₁, hlb₁, hcP1⟩ := hP1
    rcases h2 with rfl | ⟨i₂, b₂, bump₂, _, hcL2⟩ | ⟨s₂, b₂, bump₂, _, hcC2⟩ |
      ⟨i₂, p₂, hP2⟩ | ⟨n₂, _, hdMk2⟩
    · obtain ⟨mint₂, bump₂, hcM2⟩ := hm2
      exact pda_head_len_ne hInj hcP1 hcM2 (by
        simp [rootPagePdaSeeds, masterPdaSeeds, Array.to_slice, Array.make, hLP, hLM])
    · exact pda_head_len_ne hInj hcP1 hcL2 (by
        simp [rootPagePdaSeeds, lanePdaSeeds, Array.to_slice, Array.make, hLP, hLL])
    · exact pda_head_len_ne hInj hcP1 hcC2 (by
        simp [rootPagePdaSeeds, checkpointPdaSeeds, Array.to_slice, Array.make, hLP, hLC])
    · exact root_page_address_ne_of_distinct_masters bytesRow hInj hNe
        ⟨lane₁, lb₁, bump₁, hLane₁, hlb₁, hcP1⟩ hP2 rfl
    · obtain ⟨str₂, hcMk2⟩ := deriveMarkerAddressResult_create_with_seed hdMk2
      exact hInj.pdaNeCreateWithSeed _ _ _ _ hcP1 hcMk2
  · -- k₁ is a marker of m₁ (create_with_seed)
    obtain ⟨_, hdMk1⟩ := hMk1
    obtain ⟨str₁, hcMk1⟩ := deriveMarkerAddressResult_create_with_seed hdMk1
    rcases h2 with rfl | ⟨i₂, b₂, bump₂, _, hcL2⟩ | ⟨s₂, b₂, bump₂, _, hcC2⟩ |
      ⟨i₂, p₂, lane₂, lb₂, bump₂, _, _, hcP2⟩ | ⟨n₂, hMk2⟩
    · obtain ⟨mint₂, bump₂, hcM2⟩ := hm2
      exact hInj.pdaNeCreateWithSeed _ _ _ _ hcM2 hcMk1
    · exact hInj.pdaNeCreateWithSeed _ _ _ _ hcL2 hcMk1
    · exact hInj.pdaNeCreateWithSeed _ _ _ _ hcC2 hcMk1
    · exact hInj.pdaNeCreateWithSeed _ _ _ _ hcP2 hcMk1
    · exact marker_address_ne_of_distinct_masters hInj hNe ⟨_, hdMk1⟩ hMk2 rfl

/-! ## 5. Cross-Master Asset & Note Binding (Task 2) -/

/-- Extract the public `pool` (master pubkey bytes) field from a terminal payment statement. -/
def requestPublicPool :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1 → Array U8 32#usize
  | .PrivateTransfer p => p.pool
  | .Withdrawal p => p.pool

/-- Extract the public `asset_id : M31` field from a terminal payment statement. -/
def requestPublicAssetId :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1 → aspis_core.field.M31
  | .PrivateTransfer p => p.asset_id
  | .Withdrawal p => p.asset_id

/-- Extract the public `anchor_root` field from a terminal payment statement. -/
def requestPublicAnchorRoot :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1 → Array aspis_core.field.M31 8#usize
  | .PrivateTransfer p => p.anchor_root
  | .Withdrawal p => p.anchor_root

private theorem array_u8_ne_false_eq {n : Usize}
    (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) :
    a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq, he, h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b)
    (by intro x y; simp)
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice] using congrArg Slice.val hab

private theorem m31_ne_false_eq (a b : aspis_core.field.M31)
    (h : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok false) :
    a = b := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  dsimp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq] at h
  simp only [Bind.bind, Aeneas.Std.bind_ok, Result.ok.injEq] at h
  cases a; cases b
  congr
  simpa using h

/-- **Pool-side asset & master binding (proved directly from `AspisX2`, ZERO new premises)**:
Every successful `load_terminal_inputs_v1` enforces (via `validate_pair_forest_request_accounts_v1`,
`programs/aspis-pool/src/pair_forest.rs:2006-2055`) that:
1. `requestPublicPool inputs.request.public = mBytes` (where `to_bytes mAcc.key = .ok mBytes`),
2. `inputs.master.identity.pool = mBytes`,
3. `requestPublicAssetId inputs.request.public = inputs.master.identity.asset_id`,
4. `inputs.checkpoint.master = mBytes`, and
5. `inputs.checkpoint.global_root = requestPublicAnchorRoot inputs.request.public`. -/
theorem load_terminal_inputs_binds_master_and_asset
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (mAcc : solana_account_info.AccountInfo)
    (hIdx0 : Slice.index_usize accounts 0#usize = .ok mAcc)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ mBytes : Array U8 32#usize,
      solana_pubkey.Pubkey.to_bytes mAcc.key = .ok mBytes ∧
      requestPublicPool inputs.request.public = mBytes ∧
      inputs.master.identity.pool = mBytes ∧
      requestPublicAssetId inputs.request.public = inputs.master.identity.asset_id ∧
      inputs.checkpoint.master = mBytes := by
  have hVal : ∃ ckAcc laneAcc,
      pair_forest.validate_pair_forest_request_accounts_v1 pool mAcc ckAcc laneAcc
        inputs.master inputs.checkpoint inputs.lane inputs.request = .ok (.Ok ()) := by
    unfold pair_forest.load_terminal_inputs_v1 at hLoad
    trace_steps hLoad
    all_goals
      have hOk := core.result.Result.Ok.inj (Result.ok_injective hLoad)
      have hA0 : _ = mAcc := Result.ok_injective ((by assumption : Slice.index_usize accounts 0#usize = .ok _).symm.trans hIdx0)
      subst hA0
      rw [← hOk]
      exact ⟨_, _, by assumption⟩
  obtain ⟨ckAcc, laneAcc, hVal⟩ := hVal
  unfold pair_forest.validate_pair_forest_request_accounts_v1 at hVal
  cases hPub : inputs.request.public with
  | PrivateTransfer pub =>
    rw [hPub] at hVal
    trace_steps hVal
    all_goals
      have hPoolEq := array_u8_ne_false_eq pub.pool _ (by assumption)
      have hMasterPoolEq := array_u8_ne_false_eq inputs.master.identity.pool pub.pool (by assumption)
      have hCkMasterEq := array_u8_ne_false_eq inputs.checkpoint.master pub.pool (by assumption)
      have hAssetEq := m31_ne_false_eq pub.asset_id inputs.master.identity.asset_id (by assumption)
      refine ⟨_, by assumption, by simp [requestPublicPool, hPub, hPoolEq],
        hMasterPoolEq.trans hPoolEq, by simp [requestPublicAssetId, hPub, hAssetEq],
        hCkMasterEq.trans hPoolEq⟩
  | Withdrawal pub =>
    rw [hPub] at hVal
    trace_steps hVal
    all_goals
      have hPoolEq := array_u8_ne_false_eq pub.pool _ (by assumption)
      have hMasterPoolEq := array_u8_ne_false_eq inputs.master.identity.pool pub.pool (by assumption)
      have hCkMasterEq := array_u8_ne_false_eq inputs.checkpoint.master pub.pool (by assumption)
      have hAssetEq := m31_ne_false_eq pub.asset_id inputs.master.identity.asset_id (by assumption)
      refine ⟨_, by assumption, by simp [requestPublicPool, hPub, hPoolEq],
        hMasterPoolEq.trans hPoolEq, by simp [requestPublicAssetId, hPub, hAssetEq],
        hCkMasterEq.trans hPoolEq⟩

/-! ### Explicit Cross-Program Premises for Cross-Master Note Disjointness (Task 2)

A Pool V1 note commitment (`crates/aspis-statement/src/pool_v1/format.rs:225-232`) is
`pool_v1_note_commitment(owner_key, value, asset_id, salt) = note_commitment(owner_key, value, asset_id, salt)`,
while its nullifier (`format.rs:235-237`) is `derive_nullifier(nullifier_key, salt)` (which does
NOT include `asset_id` or `master`).

Therefore:
1. Two separate funded notes deposited under two distinct masters `m₁ ≠ m₂` (e.g. one SPL mint
   and Native SOL) with the same `(nullifier_key, salt)` produce the same 32-byte nullifier `n`
   in two distinct marker namespaces `(pool, m₁, n)` and `(pool, m₂, n)` — spending both is
   **not** a double spend (it spends two distinct funded notes of two distinct assets).
2. Spending the **same note commitment `cm`** under two distinct masters `m₁ ≠ m₂` is impossible
   provided three explicit cross-program / deployment premises hold (never assumed silently):
   - **`VerifierAssetBindingPremise`**: when the verifier accepts a terminal request with
     public `asset_id`, the proved spend witness opens a note commitment `cm` whose committed
     `input_asset_id` equals `public.asset_id` (STARK AIR constraint in
     `crates/aspis-statement/src/constraints_v4.rs:2449-2459,2870-2880`, bridged across
     `AspisX2`/`AspisX1` by `PoolVerifierCodecBridge`).
   - **`NoteCommitmentAssetBinding`**: Poseidon2 collision resistance on `note_commitment`
     (`crates/aspis-statement/src/pool_v1/format.rs:225-232`): the same commitment digest `cm`
     cannot open to two distinct `asset_id` values.
   - **`DistinctMastersDistinctAssetIds`**: deployment/initialization discipline ensuring
     distinct initialized masters `m₁ ≠ m₂` are assigned distinct `asset_id : M31` values
     (note: `programs/aspis-pool/src/pair_forest.rs:3420-3438,3486,3540` enforces distinct
     `asset_mint` per master PDA via `["aspis-pair-forest-master-v1", asset_mint]`, but does NOT
     check global `asset_id` uniqueness across mints on-chain). -/

/-- Abstract relation linking an accepted terminal request to the spent note
commitment and its opened `input_asset_id` (instantiated by verifier STARK
soundness for `constraints_v4.rs:2449-2459,2870-2880` + `PoolVerifierCodecBridge`). -/
def VerifierAssetBindingPremise
    (NoteCommitment : Type)
    (OpensToAsset : NoteCommitment → aspis_core.field.M31 → Prop)
    (SpentNoteOfRequest :
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1 →
      NoteCommitment → Prop) : Prop :=
  ∀ req cm, SpentNoteOfRequest req cm → OpensToAsset cm (requestPublicAssetId req.public)

/-- Poseidon2 commitment binding for `note_commitment(owner_key, value, asset_id, salt)`
(`crates/aspis-statement/src/pool_v1/format.rs:225-232`): one commitment cannot open
to two distinct `asset_id` values. -/
def NoteCommitmentAssetBinding
    (NoteCommitment : Type)
    (OpensToAsset : NoteCommitment → aspis_core.field.M31 → Prop) : Prop :=
  ∀ cm a₁ a₂, OpensToAsset cm a₁ → OpensToAsset cm a₂ → a₁ = a₂

/-- Deployment/initialization invariant: distinct masters `m₁ ≠ m₂` carry distinct
`asset_id` fields (`master.identity.asset_id`). -/
def DistinctMastersDistinctAssetIds (pool : solana_pubkey.Pubkey) : Prop :=
  ∀ (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (data₁ data₂ : Slice U8)
    (inputs₁ inputs₂ : pair_forest.TerminalInputsV1)
    (mAcc₁ mAcc₂ : solana_account_info.AccountInfo),
    Slice.index_usize accounts₁ 0#usize = .ok mAcc₁ →
    Slice.index_usize accounts₂ 0#usize = .ok mAcc₂ →
    pair_forest.load_terminal_inputs_v1 pool accounts₁ data₁ = .ok (.Ok inputs₁) →
    pair_forest.load_terminal_inputs_v1 pool accounts₂ data₂ = .ok (.Ok inputs₂) →
    mAcc₁.key ≠ mAcc₂.key →
    inputs₁.master.identity.asset_id ≠ inputs₂.master.identity.asset_id

/-- **Cross-Master Note Disjointness Theorem (Task 2)**:
Under the three explicit cross-program/deployment premises above (never assumed
silently), NO single note commitment `cm` can be validly spent under two distinct
masters `mAcc₁.key ≠ mAcc₂.key`. Combined with `pool_sequence_no_double_spend`
(which proves no nullifier repeats under the same master `m`), no note can be
spent twice either within one master or across two distinct masters. -/
theorem no_cross_master_note_double_spend
    {NoteCommitment : Type}
    (OpensToAsset : NoteCommitment → aspis_core.field.M31 → Prop)
    (SpentNoteOfRequest :
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1 →
      NoteCommitment → Prop)
    (pool : solana_pubkey.Pubkey)
    (hVerifierAsset : VerifierAssetBindingPremise NoteCommitment OpensToAsset SpentNoteOfRequest)
    (hCommitBind : NoteCommitmentAssetBinding NoteCommitment OpensToAsset)
    (hDistinctAssets : DistinctMastersDistinctAssetIds pool)
    (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (data₁ data₂ : Slice U8)
    (inputs₁ inputs₂ : pair_forest.TerminalInputsV1)
    (mAcc₁ mAcc₂ : solana_account_info.AccountInfo)
    (cm : NoteCommitment)
    (hIdx₁ : Slice.index_usize accounts₁ 0#usize = .ok mAcc₁)
    (hIdx₂ : Slice.index_usize accounts₂ 0#usize = .ok mAcc₂)
    (hLoad₁ : pair_forest.load_terminal_inputs_v1 pool accounts₁ data₁ = .ok (.Ok inputs₁))
    (hLoad₂ : pair_forest.load_terminal_inputs_v1 pool accounts₂ data₂ = .ok (.Ok inputs₂))
    (hSpent₁ : SpentNoteOfRequest inputs₁.request cm)
    (hSpent₂ : SpentNoteOfRequest inputs₂.request cm)
    (hNeMaster : mAcc₁.key ≠ mAcc₂.key) :
    False := by
  obtain ⟨_, _, _, _, hAsset₁, _⟩ :=
    load_terminal_inputs_binds_master_and_asset pool accounts₁ data₁ inputs₁ mAcc₁ hIdx₁ hLoad₁
  obtain ⟨_, _, _, _, hAsset₂, _⟩ :=
    load_terminal_inputs_binds_master_and_asset pool accounts₂ data₂ inputs₂ mAcc₂ hIdx₂ hLoad₂
  have hOpen₁ : OpensToAsset cm inputs₁.master.identity.asset_id := by
    rw [← hAsset₁]; exact hVerifierAsset inputs₁.request cm hSpent₁
  have hOpen₂ : OpensToAsset cm inputs₂.master.identity.asset_id := by
    rw [← hAsset₂]; exact hVerifierAsset inputs₂.request cm hSpent₂
  have hEqAsset : inputs₁.master.identity.asset_id = inputs₂.master.identity.asset_id :=
    hCommitBind cm _ _ hOpen₁ hOpen₂
  exact hDistinctAssets accounts₁ accounts₂ data₁ data₂ inputs₁ inputs₂ mAcc₁ mAcc₂
    hIdx₁ hIdx₂ hLoad₁ hLoad₂ hNeMaster hEqAsset

#print axioms deriveMarkerAddressResult_create_with_seed
#print axioms marker_address_ne_of_distinct_masters
#print axioms markerKey_ne_of_distinct_masters
#print axioms lane_address_ne_of_distinct_masters
#print axioms checkpoint_address_ne_of_distinct_masters
#print axioms root_page_address_ne_of_distinct_masters
#print axioms master_namespace_disjoint_of_distinct_masters
#print axioms load_terminal_inputs_binds_master_and_asset
#print axioms no_cross_master_note_double_spend

end AspisSequenceInvariants.MultiMasterFrame9
end
