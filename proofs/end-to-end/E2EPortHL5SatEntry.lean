import E2EPortHL5SatPrim
/-! Link native account indices, signer inputs, and successful SDK calls to the chosen physical entry. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
open AspisRefine.State.Fold8 AspisSequenceInvariants.NativeBounds32
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def singleByte (x : U8) : Slice U8 := (Array.make 1#usize [x]).to_slice

def masterSeeds (mint : Array U8 32#usize) (bump : U8) : Signer :=
  (Array.make 3#usize [pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED, mint.to_slice, singleByte bump]).to_slice

def laneSeeds (master : Slice U8) (lane : Usize) (bump : U8) : Signer :=
  (Array.make 4#usize [pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED, master,
    singleByte (UScalar.cast UScalarTy.U8 lane), singleByte bump]).to_slice

def laneId (i : Fin 8) : Usize := Usize.ofNatCore i.val (by scalar_tac)
def laneIndex (i : Fin 8) : Usize :=
  Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX (laneId i)

namespace Nine

def atLane (n : Nine) (i : Fin 8) : Fixture :=
  n.lane (n.lanes[i.val]'(by rw [n.eight]; exact i.isLt))

theorem atLane_mem (n : Nine) (i : Fin 8) : n.atLane i ∈ n.jobs :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.getElem_mem (by rw [n.eight]; exact i.isLt), rfl⟩)

/-- View of one selected SDK input. The SDK's empty-data result is only
specified on this account. SDK success remains external. -/
structure Selected (n : Nine) (ac : Infos) (pa sy : AI) (cells : PoolCellBytes)
    (idx : Usize) (seed : Signer) (f : Fixture) (a : AI) : Prop where
  entry : Slice.index_usize ac idx = .ok a
  key : a.key = f.key
  clone : ∃ x, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a = .ok x
  lam : ∃ x, solana_account_info.AccountInfo.impl.lamports a = .ok x
  data : solana_account_info.AccountInfo.data_is_empty a = .ok (decide ((cells a.data).val = []))
  infos : n.infos f = accountArgs pa a sy
  signer : n.seeds f = seedArgs seed

/-- A native all-create plan with a previously initialized vault. The input
records owner, data and lamport observations at one actual root. Other
accounts retain their given states. The SDK checks and the plan are inputs. -/
structure Input (n : Nine) where
  root : Execution21
  accounts : Infos
  cells : PoolCellBytes
  lams : PoolCellLamports
  rent : solana_rent.Rent
  plan : pair_forest.InitializePlanV1
  pa : AI
  sy : AI
  va : AI
  ma : AI
  la : Fin 8 → AI
  bump : Fin 8 → U8
  mint : PK
  mintBytes : Array U8 32#usize
  masterRef : Slice U8
  decode : List U8 → Option (U64 × PK)
  checks : n.batch.Checks decode
  owners : EntryOwner8 accounts root.pre
  entryData : AspisContracts.EntryData cells accounts root
  entryLam : AspisContracts.EntryLamports lams accounts root
  carried : PoolLamportsCarried lams
  clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
  paAt : Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_PAYER_ACCOUNT_INDEX = .ok pa
  syAt : Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_SYSTEM_ACCOUNT_INDEX = .ok sy
  vaAt : Slice.index_usize accounts pair_forest.FOREST_NATIVE_INIT_VAULT_ACCOUNT_INDEX = .ok va
  paKey : pa.key = n.payer
  paFlags : Payer n.sys pa sy
  paClone : ∃ x, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone pa = .ok x
  syClone : ∃ x, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone sy = .ok x
  budget : (root.pre n.payer).copied_lamports = n.budget
  emptyTargets : ∀ f ∈ n.jobs, root.pre f.key = empty n.sys
  rentRead : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent)
  masterMinimum : RentAmount rent 384#usize n.masterRent
  laneMinimum : RentAmount rent 768#usize n.laneRent
  expected : plan.expected_master = n.master.val
  native : vault.NATIVE_SOL_ASSET_MINT = .ok mint
  mintRead : solana_pubkey.Pubkey.to_bytes mint = .ok mintBytes
  refRead : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref plan.expected_master = .ok masterRef
  masterPrep : plan.master_preparation = .CreateOrAllocateSystemOwned
  vaultPrep : plan.vault_preparation = .InitializedEmpty
  lanePrep : ∀ i, Array.index_usize plan.lane_preparations (laneId i) = .ok .CreateOrAllocateSystemOwned
  bumps : ∀ i, Array.index_usize plan.lane_bumps (laneId i) = .ok (bump i)
  masterInput : n.Selected accounts pa sy cells pair_forest.FOREST_MASTER_ACCOUNT_INDEX
    (masterSeeds mintBytes plan.master_bump) n.first ma
  laneInput : ∀ i, n.Selected accounts pa sy cells (laneIndex i)
    (laneSeeds masterRef (laneId i) (bump i)) (n.atLane i) (la i)

namespace Input
variable {n : Nine} (x : Input n)

theorem ready : n.batch.Ready x.root.pre n.jobs := by
  refine ⟨fun _ hm => hm, n.batch.distinct, ?_, ?_, x.emptyTargets⟩
  · change cost n.jobs ≤ (x.root.pre n.payer).copied_lamports.val
    rw [x.budget]; exact n.batch.enough
  · change (x.root.pre n.payer).copied_owner = n.sys
    rw [← x.paKey, ← x.owners _ _ x.paAt]; exact x.paFlags.paOwn

theorem slot {idx nb : Usize} {a : AI} {seed : Signer} {f : Fixture}
    (hf : f ∈ n.jobs) (h : n.Selected x.accounts x.pa x.sy x.cells idx seed f a)
    (hdim : UScalar.cast UScalarTy.U64 nb = f.space) (hmin : RentAmount x.rent nb f.funding)
    (L : List (CallRecord RS)) :
    processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) ((), L)
      x.pa n.sys a x.sy nb n.pool seed =
      .ok (.Ok (n.sys, f.fresh), ((), L ++ [f.recOA (n.infos f) (n.seeds f)])) := by
  have e := x.emptyTargets f hf
  have ho := x.owners _ _ h.entry
  have ed := x.entryData _ _ h.entry
  have el := x.entryLam _ _ h.entry
  rw [h.key, e] at ho ed el
  have he : solana_account_info.AccountInfo.data_is_empty a = .ok true := by
    rw [h.data, ed]
    have hzero : (empty n.sys).copied_data.deref.val = [] := n.first.before_empty f.key
    rw [hzero]; simp
  obtain ⟨z, hz⟩ := h.lam
  have hzero : z = 0#u64 := (x.carried a z hz).trans el
  subst z
  obtain ⟨hs, hp, hk⟩ := n.batch.same f hf
  exact primitive (b := n.batch) hs hp (x.paKey.trans hk.symm) h.key hdim x.rentRead
    (fresh_amount x.paFlags hmin ho he hz)
    (clones_of_success x.clone x.paClone) (clones_of_success x.clone h.clone)
    (clones_of_success x.clone x.syClone) h.infos h.signer hf x.checks L

theorem lane (i : Fin 8) (L : List (CallRecord RS)) :
    pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
      x.plan (laneId i) (some n.sys) ((), L) =
      .ok (.Ok (some n.sys, some (n.atLane i).fresh),
        ((), L ++ [(n.atLane i).recOA (n.infos (n.atLane i)) (n.seeds (n.atLane i))])) := by
  have hs := x.slot (nb := 768#usize) (n.atLane_mem i) (x.laneInput i)
    (by apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl) x.laneMinimum L
  have hai := (x.laneInput i).entry
  unfold laneIndex at hai
  unfold pair_forest.create_native_initialize_lane_if_needed_v1
  simp only [x.lanePrep i, bind_ok, processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq,
    decide_true, ↓reduceIte, lift, x.bumps i, x.refRead, x.paAt, pair_forest.initialize_payer_owner_v1,
    hai, x.syAt, AspisE2E.LeafTreeCore.lane_bytes_const_768]
  unfold laneSeeds singleByte at hs
  rw [hs]
  simp only [bind_ok, Aeneas.Std.uncurry, core.result.Result.Insts.CoreOpsTry.branch]

#print axioms ready
#print axioms lane
end Input
end Nine
end AspisE2E.PortH.L5.Sat
