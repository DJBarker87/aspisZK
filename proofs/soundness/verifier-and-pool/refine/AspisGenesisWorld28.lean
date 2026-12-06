import AspisGenesisWrite28

/-! Round 28, item (h), part 1. The physical world of the genesis execution
with the program-owned zeroed page: entry state from the ten supplied accounts,
the Token settlement post-state, the lane write and the page-prefix write; the
source-site uniqueness; the source-supplied occurrence AtSuccessfulSites26;
the handler composition. Reuses the eight-account physical definitions
(InfoCopy10, CopiesPost10, SourceCopy10, VaultCopy10, Splice10, write_joint10,
copy_joint10) on the eight-account view. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Entry state reconstructed from the ten supplied infos; the background bank
is arbitrary. Key distinctness is a domain condition. -/
def EntryWorld28 (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState) :
    PhysicalAccountState := fun key =>
  if h : ∃ i : Fin 10, (a i.val).key = key then InfoCopy10 cells lamports (a (Classical.choose h).val) else rest key

theorem entry_world_at28 (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (i : Nat) (hi : i < 10) :
    EntryWorld28 a cells lamports rest (a i).key = InfoCopy10 cells lamports (a i) := by
  unfold EntryWorld28
  split
  next h =>
    have eq : (Classical.choose h).val = i :=
      d _ _ (Classical.choose h).isLt hi (Classical.choose_spec h)
    rw [eq]
  next h => exact False.elim (h ⟨⟨i,hi⟩,rfl⟩)

theorem entry_selected28 (a : Nat → solana_account_info.AccountInfo)
    (i : Usize) (b : solana_account_info.AccountInfo)
    (member : Slice.index_usize (Entry28 a) i = .ok b) : ∃ j : Fin 10, b = a j.val := by
  have bound : i.val < 10 := by
    by_contra hn
    have h : ¬ i.val < (Entry28 a).val.length := by simpa [Entry28] using hn
    simp [Slice.index_usize,h] at member
  interval_cases hi : i.val <;>
    simp [Slice.index_usize,Entry28,hi] at member
  all_goals first
    | exact ⟨0,member.symm⟩ | exact ⟨1,member.symm⟩ | exact ⟨2,member.symm⟩
    | exact ⟨3,member.symm⟩ | exact ⟨4,member.symm⟩ | exact ⟨5,member.symm⟩
    | exact ⟨6,member.symm⟩ | exact ⟨7,member.symm⟩ | exact ⟨8,member.symm⟩ | exact ⟨9,member.symm⟩

theorem entry_world_rows28 (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (after : PhysicalAccountState) (body : Execution21) :
    let root := Execution21.call ix (Entry28 a) [] (EntryWorld28 a cells lamports rest) after true body
    AspisContracts.EntryData cells (Entry28 a) root ∧
    AspisContracts.EntryLamports lamports (Entry28 a) root ∧
    AspisContracts.EntryOwner (Entry28 a) root := by
  dsimp only
  have atEntry := entry_world_at28 a d cells lamports rest
  refine ⟨?_,?_,?_⟩
  all_goals intro i x member; obtain ⟨j,rfl⟩ := entry_selected28 a i x member
  · change cells (a j.val).data = (EntryWorld28 a cells lamports rest (a j.val).key).copied_data.deref
    rw [atEntry j.val j.isLt]; simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  · change lamports (a j.val).lamports = (EntryWorld28 a cells lamports rest (a j.val).key).copied_lamports
    rw [atEntry j.val j.isLt]; rfl
  · change (EntryWorld28 a cells lamports rest (a j.val).key).copied_owner = _
    rw [atEntry j.val j.isLt]; rfl

theorem metadata28 (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (lengths : ∀ j, j < 10 → solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, j < 10 → solana_account_info.AccountInfo.data_is_empty (a j) =
      .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, j < 10 → solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) :
    ReadMetadata10 cells lamports (Entry28 a) := by
  intro i x member
  obtain ⟨j,rfl⟩ := entry_selected28 a i x member
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have eq := Result.ok_injective (hn.symm.trans (lengths j.val j.isLt))
    rw [eq]; simp [Slice.len]
  · intro b hb
    exact Result.ok_injective (hb.symm.trans (empty j.val j.isLt))
  · intro n hn
    exact Result.ok_injective (hn.symm.trans (balances j.val j.isLt))

/-- The Token settlement post-state on the eight-account view. -/
def CpiAfter28 (token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (sourceHead vaultHead : Array U8 64#usize) : PhysicalAccountState :=
  CopiesPost10 (View8 a) (EntryWorld28 a cells lamports rest)
    (SourceCopy10 token (View8 a) cells lamports base sourceHead)
    (VaultCopy10 token (View8 a) cells lamports base vaultHead)

def LaneAfter28 (token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (sourceHead vaultHead : Array U8 64#usize)
    (next : Array U8 768#usize) : PhysicalAccountState :=
  Splice10 (a 1) 0#usize 768#usize (Array.to_slice next) (CpiAfter28 token a cells lamports base rest sourceHead vaultHead)

def PageAfter28 (token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (sourceHead vaultHead : Array U8 64#usize)
    (next : Array U8 768#usize) (prefixBytes : Array U8 128#usize) : PhysicalAccountState :=
  Splice10 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes)
    (LaneAfter28 token a cells lamports base rest sourceHead vaultHead next)

/-- Entry instruction: the Pool program with the ten supplied metas. -/
def EntryInstruction28 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) :
    solana_instruction.Instruction :=
  { program_id := pool
    accounts := ⟨Array.to_slice (Array.make 10#usize
      [⟨(a 0).key,(a 0).is_signer,(a 0).is_writable⟩,
       ⟨(a 1).key,(a 1).is_signer,(a 1).is_writable⟩,
       ⟨(a 2).key,(a 2).is_signer,(a 2).is_writable⟩,
       ⟨(a 3).key,(a 3).is_signer,(a 3).is_writable⟩,
       ⟨(a 4).key,(a 4).is_signer,(a 4).is_writable⟩,
       ⟨(a 5).key,(a 5).is_signer,(a 5).is_writable⟩,
       ⟨(a 6).key,(a 6).is_signer,(a 6).is_writable⟩,
       ⟨(a 7).key,(a 7).is_signer,(a 7).is_writable⟩,
       ⟨(a 8).key,(a 8).is_signer,(a 8).is_writable⟩,
       ⟨(a 9).key,(a 9).is_signer,(a 9).is_writable⟩])⟩
    data := ⟨OneData10⟩ }

/-- The execution tree of the genesis deposit with the program-owned zeroed
preparation: Token call, then the lane write, then the page-prefix write. -/
def GenesisRoot28 (pool token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (sourceHead vaultHead : Array U8 64#usize)
    (next : Array U8 768#usize) (prefixBytes : Array U8 128#usize) : Execution21 :=
  let b := EntryWorld28 a cells lamports rest
  let c := CpiAfter28 token a cells lamports base rest sourceHead vaultHead
  let w1 := LaneAfter28 token a cells lamports base rest sourceHead vaultHead next
  let w2 := PageAfter28 token a cells lamports base rest sourceHead vaultHead next prefixBytes
  .call (EntryInstruction28 pool a) (Entry26 (layout26 .genesis) a) [] b w2 true
    (Body26 [] (.call (Plan14 token (View8 a)).instruction (Settle26 (layout26 .genesis) a) [(a 5).key] b c true (.atom b c))
      (.seq (.atom c w1) (.atom w1 w2)))

/-- Source candidates at this ONE genesis execution cannot disagree. -/
theorem source_sites_unique28 (pool : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo) (data : Slice U8)
    (i j : pair_forest.DepositInputsV1) (p q : processor.FreshPdaPreparationV1) (u v : U8)
    (x y : vault.LegacyDepositTransferPlanV1) (s t : Slice U8)
    (one : SourceSites26 pool .genesis a data i p u x s)
    (two : SourceSites26 pool .genesis a data j q v y t) :
    i = j ∧ p = q ∧ u = v ∧ x = y ∧ s = t := by
  obtain ⟨load1,select1,plan1,bytes1,prefix1,eq1⟩ := one
  obtain ⟨load2,select2,plan2,bytes2,prefix2,eq2⟩ := two
  have ij := core.result.Result.Ok.inj (Result.ok_injective (load1.symm.trans load2))
  subst j
  have selected := core.result.Result.Ok.inj (Result.ok_injective (select1.symm.trans select2))
  have mode := congrArg Prod.fst selected
  have hm := pair_forest.PairForestDepositPageModeV1.FreshGenesis.inj mode
  obtain ⟨pq,uv⟩ := hm
  subst q; subst v
  obtain ⟨r1, p1⟩ := plan1
  obtain ⟨r2, p2⟩ := plan2
  rw [plan_deposit_spl_rent_indep _ _ _ _ _ r2 r1] at p2
  have xy := pair_forest.DepositTransferPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective (p1.symm.trans p2)))
  subst y
  have bb := Result.ok_injective (prefix1.symm.trans prefix2)
  subst bytes2
  rw [eq1,eq2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem handler_genesis28 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
    (load : pair_forest.load_deposit_inputs_v1 pool (Entry28 a) data = .ok (.Ok inputs))
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (select : pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence false = .ok (.Ok (.FreshGenesis .ProgramOwnedZeroed bump,3#usize,10#usize)))
    (planOk : pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false rent = .ok (.Ok (.Spl plan)))
    (prepare : pair_forest.prepare_deposit_writable_page_v1 inst pool (Entry28 a) (a 1) (a 2)
      (.FreshGenesis .ProgramOwnedZeroed bump) false 3#usize rent runtime = .ok (.Ok (2#usize,none,none),runtime))
    (settle : pair_forest.settle_deposit_transfer_v1 inst pool runtime (Entry28 a) 3#usize (.Spl plan) =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_deposit_accounts_v1 (Entry28 a) 2#usize none
      (.FreshGenesis .ProgramOwnedZeroed bump) inputs = .ok (.Ok ())) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool (Entry28 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
  simp only [load,bind_ok]
  simp only [entry28_lane,entry28_page,notNative,bind_ok,select]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [planOk]
  simp only [bind_ok]
  rw [prepare]
  simp only [bind_ok,pair_forest.adjust_deposit_transfer_plan_v1]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [settle]
  simp only [bind_ok]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [writes]
  simp only [bind_ok]

#print axioms entry_world_at28
#print axioms entry_selected28
#print axioms entry_world_rows28
#print axioms metadata28
#print axioms source_sites_unique28
#print axioms handler_genesis28
end AspisRefine.BorrowFix28
end
