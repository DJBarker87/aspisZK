import AspisRolloverWrite30

/-! Round 30. The physical world of the rollover execution with the System
create call: entry state from the eleven supplied accounts, the state after the
System call (page created, payer debited), the Token settlement post-state, the
lane write and the page-prefix write; the source-site uniqueness; the handler
composition. Reuses the eight-account physical definitions (InfoCopy10,
CopiesPost10, SourceCopy10, VaultCopy10, Splice10, write_joint10, copy_joint10)
on the eight-account view `V`, whose window entries are entries 4 to 8. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Entry state reconstructed from the eleven supplied infos; the background bank
is arbitrary. Key distinctness is a domain condition. -/
def EntryWorld30 (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState) :
    PhysicalAccountState := fun key =>
  if h : ∃ i : Fin 11, (a i.val).key = key then InfoCopy10 cells lamports (a (Classical.choose h).val) else rest key

theorem entry_world_at30 (a : Nat → solana_account_info.AccountInfo) (d : Distinct30 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (i : Nat) (hi : i < 11) :
    EntryWorld30 a cells lamports rest (a i).key = InfoCopy10 cells lamports (a i) := by
  unfold EntryWorld30
  split
  next h =>
    have eq : (Classical.choose h).val = i :=
      d _ _ (Classical.choose h).isLt hi (Classical.choose_spec h)
    rw [eq]
  next h => exact False.elim (h ⟨⟨i,hi⟩,rfl⟩)

theorem entry_selected30 (a : Nat → solana_account_info.AccountInfo)
    (i : Usize) (b : solana_account_info.AccountInfo)
    (member : Slice.index_usize (Entry30 a) i = .ok b) : ∃ j : Fin 11, b = a j.val := by
  have bound : i.val < 11 := by
    by_contra hn
    have h : ¬ i.val < (Entry30 a).val.length := by simpa [Entry30] using hn
    simp [Slice.index_usize,h] at member
  interval_cases hi : i.val <;>
    simp [Slice.index_usize,Entry30,hi] at member
  all_goals first
    | exact ⟨0,member.symm⟩ | exact ⟨1,member.symm⟩ | exact ⟨2,member.symm⟩
    | exact ⟨3,member.symm⟩ | exact ⟨4,member.symm⟩ | exact ⟨5,member.symm⟩
    | exact ⟨6,member.symm⟩ | exact ⟨7,member.symm⟩ | exact ⟨8,member.symm⟩ | exact ⟨9,member.symm⟩ | exact ⟨10,member.symm⟩

theorem entry_world_rows30 (a : Nat → solana_account_info.AccountInfo) (d : Distinct30 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (after : PhysicalAccountState) (body : Execution21) :
    let root := Execution21.call ix (Entry30 a) [] (EntryWorld30 a cells lamports rest) after true body
    AspisContracts.EntryData cells (Entry30 a) root ∧
    AspisContracts.EntryLamports lamports (Entry30 a) root ∧
    AspisContracts.EntryOwner (Entry30 a) root := by
  dsimp only
  have atEntry := entry_world_at30 a d cells lamports rest
  refine ⟨?_,?_,?_⟩
  all_goals intro i x member; obtain ⟨j,rfl⟩ := entry_selected30 a i x member
  · change cells (a j.val).data = (EntryWorld30 a cells lamports rest (a j.val).key).copied_data.deref
    rw [atEntry j.val j.isLt]; simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  · change lamports (a j.val).lamports = (EntryWorld30 a cells lamports rest (a j.val).key).copied_lamports
    rw [atEntry j.val j.isLt]; rfl
  · change (EntryWorld30 a cells lamports rest (a j.val).key).copied_owner = _
    rw [atEntry j.val j.isLt]; rfl

theorem metadata30 (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (lengths : ∀ j, j < 11 → solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, j < 11 → solana_account_info.AccountInfo.data_is_empty (a j) =
      .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, j < 11 → solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) :
    ReadMetadata10 cells lamports (Entry30 a) := by
  intro i x member
  obtain ⟨j,rfl⟩ := entry_selected30 a i x member
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have eq := Result.ok_injective (hn.symm.trans (lengths j.val j.isLt))
    rw [eq]; simp [Slice.len]
  · intro b hb
    exact Result.ok_injective (hb.symm.trans (empty j.val j.isLt))
  · intro n hn
    exact Result.ok_injective (hn.symm.trans (balances j.val j.isLt))


/-- The data of one rollover execution tree: supplied accounts, the plan/settlement
view `V`, the cell tables, the background bank, the created page and amounts,
and the images and instruction. -/
structure Ctx30 where
  pool : solana_pubkey.Pubkey
  token : solana_pubkey.Pubkey
  a : Nat → solana_account_info.AccountInfo
  V : Fin 8 → solana_account_info.AccountInfo
  cells : PoolCellBytes
  lamports : PoolCellLamports
  base : account_write.AccountCopyV1
  rest : PhysicalAccountState
  lam : U64
  required : U64
  sourceHead : Array U8 64#usize
  vaultHead : Array U8 64#usize
  next : Array U8 768#usize
  prefixBytes : Array U8 96#usize
  ix : solana_instruction.Instruction

/-- The view window is the Token window of the entry table. -/
def Window30 (a : Nat → solana_account_info.AccountInfo) (V : Fin 8 → solana_account_info.AccountInfo) : Prop :=
  V 3 = a 4 ∧ V 4 = a 5 ∧ V 5 = a 6 ∧ V 6 = a 7 ∧ V 7 = a 8

def b30 (c : Ctx30) : PhysicalAccountState := EntryWorld30 c.a c.cells c.lamports c.rest

/-- State after the System call: the page created, the payer debited. -/
def b'30 (c : Ctx30) : PhysicalAccountState := fun key =>
  if key = (c.a 3).key then CreatedPage30 c.pool c.lam
  else if key = (c.a 9).key then
    {b30 c key with copied_lamports := U64.wrapping_sub (b30 c key).copied_lamports c.required}
  else b30 c key

def c30 (c : Ctx30) : PhysicalAccountState :=
  CopiesPost10 c.V (b'30 c) (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)

def w1_30 (c : Ctx30) : PhysicalAccountState :=
  Splice10 (c.a 1) 0#usize 768#usize (Array.to_slice c.next) (c30 c)

def w2_30 (c : Ctx30) : PhysicalAccountState :=
  Splice10 (c.a 3) 0#usize 96#usize (Array.to_slice c.prefixBytes) (w1_30 c)

/-- Entry instruction: the Pool program with the eleven supplied metas. -/
def EntryInstruction30 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo) :
    solana_instruction.Instruction :=
  { program_id := pool
    accounts := ⟨Array.to_slice (Array.make 11#usize
      [⟨(a 0).key,(a 0).is_signer,(a 0).is_writable⟩,
       ⟨(a 1).key,(a 1).is_signer,(a 1).is_writable⟩,
       ⟨(a 2).key,(a 2).is_signer,(a 2).is_writable⟩,
       ⟨(a 3).key,(a 3).is_signer,(a 3).is_writable⟩,
       ⟨(a 4).key,(a 4).is_signer,(a 4).is_writable⟩,
       ⟨(a 5).key,(a 5).is_signer,(a 5).is_writable⟩,
       ⟨(a 6).key,(a 6).is_signer,(a 6).is_writable⟩,
       ⟨(a 7).key,(a 7).is_signer,(a 7).is_writable⟩,
       ⟨(a 8).key,(a 8).is_signer,(a 8).is_writable⟩,
       ⟨(a 9).key,(a 9).is_signer,(a 9).is_writable⟩,
       ⟨(a 10).key,(a 10).is_signer,(a 10).is_writable⟩])⟩
    data := ⟨OneData10⟩ }

def sysCall30 (c : Ctx30) : Execution21 :=
  .call c.ix (SystemInfos26 (layout26 .rollover) c.a) [(c.a 9).key,(c.a 3).key] (b30 c) (b'30 c) true
    (.atom (b30 c) (b'30 c))

def tokenCall30 (c : Ctx30) : Execution21 :=
  .call (Plan14 c.token c.V).instruction (Settle26 (layout26 .rollover) c.a) [(c.a 6).key] (b'30 c) (c30 c) true
    (.atom (b'30 c) (c30 c))

/-- The execution tree of the rollover deposit: System create call, Token call,
the lane write, the page-prefix write. -/
def RolloverRoot30 (c : Ctx30) : Execution21 :=
  .call (EntryInstruction30 c.pool c.a) (Entry26 (layout26 .rollover) c.a) [] (b30 c) (w2_30 c) true
    (Body26 [sysCall30 c] (tokenCall30 c) (.seq (.atom (c30 c) (w1_30 c)) (.atom (w1_30 c) (w2_30 c))))

/-- Source candidates at this ONE rollover execution cannot disagree. -/
theorem source_sites_unique30 (pool : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo) (data : Slice U8)
    (i j : pair_forest.DepositInputsV1) (p q : processor.FreshPdaPreparationV1) (u v : U8)
    (x y : vault.LegacyDepositTransferPlanV1) (s t : Slice U8)
    (one : SourceSites26 pool .rollover a data i p u x s)
    (two : SourceSites26 pool .rollover a data j q v y t) :
    i = j ∧ p = q ∧ u = v ∧ x = y ∧ s = t := by
  obtain ⟨load1,next1,select1,plan1,bytes1,prefix1,eq1⟩ := one
  obtain ⟨load2,next2,select2,plan2,bytes2,prefix2,eq2⟩ := two
  have ij := core.result.Result.Ok.inj (Result.ok_injective (load1.symm.trans load2))
  subst j
  have selected := core.result.Result.Ok.inj (Result.ok_injective (select1.symm.trans select2))
  have mode := congrArg Prod.fst selected
  have hm := pair_forest.PairForestDepositPageModeV1.FreshRollover.inj mode
  obtain ⟨pq,nn,uv⟩ := hm
  subst q; subst v; subst nn
  obtain ⟨r1, p1⟩ := plan1
  obtain ⟨r2, p2⟩ := plan2
  rw [plan_deposit_spl_rent_indep _ _ _ _ _ r2 r1] at p2
  have xy := pair_forest.DepositTransferPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective (p1.symm.trans p2)))
  subst y
  have bb := Result.ok_injective (prefix1.symm.trans prefix2)
  subst bytes2
  rw [eq1,eq2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem handler_rollover30 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtime1 runtimeOut : R)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
    (created : Usize)
    (load : pair_forest.load_deposit_inputs_v1 pool (Entry30 a) data = .ok (.Ok inputs))
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (select : pair_forest.select_deposit_page_mode_v1 pool (Entry30 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump,4#usize,11#usize)))
    (planOk : pair_forest.plan_deposit_transfer_v1 pool (Entry30 a) inputs 4#usize 11#usize false rent = .ok (.Ok (.Spl plan)))
    (prepare : pair_forest.prepare_deposit_writable_page_v1 inst pool (Entry30 a) (a 1) (a 2)
      (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump) false 4#usize rent runtime =
      .ok (.Ok (3#usize,some created,none),runtime1))
    (settle : pair_forest.settle_deposit_transfer_v1 inst pool runtime1 (Entry30 a) 4#usize (.Spl plan) =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_deposit_accounts_v1 (Entry30 a) 3#usize (some created)
      (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 bump) inputs = .ok (.Ok ())) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool (Entry30 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
  simp only [load,bind_ok]
  simp only [entry30_lane,entry30_page,notNative,bind_ok,select]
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

#print axioms entry_world_at30
#print axioms entry_selected30
#print axioms entry_world_rows30
#print axioms metadata30
#print axioms source_sites_unique30
#print axioms handler_rollover30
end AspisRefine.BorrowFix30
end
