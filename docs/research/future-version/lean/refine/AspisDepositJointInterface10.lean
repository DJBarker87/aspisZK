import AspisDepositLayer1Statement10
import AspisBorrowChangingFixture1
import AspisAmountOccurrenceFixtures3

/-! One-execution, real-width interface witness. This is intentionally not
called a handler satisfier: SourceSites10/AtSuccessfulSites10 and the emitted
handler-success equation still require the source composition described in
the record. No unreachable copy boundary is used in these local proofs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix10
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix2 AspisRefine.BorrowFix3
open AspisRefine.Pool.VaultCons
attribute [local instance] Classical.propDecidable

/-- No dependence on a global physical snapshot. -/
def InfoCopy10 (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (a : solana_account_info.AccountInfo) : account_write.AccountCopyV1 :=
  ⟨a.owner,lamports a.lamports,⟨cells a.data⟩⟩

/-- Reconstruct one entry state from the supplied eight infos. Key uniqueness
is a source domain condition, not a claim about equality of opaque Rc cells. -/
def EntryState10 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) : PhysicalAccountState := fun key =>
  if h : ∃ i, (a i).key = key then InfoCopy10 cells lamports (a (Classical.choose h)) else base

theorem entry_state_at10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (i : Fin 8) :
    EntryState10 a cells lamports base (a i).key = InfoCopy10 cells lamports (a i) := by
  unfold EntryState10
  split
  next h =>
    have eq : Classical.choose h = i := unique (Classical.choose_spec h)
    rw [eq]
  next h => exact False.elim (h ⟨i,rfl⟩)

theorem entry_selected10 (a : Fin 8 → solana_account_info.AccountInfo)
    (i : Usize) (b : solana_account_info.AccountInfo)
    (member : Slice.index_usize (EntrySlice10 a) i = .ok b) : ∃ j : Fin 8, b = a j := by
  have bound : i.val < 8 := by
    by_contra hn
    have h : ¬ i.val < (EntrySlice10 a).val.length := by simpa [EntrySlice10] using hn
    simp [Slice.index_usize,h] at member
  interval_cases hi : i.val <;>
    simp [Slice.index_usize,EntrySlice10,hi] at member
  all_goals first
    | exact ⟨0,member.symm⟩ | exact ⟨1,member.symm⟩ | exact ⟨2,member.symm⟩
    | exact ⟨3,member.symm⟩ | exact ⟨4,member.symm⟩ | exact ⟨5,member.symm⟩
    | exact ⟨6,member.symm⟩ | exact ⟨7,member.symm⟩

/-- ALL three entry rows hold jointly, for every supplied real-width slice.
No SDK handle, successful borrow, or owner/data equation is fabricated. -/
theorem entry_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (after : PhysicalAccountState) (body : Execution21) :
    let b := EntryState10 a cells lamports base
    let root := Execution21.call ix (EntrySlice10 a) [] b after true body
    AspisContracts.EntryData cells (EntrySlice10 a) root ∧
    AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
    AspisContracts.EntryOwner (EntrySlice10 a) root := by
  dsimp only
  have atEntry := entry_state_at10 a unique cells lamports base
  refine ⟨?_,?_,?_⟩
  all_goals intro i x member; obtain ⟨j,rfl⟩ := entry_selected10 a i x member
  · change cells (a j).data = (EntryState10 a cells lamports base (a j).key).copied_data.deref
    rw [atEntry j]; simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  · change lamports (a j).lamports = (EntryState10 a cells lamports base (a j).key).copied_lamports
    rw [atEntry j]; rfl
  · change (EntryState10 a cells lamports base (a j).key).copied_owner = _
    rw [atEntry j]; rfl

/-- Explicit successful SDK metadata observations suffice for the S2 row.
They are not assumptions about a second execution or a second snapshot. -/
theorem metadata_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (lengths : ∀ j, solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, solana_account_info.AccountInfo.data_is_empty (a j) =
      .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) :
    ReadMetadata10 cells lamports (EntrySlice10 a) := by
  intro i x member
  obtain ⟨j,rfl⟩ := entry_selected10 a i x member
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have eq := Result.ok_injective (hn.symm.trans (lengths j))
    rw [eq]; simp [Slice.len]
  · intro b hb
    exact Result.ok_injective (hb.symm.trans (empty j))
  · intro n hn
    exact Result.ok_injective (hn.symm.trans (balances j))

/-- Total mathematical splice with a bounded fallback on invalid ranges.
The successful checked-write row never takes the fallback. -/
def Splice10 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) : PhysicalAccountState := fun key =>
  let xs := (before key).copied_data.deref.val.take start.val ++ bytes.val ++
    (before key).copied_data.deref.val.drop stop.val
  if key = a.key then
    if h : xs.length ≤ Usize.max then {before key with copied_data := ⟨Slice.from xs h⟩}
    else before key
  else before key

theorem write_joint10 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) :
    WriteAt10 a start stop bytes before (Splice10 a start stop bytes before) := by
  intro ordered sized fits _
  have length := (before a.key).copied_data.deref.property
  have bounded : ((before a.key).copied_data.deref.val.take start.val ++ bytes.val ++
      (before a.key).copied_data.deref.val.drop stop.val).length ≤ Usize.max := by
    simp only [List.length_append,List.length_take,List.length_drop]
    omega
  have postAt : Splice10 a start stop bytes before a.key =
      {before a.key with copied_data := ⟨Slice.from
        ((before a.key).copied_data.deref.val.take start.val ++ bytes.val ++
          (before a.key).copied_data.deref.val.drop stop.val) bounded⟩} := by
    unfold Splice10
    rw [if_pos rfl,dif_pos bounded]
  refine ⟨?_,?_,?_,?_⟩
  · rw [postAt]
  · rw [postAt]
  · rw [postAt]
    simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  · intro key different
    simp [Splice10,different]

theorem slice_widths10 (a : Fin 8 → solana_account_info.AccountInfo) :
    (EntrySlice10 a).val.length = 8 ∧ (TokenSlice10 a).val.length = 5 ∧
    (SettlementSlice10 a).val.length = 5 ∧
    Slice.index_usize (SettlementSlice10 a) 0#usize = .ok (a 4) ∧
    Slice.index_usize (SettlementSlice10 a) 2#usize = .ok (a 6) := by
  simp [EntrySlice10,TokenSlice10,SettlementSlice10,Slice.index_usize]

/-- The copy boundary is ACTUALLY linked to the opaque emitted unsigned
boundary, once, at the correct indices. SDK success is named explicitly.
The resulting occurrence is successful and nonempty. -/
theorem copy_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (b c : PhysicalAccountState) (body : Execution21)
    (v d : account_write.AccountCopyV1)
    (sdk : account_write.invoke_copy_two_v1 ix (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok (v,d)))
    (source : v.copied_data.deref = (c (a 4).key).copied_data.deref)
    (vault : d.copied_data.deref = (c (a 6).key).copied_data.deref) :
    let child := Execution21.call ix (SettlementSlice10 a) signers b c true body
    let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
      account_write.invoke_copy_two_v1 ix infos first second
    ReachedCall [child] 0 ix (SettlementSlice10 a) child ∧
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
      ix (SettlementSlice10 a) EmptySeeds10 0#usize 2#usize child := by
  dsimp only
  refine ⟨⟨rfl,signers,b,c,body,rfl⟩,?_⟩
  intro _ v' d' src dst result srcAt dstAt
  have copies := core.result.Result.Ok.inj (Result.ok_injective (sdk.symm.trans result))
  have ev := congrArg Prod.fst copies
  have ed := congrArg Prod.snd copies
  have es := Result.ok_injective (srcAt.symm.trans (slice_widths10 a).2.2.2.1)
  have et := Result.ok_injective (dstAt.symm.trans (slice_widths10 a).2.2.2.2)
  subst src; subst dst
  change v = v' at ev
  change d = d' at ed
  subst v'; subst d'
  exact ⟨source,vault⟩

/-- A real transfer has a physical source debit as well as a destination
credit. This is a once-only amount row; infos are arbitrary SUPPLIED values. -/
theorem token_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (base : account_write.AccountCopyV1) (token mint authority : solana_pubkey.Pubkey)
    (distinct : (a 4).key ≠ (a 6).key) :
    let ix := transferOne2 token (a 4).key mint (a 6).key authority
    let b := balanceState3 base token (a 4).key (a 6).key 3#u8 0#u8
    let c := balanceState3 base token (a 4).key (a 6).key 2#u8 1#u8
    let child := transferCall3 ix (SettlementSlice10 a) b c
    AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 ix (SettlementSlice10 a) child := by
  dsimp only
  intro _ _ key _
  exact ⟨_,transfer_one_decodes2 token (a 4).key mint (a 6).key authority,
    small_transfer_effect3 base token (a 4).key (a 6).key distinct
      3#u8 0#u8 2#u8 1#u8 (by decide) (by decide) key⟩

/-- Source candidates at this ONE execution cannot disagree. Quantifying
candidate snapshots is not interpreting an external at two executions. -/
theorem source_sites_unique10 (pool : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (data : Slice U8)
    (i j : pair_forest.DepositInputsV1) (h k : history.RootPageHeaderV1)
    (p q : vault.LegacyDepositTransferPlanV1) (x y : history.RootPageAppendOneV1)
    (one : SourceSites10 pool a data i h p x)
    (two : SourceSites10 pool a data j k q y) : i = j ∧ h = k ∧ p = q ∧ x = y := by
  have ij := core.result.Result.Ok.inj (Result.ok_injective (one.1.symm.trans two.1))
  subst j
  have selected := core.result.Result.Ok.inj (Result.ok_injective (one.2.1.symm.trans two.2.1))
  have hk := pair_forest.PairForestDepositPageModeV1.ExistingSamePage.inj (congrArg Prod.fst selected)
  subst k
  obtain ⟨r1, hp1⟩ := one.2.2.1
  obtain ⟨r2, hp2⟩ := two.2.2.1
  rw [plan_deposit_spl_rent_indep _ _ _ _ _ r2 r1] at hp2
  have pq := pair_forest.DepositTransferPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective (hp1.symm.trans hp2)))
  subst q
  have xy := Result.ok_injective (one.2.2.2.symm.trans two.2.2.2)
  exact ⟨rfl,rfl,rfl,xy⟩

/-- ExistingSamePage has no preparation CPI. Small constructor branch only. -/
theorem prepare_existing10 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (header : history.RootPageHeaderV1) (is_native : Bool) (token_start : Usize)
    (rent : solana_rent.Rent) (runtime : R) :
    pair_forest.prepare_deposit_writable_page_v1 inst pool (EntrySlice10 a) (a 1) (a 2)
      (.ExistingSamePage header) is_native token_start rent runtime =
        .ok (.Ok (pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX,none,none),runtime) := by
  rfl

/-- Exact emitted sub-results sufficient to discharge the still-unproved
handler equation. This is source sequencing, not a Layer 1 theorem. -/
theorem handler_of_subresults10 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1) (start count : Usize)
    (plan : vault.LegacyDepositTransferPlanV1)
    (load : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs))
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (select : pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence false = .ok (.Ok (.ExistingSamePage header,start,count)))
    (planOk : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs start count false rent = .ok (.Ok (.Spl plan)))
    (settle : pair_forest.settle_deposit_transfer_v1 inst pool runtime (EntrySlice10 a) start (.Spl plan) =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool (EntrySlice10 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
  simp only [load,bind_ok]
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  simp only [lane,page,notNative,bind_ok,select]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [planOk]
  simp only [bind_ok]
  rw [prepare_existing10]
  simp only [bind_ok,pair_forest.adjust_deposit_transfer_plan_v1]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [settle]
  simp only [bind_ok]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [writes]
  simp only [bind_ok]

/-- The real emitted five-info reordering, relative to FIVE separately
named clone successes. The entry/suffix widths and copy indices are not
replaced by singleton slices. Only argument-determined key equality is used. -/
theorem settlement_infos10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (back4 back3 back6 back5 back7 : solana_account_info.AccountInfo → Unit)
    (clone4 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (a 4,back4))
    (clone3 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (a 3,back3))
    (clone6 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 6) = .ok (a 6,back6))
    (clone5 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (a 5,back5))
    (clone7 : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 7) = .ok (a 7,back7)) :
    ∃ back, vault.exact_transfer_account_infos_v1 (TokenSlice10 a) =
      .ok (.Ok (Array.make 5#usize [a 4,a 3,a 6,a 5,a 7]),back) := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  refine ⟨fun _ => (),?_⟩
  simp [vault.exact_transfer_account_infos_v1,vault.exact_five_accounts,TokenSlice10,
    Slice.index_usize,Slice.len,eqRow,unique.eq_iff,clone4,clone3,clone6,clone5,clone7]

#print axioms settlement_infos10
/-- The post-copy state is constructed from the actual returned values,
without assuming the copy-to-physical equality being demonstrated. -/
def CopiesPost10 (a : Fin 8 → solana_account_info.AccountInfo)
    (before : PhysicalAccountState) (source vault : account_write.AccountCopyV1) : PhysicalAccountState :=
  fun key => if key = (a 4).key then source else if key = (a 6).key then vault else before key

/-- Joint entry/copy/three-write/height interface, with supplied real-width
slices and positive SDK successes. This still DOES NOT include the source
snapshot correspondence or Token row, and is not the requested full satisfier. -/
theorem boundaries_joint10 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (entryIx ix : solana_instruction.Instruction) (v d : account_write.AccountCopyV1)
    (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize) (filled : Array U8 2#usize)
    (lengths : ∀ j, solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports))
    (copySdk : account_write.invoke_copy_two_v1 ix (SettlementSlice10 a) 0#usize 2#usize = .ok (.Ok (v,d)))
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize)) :
    let b := EntryState10 a cells lamports base
    let c := CopiesPost10 a b v d
    let w1 := Splice10 (a 1) 0#usize 768#usize (Array.to_slice lane) c
    let w2 := Splice10 (a 2) 128#usize 160#usize (Array.to_slice pageRoot) w1
    let w3 := Splice10 (a 2) 56#usize 58#usize (Array.to_slice filled) w2
    let child := Execution21.call ix (SettlementSlice10 a) [] b c true (.atom b c)
    let root := Execution21.call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 ix (SettlementSlice10 a) [] b c w1 w2 w3 (.atom b c))
    let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
      account_write.invoke_copy_two_v1 ix infos first second
    (AspisContracts.EntryData cells (EntrySlice10 a) root ∧
      AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
      AspisContracts.EntryOwner (EntrySlice10 a) root) ∧
    ReadMetadata10 cells lamports (EntrySlice10 a) ∧
    (ReachedCall [child] 0 ix (SettlementSlice10 a) child ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
        ix (SettlementSlice10 a) EmptySeeds10 0#usize 2#usize child) ∧
    WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice lane) c w1 ∧
    WriteAt10 (a 2) 128#usize 160#usize (Array.to_slice pageRoot) w1 w2 ∧
    WriteAt10 (a 2) 56#usize 58#usize (Array.to_slice filled) w2 w3 ∧
    ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root ∧
    AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
      [root] 0 entryIx (EntrySlice10 a) root (1#usize) ∧
    AspisRefine.BorrowFix6Corrected.AllCallsSucceeded root := by
  dsimp only
  have distinct : (a 6).key ≠ (a 4).key := by
    intro eq
    have wrong := congrArg Fin.val (unique eq)
    norm_num at wrong
  refine ⟨entry_joint10 a unique cells lamports base entryIx _ _,
    metadata_joint10 a cells lamports lengths empty balances,?_,
    write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,?_,?_,?_⟩
  · apply copy_joint10 a ix [] _ _ _ v d copySdk
    · simp [CopiesPost10]
    · simp [CopiesPost10,distinct]
  · exact ⟨rfl,[],_,_,true,_,rfl⟩
  · intro _; exact heightSdk
  · simp [Body10,AspisRefine.BorrowFix6Corrected.AllCallsSucceeded]

#print axioms boundaries_joint10
#print axioms source_sites_unique10
#print axioms prepare_existing10
#print axioms handler_of_subresults10
#print axioms write_joint10
#print axioms slice_widths10
#print axioms copy_joint10
#print axioms token_joint10
#print axioms entry_state_at10
#print axioms entry_selected10
#print axioms entry_joint10
#print axioms metadata_joint10
end AspisRefine.BorrowFix10
end
