import AspisFeeHandler32
import AspisWithdrawPhysical22

/-! Round 10, step 4 (part). The physical world of a fee withdrawal on 19 accounts: the finite read
table `Cells19`, the entry instruction and entry world, and the three entry rows and the read
metadata, as `Cells18`, `EntryWorld22`, `entry_rows22` and `metadata22` do for eighteen. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons
attribute [local instance] Classical.propDecidable

def Cells19 (a : Fin 19 → solana_account_info.AccountInfo) (images : Fin 19 → Slice U8) : PoolCellBytes :=
  fun cell => if h : ∃ i, (a i).data = cell then images (Classical.choose h) else Slice.from [] (by simp)

theorem cells_at19 (a : Fin 19 → solana_account_info.AccountInfo) (images : Fin 19 → Slice U8)
    (distinct : Function.Injective (fun i => (a i).data)) (i : Fin 19) :
    Cells19 a images (a i).data = images i := by
  unfold Cells19
  split
  next h => rw [distinct (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

def EntryInstruction32 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (wire : Slice U8) : solana_instruction.Instruction :=
  ⟨pool,⟨Slice.from ((List.ofFn a).map (fun info =>
    (⟨info.key,info.is_signer,info.is_writable⟩ : solana_instruction.account_meta.AccountMeta))) (by simp; scalar_tac)⟩,⟨wire⟩⟩

def EntryWorld32 (a : Fin 19 → solana_account_info.AccountInfo) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) : PhysicalAccountState := fun key =>
  if h : ∃ i, (a i).key = key then InfoCopy10 cells lamports (a (Classical.choose h)) else rest key

theorem entry_at32 (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (i : Fin 19) :
    EntryWorld32 a cells lamports rest (a i).key = InfoCopy10 cells lamports (a i) := by
  unfold EntryWorld32
  split
  next h => rw [unique (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

theorem entry_selected32 (a : Fin 19 → solana_account_info.AccountInfo)
    (i : Usize) (info : solana_account_info.AccountInfo)
    (member : Slice.index_usize (Entry19 a) i = .ok info) : ∃ j, info = a j := by
  have bound : i.val < 19 := by
    by_contra h
    have bad : ¬ i.val < (Entry19 a).val.length := by simpa [Entry19] using h
    simp [Slice.index_usize,bad] at member
  refine ⟨⟨i.val,bound⟩,?_⟩
  have selected : Slice.index_usize (Entry19 a) i = .ok (a ⟨i.val,bound⟩) := by
    simp only [Entry19,Slice.index_usize,Slice.getElem?_Usize_eq,Slice.from_val]
    rw [List.getElem?_eq_getElem (by simpa using bound),List.getElem_ofFn]
  exact (Result.ok_injective (selected.symm.trans member)).symm

theorem entry_rows32 (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (after : PhysicalAccountState) (body : Execution21) :
    let root := Execution21.call ix (Entry19 a) [] (EntryWorld32 a cells lamports rest) after true body
    AspisContracts.EntryData cells (Entry19 a) root ∧
    AspisContracts.EntryLamports lamports (Entry19 a) root ∧ AspisContracts.EntryOwner (Entry19 a) root := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    intro i info member
    obtain ⟨j,rfl⟩ := entry_selected32 a i info member
  · change cells (a j).data = (EntryWorld32 a cells lamports rest (a j).key).copied_data.deref
    rw [entry_at32 a unique cells lamports rest j]
    simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  · change lamports (a j).lamports = (EntryWorld32 a cells lamports rest (a j).key).copied_lamports
    rw [entry_at32 a unique cells lamports rest j]
    rfl
  · change (EntryWorld32 a cells lamports rest (a j).key).copied_owner = (a j).owner
    rw [entry_at32 a unique cells lamports rest j]
    rfl

theorem metadata32 (a : Fin 19 → solana_account_info.AccountInfo) (images : Fin 19 → Slice U8)
    (handles : Function.Injective (fun i => (a i).data)) (lamports : PoolCellLamports)
    (lengths : ∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i)))
    (empty : ∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = [])))
    (balances : ∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports)) :
    ReadMetadata10 (Cells19 a images) lamports (Entry19 a) := by
  intro i info member
  obtain ⟨j,rfl⟩ := entry_selected32 a i info member
  rw [cells_at19 a images handles j]
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have same := Result.ok_injective (hn.symm.trans (lengths j))
    rw [same]; simp [Slice.len]
  · intro b hb; exact Result.ok_injective (hb.symm.trans (empty j))
  · intro n hn; exact Result.ok_injective (hn.symm.trans (balances j))

theorem source_sites_unique32 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (i j : pair_forest.TerminalInputsV1) (h k : history.RootPageHeaderV1)
    (m n : nullifier.PlannedPairForestNullifierMarkerV1) (p q f g : vault.LegacyWithdrawalTransferPlanV1)
    (v w : pair_forest.TerminalVerifiedV1) (d e : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (x y : history.RootPageAppendOneV1)
    (one : AspisRefine.FeeL1.SourceSites19 pool a wire slot rent runtime runtimeOut i h m p f v d x)
    (two : AspisRefine.FeeL1.SourceSites19 pool a wire slot rent runtime runtimeOut j k n q g w e y) :
    i = j ∧ h = k ∧ m = n ∧ p = q ∧ f = g ∧ v = w ∧ d = e ∧ x = y := by
  have ij := core.result.Result.Ok.inj (Result.ok_injective (one.1.symm.trans two.1))
  subst j
  have prepared := congrArg Prod.fst (Result.ok_injective (one.2.1.symm.trans two.2.1))
  have values := core.result.Result.Ok.inj prepared
  have hk := pair_forest.PairForestSpendPageV1.SamePage.inj (congrArg (fun t => t.1.page) values)
  subst k
  have mn : m = n := congrArg (fun t => t.2.1) values
  subst n
  have pq : p = q := pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj (congrArg (fun t => t.2.2.1) values))
  subst q
  have fg : f = g := pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj (congrArg (fun t => t.2.2.2.1) values))
  subst g
  have de := core.result.Result.Ok.inj (Result.ok_injective (one.2.2.2.1.symm.trans two.2.2.2.1))
  subst e
  have vw := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective
    (one.2.2.2.2.1.symm.trans two.2.2.2.2.1)))
  subst w
  have xy := Result.ok_injective (one.2.2.2.2.2.2.2.symm.trans two.2.2.2.2.2.2.2)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,xy⟩

#print axioms cells_at19
#print axioms entry_at32
#print axioms entry_rows32
#print axioms metadata32
#print axioms source_sites_unique32
end AspisRefine.Fee32
end
