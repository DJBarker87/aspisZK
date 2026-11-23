import AspisHistoryParts54

/-! Round 54, part 3c. The deposit, a failed transaction, and the withdrawal of that note: one history through `Transactions13` into `sequence_solvency51`.

STATEMENT. `history54` instantiates `tx_class54_existing` (the deposit, at the first retained root `z`, the lane of `z` being the lane the deposit lands in) and `tx_class54_withdrawalV1` (the
withdrawal at `z`, over the lane tree the deposit produced) and proves that the two roots agree, `rootD.post = rootW.pre` (`world_agreement54`): the deposit's post state is the
withdrawal's entry state at every public key. The failed transaction in between changes only the payer's lamports (`FeeRollback43`). The conclusion is `HistoryOutcome54`.

BACKGROUNDS. The deposit's background `B` and the withdrawal's background `R` are definite functions: `R` gives the deposit's two accounts that the withdrawal does not read (source `a 4`,
source authority `a 5`) their deposit post records and is `rest0` elsewhere; `B` gives the withdrawal's accounts that the deposit does not touch (`DepOnlyWorld54`, `WdOnlyWorld54`) their entry
records and is `rest0` elsewhere. `rest0` is arbitrary. The deposit witness binds `rest` after its images (round 54, `relative_whole_and_consistent54`), so `B` may depend on the withdrawal's images
and `R` on the deposit's.

WHAT IS IDENTIFIED. The six shared accounts (`Shared54`): the keys, the lamport values, and, through the encoder equations, the images: the master image (both are the emitted encoder's result for the same master value),
the lane image (`laneBytes3` at the appended tree), the page (`PageImage52` at `z`, the lane's previous root, the new root), the mint image, the vault image (`TokenImage10` amount 1) and the Token
program's empty data (`bg15`). No image is chosen; the withdrawal's `m` and `l` are exposed by `relative_whole_and_consistent54w` (AspisWithdrawJointWitness54.lean) as the encoder's result and `laneBytes3 ..`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix54
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix22 AspisRefine.BorrowFix46 AspisRefine.PoolHash52 AspisRefine.BorrowFix52 AspisRefine.BorrowFix51
open AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix25
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Sequence17
attribute [local instance] Classical.propDecidable

/-- Byte-array types of the images, named once so that the long statement of `history54` (with its long hypothesis context) writes no `n#usize` literal. -/
abbrev Img32_54 := Array U8 32#usize
abbrev Img128_54 := Array U8 128#usize
abbrev Img192_54 := Array U8 192#usize
abbrev Img208_54 := Array U8 208#usize
abbrev Img320_54 := Array U8 320#usize
abbrev Img384_54 := Array U8 384#usize
abbrev Img768_54 := Array U8 768#usize
abbrev Img792_54 := Array U8 792#usize
abbrev Img8256_54 := Array U8 8256#usize

/-- The deposit background for the withdrawal: the deposit's two accounts the withdrawal does not read keep their deposit post records. -/
def DepOnlyWorld54 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (headS : Array U8 64#usize)
    (rest0 : PhysicalAccountState) : PhysicalAccountState := fun k =>
  if k = (a 4).key then SourceCopy10 token a cells lamports base headS
  else if k = (a 5).key then InfoCopy10 cells lamports (a 5) else rest0 k

/-- The withdrawal background for the deposit: the withdrawal's accounts that the deposit does not share are given their entry records. -/
def WdOnlyWorld54 (b : Fin 17 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (rest0 : PhysicalAccountState) : PhysicalAccountState := fun k =>
  if h : ∃ j, (b j).key = k ∧ ∀ i, ¬ Shared54 i j then InfoCopy10 cells lamports (b (Classical.choose h)) else rest0 k

theorem depOnly_four54 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (headS : Array U8 64#usize) (rest0 : PhysicalAccountState) :
    DepOnlyWorld54 token a cells lamports base headS rest0 (a 4).key = SourceCopy10 token a cells lamports base headS := by
  simp [DepOnlyWorld54]

theorem depOnly_five54 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (headS : Array U8 64#usize) (rest0 : PhysicalAccountState) :
    DepOnlyWorld54 token a cells lamports base headS rest0 (a 5).key = InfoCopy10 cells lamports (a 5) := by
  have ne : (a 5).key ≠ (a 4).key := fun e => by have := unique e; exact absurd this (by decide)
  simp [DepOnlyWorld54,ne]

theorem depOnly_other54 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (headS : Array U8 64#usize) (rest0 : PhysicalAccountState)
    (k : solana_pubkey.Pubkey) (h4 : k ≠ (a 4).key) (h5 : k ≠ (a 5).key) :
    DepOnlyWorld54 token a cells lamports base headS rest0 k = rest0 k := by
  simp [DepOnlyWorld54,h4,h5]

theorem wdOnly_at54 (b : Fin 17 → solana_account_info.AccountInfo) (ub : Function.Injective (fun j => (b j).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest0 : PhysicalAccountState)
    (j : Fin 17) (alone : ∀ i, ¬ Shared54 i j) :
    WdOnlyWorld54 b cells lamports rest0 (b j).key = InfoCopy10 cells lamports (b j) := by
  have h : ∃ j', (b j').key = (b j).key ∧ ∀ i, ¬ Shared54 i j' := ⟨j,rfl,alone⟩
  unfold WdOnlyWorld54
  rw [dif_pos h]
  have : Classical.choose h = j := ub (Classical.choose_spec h).1
  rw [this]

theorem wdOnly_other54 (b : Fin 17 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (rest0 : PhysicalAccountState) (k : solana_pubkey.Pubkey) (none : ∀ j, (b j).key = k → ∃ i, Shared54 i j) :
    WdOnlyWorld54 b cells lamports rest0 k = rest0 k := by
  unfold WdOnlyWorld54
  rw [dif_neg]
  rintro ⟨j,hj,alone⟩
  obtain ⟨i,hi⟩ := none j hj
  exact alone i hi

theorem infocopy_eq54 (c1 c2 : PoolCellBytes) (l1 l2 : PoolCellLamports) (x y : solana_account_info.AccountInfo)
    (ho : x.owner = y.owner) (hl : l1 x.lamports = l2 y.lamports) (hd : (c1 x.data).val = (c2 y.data).val) :
    InfoCopy10 c1 l1 x = InfoCopy10 c2 l2 y := by
  apply copy_ext54
  · simpa [InfoCopy10] using ho
  · simpa [InfoCopy10] using hl
  · simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using hd

def DepExposed54 (z : Digest12) (token vaultAuthority zero : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (deployment registry authority binding : Array U8 32#usize) (masterBump laneBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize) (inputs : pair_forest.DepositInputsV1)
    (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize) : Prop :=
  inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
  inputs.lane.master = bytes 0 ∧ inputs.lane.bump = laneBump ∧ LoadFacts54 masterImage laneImage inputs ∧
  pageImage = PageImage13 (bytes 1) (digestEncoderBytes z) (digestEncoderBytes inputs.lane.tree.root) ∧
  rootBytes = digestEncoderBytes inputs.append.root ∧
  (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i))

def HistoryOutcome54 (pool token key : solana_pubkey.Pubkey) (rootD rootW : Execution21) (fp : solana_pubkey.Pubkey)
    (prior bal : U64) : Prop :=
  rootD.post = rootW.pre ∧
  Transactions13 [TxOf42 rootD (Preimage42 rootD.pre fp prior none), failedTx54 rootD.post fp bal,
      TxOf42 rootW (Preimage42 rootW.pre fp bal none)] (Preimage42 rootD.pre fp prior none) rootW.post ∧
  SolvencyConclusion4 pool token key [Rss42 token rootD, [], Rss42 token rootW]
    (Preimage42 rootD.pre fp prior none) rootW.post ∧
  vaultAmount1 (Preimage42 rootD.pre fp prior none key) = some 0 ∧
  vaultAmount1 (rootD.post key) = some 1 ∧
  vaultAmount1 (FeeRollback43 rootD.post fp bal none key) = some 1 ∧
  vaultAmount1 (rootW.post key) = some 0 ∧
  sequenceSum17 (deposits16 pool token key) [Rss42 token rootD, [], Rss42 token rootW] = 1 ∧
  sequenceSum17 (debits16 pool token key) [Rss42 token rootD, [], Rss42 token rootW] = 1

#print axioms depOnly_four54
#print axioms depOnly_five54
#print axioms depOnly_other54
#print axioms wdOnly_at54
#print axioms wdOnly_other54
#print axioms infocopy_eq54
end AspisRefine.BorrowFix54
end
