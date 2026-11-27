import AspisGenesisSites28

/-! Round 28, item (h), part 3. The whole genesis antecedent `Antecedent26
.genesis`, together with `CpiFrames26` and `SystemBodies26` (the two further
hypotheses of Statement26 .genesis) for the root `GenesisRoot28`, from the
supplied observations and the handler equation. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem entry_read28 (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (j : Nat) (hj : j < 10) (guard release bytes)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a j) = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    (EntryWorld28 a cells lamports rest (a j).key).copied_data.deref = bytes := by
  rw [entry_world_at28 a d cells lamports rest j hj]
  have same := carried (a j) guard release bytes borrow read
  simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using same.symm

theorem little_endian_zero28 (n : Nat) : littleEndian1 (List.replicate n (0#u8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,littleEndian1,ih]

/-- The one Token call leaves every unpassed account unchanged. -/
theorem genesis_token_frame28 (token : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (sourceHead vaultHead : Array U8 64#usize) :
    let b := EntryWorld28 a cells lamports rest
    let c := CpiAfter28 token a cells lamports base rest sourceHead vaultHead
    let ix := (Plan14 token (View8 a)).instruction
    let child := Execution21.call ix (Settle26 (layout26 .genesis) a) [(a 5).key] b c true (.atom b c)
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 ix (Settle26 (layout26 .genesis) a) child := by
  dsimp only
  intro reached key unpassed
  have metas : (Plan14 token (View8 a)).instruction.accounts.val =
      [⟨(a 4).key,false,true⟩,⟨(a 3).key,false,false⟩,⟨(a 6).key,false,true⟩,⟨(a 5).key,true,false⟩] := rfl
  rw [metas] at unpassed
  have sourceDifferent : key ≠ (a 4).key :=
    Ne.symm (unpassed ⟨(a 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (a 6).key :=
    Ne.symm (unpassed ⟨(a 6).key,false,true⟩ (by simp))
  change CpiAfter28 token a cells lamports base rest sourceHead vaultHead key =
    EntryWorld28 a cells lamports rest key
  simp [CpiAfter28,CopiesPost10,View8,sourceDifferent,vaultDifferent]

theorem genesis_cpi_frames28 (pool token : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (sourceHead vaultHead : Array U8 64#usize)
    (next : Array U8 768#usize) (prefixBytes : Array U8 128#usize) :
    CpiFrames26 (GenesisRoot28 pool token a cells lamports base rest sourceHead vaultHead next prefixBytes) := by
  show ChildFrames26 _
  refine ⟨?_,trivial,trivial⟩
  exact genesis_token_frame28 token a d cells lamports base rest sourceHead vaultHead

theorem genesis_system_bodies28 (pool token system : solana_pubkey.Pubkey) (different : system ≠ token)
    (a : Nat → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (sourceHead vaultHead : Array U8 64#usize)
    (next : Array U8 768#usize) (prefixBytes : Array U8 128#usize) :
    SystemBodies26 system (GenesisRoot28 pool token a cells lamports base rest sourceHead vaultHead next prefixBytes) :=
  system_bodies26_zeroed system token different _ _ _ _ _ _ _ _ _ _ _ rfl

theorem zero_page28 (n : Usize) :
    (Array.to_slice (AspisRefine.PoolHash3.zeroBytes3 n)).val = List.replicate n.val (0#u8) := by
  simp [AspisRefine.PoolHash3.zeroBytes3,Array.repeat,Array.to_slice]

theorem zero_page_members28 (n : Usize) :
    ∀ x ∈ (Array.to_slice (AspisRefine.PoolHash3.zeroBytes3 n)).val, x = 0#u8 := by
  intro x hx
  rw [zero_page28] at hx
  exact List.eq_of_mem_replicate hx

/-- Entry26 at the genesis layout is the literal ten-account slice. -/
theorem entry26_defeq28 (a : Nat → solana_account_info.AccountInfo) :
    Entry26 (layout26 .genesis) a = Entry28 a := rfl

#print axioms zero_page28
#print axioms zero_page_members28
#print axioms entry26_defeq28
#print axioms entry_read28
#print axioms little_endian_zero28
#print axioms genesis_token_frame28
#print axioms genesis_cpi_frames28
#print axioms genesis_system_bodies28
end AspisRefine.BorrowFix28
end
