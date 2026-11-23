import AspisDepositShape45

/-! Round 45, part 7b. The deposit witness's Token call packs only the amount at every key.

`token_image_swap45`: two `TokenImage10` images that differ only in the amount byte are related by
`replaceAmount` (the eight amount bytes `m :: replicate 7 0`).
`cpi_pack45`: for the eight infos with distinct keys, the entry images of the source (amount 1) and the
vault (amount 0) as in `EntryImages14`, the Token call's before state `EntryWorld10` and after state
`CpiAfter10` satisfy `transferBytes4` at every key. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
attribute [local instance] Classical.propDecidable

theorem token_image_swap45 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey)
    (head : Array U8 64#usize) (n m : U8) :
    (TokenImage10 base token head m).copied_data.deref.val =
      replaceAmount (TokenImage10 base token head n).copied_data.deref.val (m :: List.replicate 7 (0#u8)) := by
  have hl : head.val.length = 64 := by simpa using head.length_eq
  have rep : List.replicate 43 (0#u8) = List.replicate 7 (0#u8) ++ List.replicate 36 (0#u8) := by
    rw [← List.replicate_add]
  simp only [TokenImage10, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val, replaceAmount]
  rw [rep]
  simp [List.take_append, List.drop_append, hl]

theorem cpi_pack45 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (rest : PhysicalAccountState) (srcHead vaultHead : Array U8 64#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (c4 : cells (a 4).data = (TokenImage10 base token srcHead 1#u8).copied_data.deref)
    (c6 : cells (a 6).data = (TokenImage10 base token vaultHead 0#u8).copied_data.deref)
    (key : solana_pubkey.Pubkey) :
    transferBytes4 (EntryWorld10 a cells lamports rest key)
      (CpiAfter10 token a cells lamports base rest srcHead vaultHead key) := by
  have k46 : (a 4).key ≠ (a 6).key := fun h => by
    have := unique h
    exact absurd this (by decide)
  unfold CpiAfter10 CopiesPost10
  by_cases h4 : key = (a 4).key
  · subst h4
    simp only [if_true]
    rw [entry_world_at10 a unique cells lamports rest 4]
    refine ⟨rfl, Or.inr ⟨0#u8 :: List.replicate 7 (0#u8), by simp, ?_⟩⟩
    have hb : (InfoCopy10 cells lamports (a 4)).copied_data.deref.val =
        (TokenImage10 base token srcHead 1#u8).copied_data.deref.val := by
      have := congrArg (fun s => s.val) c4
      simpa [InfoCopy10, alloc.vec.Vec.deref, alloc.vec.Vec.val] using this
    have hs : (SourceCopy10 token a cells lamports base srcHead).copied_data.deref.val =
        (TokenImage10 base token srcHead 0#u8).copied_data.deref.val := by
      simp [SourceCopy10, PutData10, alloc.vec.Vec.deref, alloc.vec.Vec.val]
    rw [hs, hb]
    exact token_image_swap45 base token srcHead 1#u8 0#u8
  · by_cases h6 : key = (a 6).key
    · subst h6
      simp only [if_neg (Ne.symm k46), if_true]
      rw [entry_world_at10 a unique cells lamports rest 6]
      refine ⟨rfl, Or.inr ⟨1#u8 :: List.replicate 7 (0#u8), by simp, ?_⟩⟩
      have hb : (InfoCopy10 cells lamports (a 6)).copied_data.deref.val =
          (TokenImage10 base token vaultHead 0#u8).copied_data.deref.val := by
        have := congrArg (fun s => s.val) c6
        simpa [InfoCopy10, alloc.vec.Vec.deref, alloc.vec.Vec.val] using this
      have hs : (VaultCopy10 token a cells lamports base vaultHead).copied_data.deref.val =
          (TokenImage10 base token vaultHead 1#u8).copied_data.deref.val := by
        simp [VaultCopy10, PutData10, alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [hs, hb]
      exact token_image_swap45 base token vaultHead 0#u8 1#u8
    · simp only [if_neg h4, if_neg h6]
      exact ⟨rfl, Or.inl rfl⟩

#print axioms token_image_swap45
#print axioms cpi_pack45
end AspisRefine.BorrowFix45
end
