import AspisDepositPack45
import AspisTxGenesisOwned42
import AspisTxRolloverOwned42

/-! Round 46, part 3a. The three kind fields (`trace`, `rules`, `spl`) for the two program-owned fresh-page
deposits (FreshGenesis and FreshRollover with a program-owned page), whose roots have the one shape

  call entry [] b w2 true (Body26 [] (call tok .. b c true (atom b c)) (seq (atom c w1) (atom w1 w2)))

i.e. the Token call, then two `Splice10` write atoms (the lane write and the page-prefix write). No System
call occurs.

`copies_pack46`: the Token call's post state `CopiesPost10 a before source vault` differs from `before` only
in the amount bytes at the two touched keys (`transferBytes4` at every key), given the entry images of source
(amount 1) and vault (amount 0). It is `cpi_pack45` with the entry state an arbitrary `before` that agrees
with the info copies at the two keys, so it serves the eight-account view of the ten- and eleven-account
roots.
`owned_shape46`: for abstract states, from `OwnerRow44` of the two atoms and the amount-only packing, there
are `writes` and `exec` with `Raw6`, `PoolRules45` and `transferPacks45` at that root. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix46
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable

theorem copies_pack46 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (before : PhysicalAccountState) (srcHead vaultHead : Array U8 64#usize)
    (k46 : (a 4).key ≠ (a 6).key)
    (e4 : before (a 4).key = InfoCopy10 cells lamports (a 4))
    (e6 : before (a 6).key = InfoCopy10 cells lamports (a 6))
    (c4 : cells (a 4).data = (TokenImage10 base token srcHead 1#u8).copied_data.deref)
    (c6 : cells (a 6).data = (TokenImage10 base token vaultHead 0#u8).copied_data.deref)
    (key : solana_pubkey.Pubkey) :
    transferBytes4 (before key)
      (CopiesPost10 a before (SourceCopy10 token a cells lamports base srcHead)
        (VaultCopy10 token a cells lamports base vaultHead) key) := by
  unfold CopiesPost10
  by_cases h4 : key = (a 4).key
  · subst h4
    simp only [if_true]
    rw [e4]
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
      rw [e6]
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

theorem owned_shape46 (pool token : solana_pubkey.Pubkey) (different : pool ≠ token)
    (entryIx tokIx : solana_instruction.Instruction) (hE : entryIx.program_id = pool)
    (hT : tokIx.program_id = token)
    (infos infos2 : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b c w1 w2 : PhysicalAccountState)
    (own1 : OwnerRow44 pool c w1) (own2 : OwnerRow44 pool w1 w2)
    (pack : ∀ key, transferBytes4 (b key) (c key)) :
    ∃ (writes : Writes6) (exec : Exec6),
      Raw6 writes exec (Execution21.call entryIx infos [] b w2 true
        (Body26 [] (.call tokIx infos2 signers b c true (.atom b c)) (.seq (.atom c w1) (.atom w1 w2)))) ∧
      PoolRules45 token pool (Execution21.call entryIx infos [] b w2 true
        (Body26 [] (.call tokIx infos2 signers b c true (.atom b c)) (.seq (.atom c w1) (.atom w1 w2)))) ∧
      AspisContracts.SPL_LEGACY_EXEC21.transferPacks45 exec token := by
  have hne : entryIx ≠ tokIx := by
    intro h; apply different; rw [← hE, h, hT]
  have hne' : tokIx ≠ entryIx := fun h => hne h.symm
  let exec : Exec6 := fun ix st =>
    if ix = tokIx ∧ st = b then some c else if ix = entryIx ∧ st = b then some w2 else none
  refine ⟨fun _ _ => True, exec, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_⟩
    · simp [Invoke6, exec, hne]
    · simp [Execution21.Valid, Body26, Invoke6, exec, Execution21.post, Execution21.pre]
    · simp [Body26, Execution21.post]
  · intro _
    simp only [PoolRules45, Body26, List.foldr, hE]
    exact ⟨fun h => absurd hT h, own1, own2⟩
  · intro mint pda initial init ix anc b' a' key hex hprog _ live _
    simp only [exec] at hex
    split_ifs at hex with h1 h2
    · injection hex with hex
      obtain ⟨hix, hb⟩ := h1
      subst hb
      subst hex
      exact ⟨live_len45 _ live, pack key⟩
    · obtain ⟨hix, _⟩ := h2
      rw [hix, hE] at hprog
      exact absurd hprog different

#print axioms copies_pack46
#print axioms owned_shape46
end AspisRefine.BorrowFix46
end
