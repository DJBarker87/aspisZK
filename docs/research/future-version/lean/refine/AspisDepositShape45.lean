import AspisTxExisting42
import AspisSequence45

/-! Round 45, part 7a. The three new fields of the kind class (`trace`, `rules`, `spl`) on a root of the
shape of the ExistingSamePage deposit (`Body10`): one Pool call whose body is a Token call followed by three
write atoms.

`deposit_shape45` is stated over abstract states `b c w1 w2 w3`: given that each of the three atoms keeps
every account's owner (so `OwnerRow44` holds vacuously) and that the Token call's effect on every live
account is the amount-only packing `transferBytes4`, there are `writes` and `exec` with
`Raw6 writes exec root`, `PoolRules45 token pool root` and `transferPacks45 exec token`.

`cpi_pack45`: for the deposit witness (source image amount 1 and vault image amount 0 before, 0 and 1
after, `TokenImage10` images, the eight infos with distinct keys), the Token call's effect is
`transferBytes4` at EVERY key: the two touched accounts differ from their before-image exactly in the
eight amount bytes (`token_image_swap45`), every other key is unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
attribute [local instance] Classical.propDecidable

theorem live_len45 (s : account_write.AccountCopyV1) (h : Live11 s) :
    72 ≤ s.copied_data.deref.val.length := by
  unfold Live11 stateByte11 at h
  have ex : ∃ x, (s.copied_data.deref.val.drop 108).head? = some x := by
    rcases h with h | h <;> exact ⟨_, h⟩
  obtain ⟨x, hx⟩ := ex
  have ne : s.copied_data.deref.val.drop 108 ≠ [] := by
    intro e; rw [e] at hx; simp at hx
  have pos := List.length_pos_of_ne_nil ne
  simp only [List.length_drop] at pos
  omega

theorem splice_owner_row45 (cur : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (before : PhysicalAccountState) :
    OwnerRow44 cur before (Splice10 a start stop bytes before) := by
  intro key h
  exfalso
  apply h
  unfold Splice10
  dsimp only
  split_ifs <;> rfl

theorem deposit_shape45 (pool token : solana_pubkey.Pubkey) (different : pool ≠ token)
    (entryIx tokIx : solana_instruction.Instruction) (hE : entryIx.program_id = pool)
    (hT : tokIx.program_id = token)
    (infos infos2 : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b c w1 w2 w3 : PhysicalAccountState)
    (own1 : OwnerRow44 pool c w1) (own2 : OwnerRow44 pool w1 w2) (own3 : OwnerRow44 pool w2 w3)
    (pack : ∀ key, transferBytes4 (b key) (c key)) :
    ∃ (writes : Writes6) (exec : Exec6),
      Raw6 writes exec (Execution21.call entryIx infos [] b w3 true
        (Body10 tokIx infos2 signers b c w1 w2 w3 (.atom b c))) ∧
      PoolRules45 token pool (Execution21.call entryIx infos [] b w3 true
        (Body10 tokIx infos2 signers b c w1 w2 w3 (.atom b c))) ∧
      AspisContracts.SPL_LEGACY_EXEC21.transferPacks45 exec token := by
  have hne : entryIx ≠ tokIx := by
    intro h; apply different; rw [← hE, h, hT]
  have hne' : tokIx ≠ entryIx := fun h => hne h.symm
  let exec : Exec6 := fun ix st =>
    if ix = tokIx ∧ st = b then some c else if ix = entryIx ∧ st = b then some w3 else none
  refine ⟨fun _ _ => True, exec, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_⟩
    · simp [Invoke6, exec, hne]
    · simp [Execution21.Valid, Body10, Invoke6, exec, Execution21.post, Execution21.pre]
    · simp [Body10, Execution21.post]
  · intro _
    simp only [PoolRules45, Body10, hE]
    exact ⟨fun h => absurd hT h, own1, own2, own3⟩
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

#print axioms live_len45
#print axioms splice_owner_row45
#print axioms deposit_shape45
end AspisRefine.BorrowFix45
end
