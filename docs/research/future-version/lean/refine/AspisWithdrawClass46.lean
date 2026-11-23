import AspisOwnedShape46
import AspisTxWithdraw42

/-! Round 46, part 3d. Kind 5 (withdrawal): the kind class `TxClass45.kind` on the witness root `WitnessRoot22`.

The root is: the entry call over the readonly verifier call (state unchanged), the PDA-signed Token call, and
four `Splice10` write atoms (lane, page root, page filled count, marker).

`swap_pack46`: an account whose data is the `TokenImage10` image with amount byte `n` and whose owner is
the Token program is related to the image with amount byte `m` by `transferBytes4`.
`withdraw_shape46`: for abstract states, from `OwnerRow44` of the four atoms and the amount-only packing at
the Token call there are `writes` and `exec` with `Raw6`, `PoolRules45` and `transferPacks45` at the
`Body18` tree. The verifier call is not a Token call (`transferPacks45` is vacuous for it) and keeps the
state, so `OwnerRow44` holds at its body atom.
`withdraw_class46`: `withdraw_inhabitant42` with the vault and destination entry images and owners given,
concluding `TxClass45.kind` instead of the `Tx41` inhabitant and the solvency inequality. The Token call is
signed by the Pool's PDA; its packing is the hypothesis form of the entry images `c12`, `c13`, which the
round 25 witness fixes (`PrefixImages21`, positions 12 and 13), and the post images of `Completed22`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix46
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
attribute [local instance] Classical.propDecidable

theorem swap_pack46 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (head : Array U8 64#usize) (n m : U8) (before : account_write.AccountCopyV1)
    (owner : before.copied_owner = token)
    (data : before.copied_data.deref.val = (TokenImage10 base token head n).copied_data.deref.val) :
    transferBytes4 before (TokenImage10 base token head m) := by
  refine ⟨by simp [TokenImage10, owner], Or.inr ⟨m :: List.replicate 7 (0#u8), by simp, ?_⟩⟩
  rw [token_image_swap45 base token head n m, ← data]

theorem withdraw_shape46 (pool token : solana_pubkey.Pubkey) (different : pool ≠ token)
    (entryIx vIx tokIx : solana_instruction.Instruction) (hE : entryIx.program_id = pool)
    (hV : vIx.program_id ≠ pool) (hVT : vIx.program_id ≠ token) (hT : tokIx.program_id = token)
    (infos infosV infosT : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b c w1 w2 w3 w4 : PhysicalAccountState)
    (own1 : OwnerRow44 pool c w1) (own2 : OwnerRow44 pool w1 w2) (own3 : OwnerRow44 pool w2 w3)
    (own4 : OwnerRow44 pool w3 w4)
    (pack : ∀ key, transferBytes4 (b key) (c key)) :
    ∃ (writes : Writes6) (exec : Exec6),
      Raw6 writes exec (Execution21.call entryIx infos [] b w4 true
        (.seq (.call vIx infosV [] b b true (.atom b b))
          (.seq (.call tokIx infosT signers b c true (.atom b c))
            (.seq (.atom c w1) (.seq (.atom w1 w2) (.seq (.atom w2 w3) (.atom w3 w4))))))) ∧
      PoolRules45 token pool (Execution21.call entryIx infos [] b w4 true
        (.seq (.call vIx infosV [] b b true (.atom b b))
          (.seq (.call tokIx infosT signers b c true (.atom b c))
            (.seq (.atom c w1) (.seq (.atom w1 w2) (.seq (.atom w2 w3) (.atom w3 w4))))))) ∧
      AspisContracts.SPL_LEGACY_EXEC21.transferPacks45 exec token := by
  have hET : entryIx ≠ tokIx := by
    intro h; apply different; rw [← hE, h, hT]
  have hEV : entryIx ≠ vIx := by
    intro h; apply hV; rw [← h, hE]
  have hVTi : vIx ≠ tokIx := by
    intro h; apply hVT; rw [h, hT]
  have hTE : tokIx ≠ entryIx := fun h => hET h.symm
  have hVE : vIx ≠ entryIx := fun h => hEV h.symm
  have hTV : tokIx ≠ vIx := fun h => hVTi h.symm
  let exec : Exec6 := fun ix st =>
    if ix = tokIx ∧ st = b then some c else if ix = vIx ∧ st = b then some b
    else if ix = entryIx ∧ st = b then some w4 else none
  refine ⟨fun _ _ => True, exec, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_⟩
    · simp [Invoke6, exec, hET, hEV]
    · simp [Execution21.Valid, Invoke6, exec, Execution21.post, Execution21.pre, hVTi, hTV, hVE, hTE]
    · simp [Execution21.post]
  · intro _
    simp only [PoolRules45, hE]
    refine ⟨?_, fun h => absurd hT h, own1, own2, own3, own4⟩
    intro _
    intro key h
    exact absurd rfl h
  · intro mint pda initial init ix anc b' a' key hex hprog _ live _
    simp only [exec] at hex
    split_ifs at hex with h1 h2 h3
    · injection hex with hex
      obtain ⟨hix, hb⟩ := h1
      subst hb
      subst hex
      exact ⟨live_len45 _ live, pack key⟩
    · obtain ⟨hix, _⟩ := h2
      rw [hix] at hprog
      exact absurd hprog hVT
    · obtain ⟨hix, _⟩ := h3
      rw [hix, hE] at hprog
      exact absurd hprog different

#print axioms swap_pack46
#print axioms withdraw_shape46
end AspisRefine.BorrowFix46
end
