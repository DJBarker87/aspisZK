import AspisOwnedShape46
import AspisTxClass47

/-! Round 47, part 3a. The kind-class fields (`trace`, `rules`, `spl`) for the two System-created fresh-page deposits,
create_account branch. The root has the shape

  call entry [] b w2 true
    (Body26 [call sysIx sysInfos sysSigners b b' true (atom b b')]
            (call tokIx infos2 signers b' c true (atom b' c)) (seq (atom c w1) (atom w1 w2)))

that is, the `create_account` System call (its body one atom, the page created and the payer debited: `GenesisSysRoot38`,
`RolloverSysRoot` of rounds 38 and 33), the Token call, the lane write and the page-prefix write.

Compared with `owned_shape46` there is one more atom, the System call's body `atom b b'`, and its owner row
`OwnerRow44 system b b'` is a hypothesis of the generic theorem, to be proved at the atom from the entry facts (the page
System-owned, writable, with empty data; `RuntimeOwnerChange8 system system true []`). The call node of the System program is
given `exec sysIx b = some b'`.

`sys_shape47`: for abstract states, from the owner rows of the three atoms and the amount-only packing of the Token call, there
are `writes` and `exec` with `Raw6`, `PoolRules45` and `tag12Packs47` at that root (the tag-12 clause, part 1 of this round). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix47
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix26
open AspisRefine.BorrowFix46
attribute [local instance] Classical.propDecidable

theorem sys_shape47 (pool token system : solana_pubkey.Pubkey) (different : pool ≠ token)
    (poolNotSystem : pool ≠ system) (systemNotToken : system ≠ token)
    (entryIx sysIx tokIx : solana_instruction.Instruction) (hE : entryIx.program_id = pool)
    (hS : sysIx.program_id = system) (hT : tokIx.program_id = token)
    (infos sysInfos infos2 : Slice solana_account_info.AccountInfo)
    (sysSigners signers : List solana_pubkey.Pubkey)
    (b b' c w1 w2 : PhysicalAccountState)
    (own0 : OwnerRow44 system b b') (own1 : OwnerRow44 pool c w1) (own2 : OwnerRow44 pool w1 w2)
    (pack : ∀ key, transferBytes4 (b' key) (c key)) :
    ∃ (writes : Writes6) (exec : Exec6),
      Raw6 writes exec (Execution21.call entryIx infos [] b w2 true
        (Body26 [.call sysIx sysInfos sysSigners b b' true (.atom b b')]
          (.call tokIx infos2 signers b' c true (.atom b' c)) (.seq (.atom c w1) (.atom w1 w2)))) ∧
      PoolRules45 token pool (Execution21.call entryIx infos [] b w2 true
        (Body26 [.call sysIx sysInfos sysSigners b b' true (.atom b b')]
          (.call tokIx infos2 signers b' c true (.atom b' c)) (.seq (.atom c w1) (.atom w1 w2)))) ∧
      AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token := by
  have hET : entryIx ≠ tokIx := by intro h; apply different; rw [← hE, h, hT]
  have hES : entryIx ≠ sysIx := by intro h; apply poolNotSystem; rw [← hE, h, hS]
  have hST : sysIx ≠ tokIx := by intro h; apply systemNotToken; rw [← hS, h, hT]
  let exec : Exec6 := fun ix st =>
    if ix = tokIx ∧ st = b' then some c
    else if ix = sysIx ∧ st = b then some b'
    else if ix = entryIx ∧ st = b then some w2 else none
  refine ⟨fun _ _ => True, exec, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_⟩
    · simp [Invoke6, exec, hET, hES]
    · simp [Execution21.Valid, Body26, Invoke6, exec, Execution21.post, Execution21.pre, hST, hST.symm]
    · simp [Body26, Execution21.post]
  · intro _
    simp only [PoolRules45, Body26, List.foldr, hE, hS]
    exact ⟨fun _ => own0, fun h => absurd hT h, own1, own2⟩
  · intro mint pda initial init ix b2 a2 key hex hprog _ live _
    simp only [exec] at hex
    split_ifs at hex with h1 h2 h3
    · injection hex with hex
      obtain ⟨hix, hb⟩ := h1
      subst hb
      subst hex
      exact ⟨live_len45 _ live, pack key⟩
    · obtain ⟨hix, _⟩ := h2
      rw [hix, hS] at hprog
      exact absurd hprog systemNotToken
    · obtain ⟨hix, _⟩ := h3
      rw [hix, hE] at hprog
      exact absurd hprog different

#print axioms sys_shape47
end AspisRefine.BorrowFix47
end
