import AspisKeepKinds45

/-! Round 45, part 3. `keep45`: for each of the six Pool kinds (`Tx41`), the vault's custody
configuration bytes and live state byte after the transaction are those before it (`Inv44`).

Statement. For `x : Tx41 pool token t rss` with `x.vault = key`, `init : Initial11 token mint pda initial`,
the adopted trace relation `Raw6 writes exec` at the kind's root, the candidate projection
`transferPacks45 exec token` of the adopted round 12 row, and the owner-change projection `PoolRules45` at
the root's atoms: `Inv44 initial key t.1.before → Inv44 initial key t.1.after`.

Proof. Entry preprocessing keeps the invariant (`inv_entry44`); the single root of the transaction is
threaded from the entry to the tentative state (`thread_roots44`); on the root, `tree45` applies, with the
physical facts from `layer2_all_kinds41` and the receipts from `receipts_transfer45`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

theorem keep45 {pool token key : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)} (x : Tx41 pool token t rss)
    (vault : x.vault = key) (mint pda : solana_pubkey.Pubkey) (init : Initial11 token mint pda initial)
    (writes : Writes6) (exec : Exec6) (trace : Raw6 writes exec (kindRoot45 x))
    (spl : AspisContracts.SPL_LEGACY_EXEC21.transferPacks45 exec token)
    (rules : PoolRules45 token pool (kindRoot45 x))
    (inv : Inv44 initial key t.1.before) : Inv44 initial key t.1.after := by
  subst vault
  obtain ⟨system, f⟩ := kindFacts45 x
  obtain ⟨⟨-, ph⟩, -, allOK⟩ := (layer2_all_kinds41 x).1
  simp only [f.committed, if_true] at ph
  obtain ⟨-, -, -, roots⟩ := ph
  have rootMem : kindRoot45 x ∈ t.2.map Prod.fst := by rw [f.soleRoot]; simp
  obtain ⟨r, hr, hre⟩ := List.mem_map.mp rootMem
  obtain ⟨-, ep, fr, ne, -, -⟩ := roots r hr
  rw [hre] at ep fr ne
  have rootIn : kindRoot45 x ∈ t.1.instructions := by rw [f.rootEnumeration, f.soleRoot]; simp
  have ab : AllCallsSucceeded (kindRoot45 x) := allOK f.committed _ rootIn
  have entryInv := inv_entry44 system token x.vault initial init.1 t.1 f.preprocess f.systemDifferent inv
  have result := thread_roots44 (Inv44 initial x.vault) (fun _ => True) t.1.instructions t.1.entry
    t.1.tentative f.threading (by
      intro e he pre
      have hroot : e = kindRoot45 x := by
        rw [f.rootEnumeration, f.soleRoot] at he
        simpa using he
      subst hroot
      exact ⟨trivial, tree45 writes exec pool token x.vault mint pda initial init spl _ pool [] ab trace ep
        fr ne (receipts_transfer45 x) rules pre.1 pre.2⟩) entryInv
  have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after, f.committed]
  rw [endpoint]
  exact result.2

#print axioms keep45
end AspisRefine.BorrowFix45
end
