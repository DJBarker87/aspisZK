import AspisTagTwelve47

/-! Round 47, part 2. The tree lemma and `keep` for the six Pool kinds with the Token clause restricted to the
instruction tag 12 (TransferChecked), which part 1 shows is the only Token instruction of the six kinds.

`tag12Packs47 exec token` is the statement of `pack_tag12_of_rows46` (AspisTransferPacks46.lean:112) as a named
proposition: the packing conclusion for a successful `exec ix b = some a` of a Token instruction with first data byte 12.
It follows from the adopted `poolAmount12` and the identification `execLink46` alone (`tag12Packs47_of_rows47`).
`tree47` is `tree45` (AspisKeepTree45.lean:56) with `transferPacks45` replaced by `tag12Packs47` and the receipt premise
"every Token receipt decodes as a transfer" replaced by "every Token receipt has first data byte 12"; the proof is the same
induction. `keep47` is `keep45` with those two replacements. Nothing about tag 3 is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Split11

def _root_.AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47
    (exec : Exec6) (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1),
    Initial11 token mint pda initial →
    ∀ (ix : solana_instruction.Instruction) (b a : PhysicalAccountState) (key : solana_pubkey.Pubkey),
      exec ix b = some a → ix.program_id = token → ix.data.val.head? = some (12#u8) →
      Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
      72 ≤ (b key).copied_data.deref.val.length ∧ transferBytes4 (b key) (a key)
end AspisX2
namespace AspisRefine.BorrowFix47
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

theorem tag12Packs47_of_rows47 (u : InvocationPostState) (s : SignedInvocationPostState) (exec : Exec6)
    (token : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (link : AspisContracts.SPL_LEGACY_EXEC21.execLink46 u s exec) :
    AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token :=
  fun mint pda initial init ix b a key ex tok tag live config =>
    AspisRefine.BorrowFix46.pack_tag12_of_rows46 u s exec token spl link mint pda initial init ix b a key
      ex tok tag live config

theorem tree47 (writes : Writes6) (exec : Exec6) (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) (e : Execution21) :
    ∀ (cur : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey),
      AllCallsSucceeded e → Raw6 writes exec e → Endpoints4 pool token anc e →
      Frames4 pool token key anc e → Nested4 pool token anc e →
      (∀ r ∈ scopedReceipts16 token anc e, r.1.data.val.head? = some (12#u8)) →
      PoolRules45 token cur e →
      custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial → Live11 (e.pre key) →
      custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧ Live11 (e.post key) := by
  induction e with
  | atom b a =>
    intro cur anc ab valid ep fr ne rc ru entry live
    have live' : Live11 (b key) := live
    have owner : (a key).copied_owner = (b key).copied_owner := owner_kept_live44 cur key b a ru live'
    have data : (a key).copied_data = (b key).copied_data := fr
    refine ⟨?_, ?_⟩
    · change custodyConfigurationBytes (a key) = _
      have : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
        simp only [custodyConfigurationBytes, owner, data]
      exact this.trans entry
    · change Live11 (a key)
      unfold Live11 stateByte11 at *
      rw [data]; exact live'
  | seq x y ihx ihy =>
    intro cur anc ab valid ep fr ne rc ru entry live
    have first := ihx cur anc ab.1 valid.1 ep.2.1 fr.1 ne.1
      (fun r hr => rc r (by simp [scopedReceipts16, hr])) ru.1 entry live
    have link : x.post = y.pre := ep.1
    have second := ihy cur anc ab.2 valid.2.1 ep.2.2 fr.2 ne.2
      (fun r hr => rc r (by simp [scopedReceipts16, hr])) ru.2
      (by rw [← link]; exact first.1) (by rw [← link]; exact first.2)
    exact second
  | call ix infos signers b a success body ih =>
    intro cur anc ab valid ep fr ne rc ru entry live
    obtain ⟨hs, abb⟩ := ab
    subst hs
    have postEq : (Execution21.call ix infos signers b a true body).post = a := by
      simp [Execution21.post]
    have entry' : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial := entry
    have live' : Live11 (b key) := live
    by_cases isToken : ix.program_id = token
    · have execEq : exec ix b = some a := valid.1
      have rcTok : ix.data.val.head? = some (12#u8) :=
        rc (ix, anc) (by simp [scopedReceipts16, isToken])
      obtain ⟨size, bytes⟩ := spl mint pda initial init ix b a key execEq isToken rcTok live' entry'
      have sp := AspisRefine.Pool.VaultConfig.Handlers12.raw_split12 (b key) (a key) size bytes
      rw [postEq]
      refine ⟨sp.1.trans entry', ?_⟩
      unfold Live11
      rw [sp.2]
      exact live'
    · have guard : ix.program_id = pool → anc = [] := by
        intro hp
        by_contra hne
        exact absurd (ne.1 hp hne) (by simp)
      obtain ⟨hpre, hpost, epb⟩ := ep rfl isToken guard
      have child := ih ix.program_id (anc ++ [ix.program_id]) abb valid.2.1 epb
        (fr rfl isToken guard) (ne.2 rfl isToken)
        (fun r hr => rc r (by simp [scopedReceipts16, isToken, hr])) (ru isToken)
        (by rw [hpre]; exact entry') (by rw [hpre]; exact live')
      rw [hpost] at child
      rw [postEq]
      exact child

#print axioms tree47

theorem keep47 {pool token key : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)} (x : Tx41 pool token t rss)
    (vault : x.vault = key) (mint pda : solana_pubkey.Pubkey) (init : Initial11 token mint pda initial)
    (writes : Writes6) (exec : Exec6) (trace : Raw6 writes exec (kindRoot45 x))
    (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token)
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
      exact ⟨trivial, tree47 writes exec pool token x.vault mint pda initial init spl _ pool [] ab trace ep
        fr ne (receipts_tag12_47 x) rules pre.1 pre.2⟩) entryInv
  have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after, f.committed]
  rw [endpoint]
  exact result.2

#print axioms keep47
end AspisRefine.BorrowFix47
end
