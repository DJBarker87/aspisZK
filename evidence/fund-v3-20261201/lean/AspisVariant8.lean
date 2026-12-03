import AspisVaultTerminalPrefix8
import AspisParseReplace

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Prefix8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 Primitive3
open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The only change a clean Token transfer makes to a Token account's physical copy: same owner and
either identical data or the eight amount bytes replaced (the data is then still a Token image). -/
def Variant8 (e c : account_write.AccountCopyV1) : Prop :=
  c.copied_owner = e.copied_owner ∧
  (c.copied_data.deref = e.copied_data.deref ∨
    (72 ≤ e.copied_data.deref.val.length ∧ ∃ amt : List U8, amt.length = 8 ∧
      c.copied_data.deref.val = replaceAmount e.copied_data.deref.val amt))

theorem variant_refl8 (e : account_write.AccountCopyV1) : Variant8 e e := ⟨rfl, Or.inl rfl⟩

theorem variant_of_config8 (e c : account_write.AccountCopyV1) (h : systemConfig5 c = systemConfig5 e) :
    Variant8 e c := ⟨congrArg Prod.fst h, Or.inl (congrArg (fun x => x.deref) (congrArg Prod.snd h))⟩

theorem variant_config8 (e c : account_write.AccountCopyV1) (h : Variant8 e c) :
    configurationBytes c = configurationBytes e := by
  obtain ⟨ho, hd⟩ := h
  refine Prod.ext ho ?_
  rcases hd with same | ⟨size, amt, hl, packed⟩
  · simp only [configurationBytes, same]
  · simp only [configurationBytes, packed]
    exact replaceAmount_configuration _ _ size hl

theorem variant_trans8 (e b c : account_write.AccountCopyV1) (hb : Variant8 e b)
    (size : 72 ≤ b.copied_data.deref.val.length) (raw : transferBytes4 b c) : Variant8 e c := by
  obtain ⟨ho, hd⟩ := hb
  refine ⟨raw.1.trans ho, ?_⟩
  rcases raw.2 with same | ⟨amt, hl, packed⟩
  · rcases hd with eq | ⟨esize, amt0, hl0, packed0⟩
    · left
      exact Slice.ext _ _ (same.trans (congrArg (fun x : Slice U8 => x.val) eq))
    · right
      exact ⟨esize, amt0, hl0, same.trans packed0⟩
  · rcases hd with eq | ⟨esize, amt0, hl0, packed0⟩
    · right
      refine ⟨by rw [← eq]; exact size, amt, hl, ?_⟩
      rw [packed, eq]
    · right
      refine ⟨esize, amt, hl, ?_⟩
      rw [packed, packed0]
      exact replace_replace _ _ _ hl0 esize

theorem parse_of_variant8 (bytes cur : Slice U8) (t : vault.LegacyTokenAccountV1)
    (hp : vault.parse_legacy_token_account_v1 bytes = .ok (.Ok t))
    (hv : cur = bytes ∨ ∃ amt : List U8, amt.length = 8 ∧ cur.val = replaceAmount bytes.val amt) :
    ∃ t', vault.parse_legacy_token_account_v1 cur = .ok (.Ok t') ∧ t'.is_native = t.is_native ∧
      (Clean t → Clean t') := by
  rcases hv with same | ⟨amt, hl, packed⟩
  · subst same; exact ⟨t, hp, rfl, id⟩
  · obtain ⟨t', hp', _, _, hd, hn, hdl, hc⟩ := parse_replace_amount bytes cur amt packed hl t hp
    refine ⟨t', hp', hn, ?_⟩
    intro hcl
    obtain ⟨c1, c2, c3, c4⟩ := hcl
    exact ⟨hd.trans c1, hdl.trans c2, hc.trans c3, hn.trans c4⟩

/-- The domain of a Token transfer survives a previous transfer on the same account. -/
theorem physical_domain_variant8
    (entry before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (key token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (owner : (entry key).copied_owner = token)
    (hv : Variant8 (entry key) (before key))
    (source dest : solana_account_info.AccountInfo)
    (rs : ReadDomain8 source true) (rd : ReadDomain8 dest false)
    (ne : source.key ≠ dest.key) (addressed : key = source.key ∨ key = dest.key) :
    transferVault4 before source.key dest.key key := by
  refine ⟨addressed,?_⟩
  have own : (before key).copied_owner = token := hv.1.trans owner
  have cur : ∀ bytes : Slice U8, bytes = (entry key).copied_data.deref →
      ((before key).copied_data.deref = bytes ∨
        ∃ amt : List U8, amt.length = 8 ∧ (before key).copied_data.deref.val = replaceAmount bytes.val amt) := by
    intro bytes hb
    subst hb
    rcases hv.2 with same | ⟨_, amt, hl, packed⟩
    · exact Or.inl same
    · exact Or.inr ⟨amt, hl, packed⟩
  rcases addressed with same | same
  · obtain ⟨g,release,bytes,t,hb,hd,hp,native,clean⟩ := rs
    have image := borrow source g release bytes hb hd
    rw [← same] at image
    obtain ⟨t', hp', hn, hcl⟩ := parse_of_variant8 bytes _ t hp (cur bytes image)
    refine ⟨t',token,tokenId,own,hp',?_,hn.trans native,fun _ => hcl (clean rfl)⟩
    rw [token_parse_length _ t' hp']; omega
  · obtain ⟨g,release,bytes,t,hb,hd,hp,native,_⟩ := rd
    have image := borrow dest g release bytes hb hd
    rw [← same] at image
    obtain ⟨t', hp', hn, hcl⟩ := parse_of_variant8 bytes _ t hp (cur bytes image)
    refine ⟨t',token,tokenId,own,hp',?_,hn.trans native,?_⟩
    · rw [token_parse_length _ t' hp']; omega
    · intro equal
      exact False.elim (ne (equal.symm.trans same))

/-- One logged exact settlement call (the withdrawal settlement, or the cloned fee settlement at
relative start 0) moves a Token-owned account's physical copy within its Variant8 class. -/
theorem variant_stage8
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (entry key).copied_data.deref))
    (accs : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (st : Usize) (p : vault.LegacyWithdrawalTransferPlanV1)
    (source dest : solana_account_info.AccountInfo)
    (rs : ReadDomain8 source true) (rd : ReadDomain8 dest false) (ne : source.key ≠ dest.key)
    (built : transferChecked4 p.instruction source.key dest.key)
    (writable : ∀ key, instructionWritable p.instruction key ↔ key = source.key ∨ key = dest.key)
    (r after : processor.SolanaPoolCpiRuntimeV1) (initial : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (hc : pair_forest.settle_terminal_withdrawal_v1 (logged solana) (r,[]) accs master st (some (.Spl p)) =
      .ok (.Ok (),(after,calls)))
    (key token : solana_pubkey.Pubkey) (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (owner : (entry key).copied_owner = token)
    (hv : Variant8 (entry key) (fold u s v w entry initial key)) :
    Variant8 (entry key) (fold u s v w entry (initial ++ calls.map Entry.pool) key) := by
  obtain ⟨infos,poolBytes,va,da,call,log⟩ := settlement_log solana r after [] calls accs master st p hc
  have logEq : initial ++ calls.map Entry.pool = initial ++ [.pool (.invoke_signed_copy_two_v1 r after p.instruction
      (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (va,da)))] := by
    simpa only [log,List.nil_append,List.map_cons,List.map_nil] using rfl
  have ok := raw_copy_two8 copySuccess _ _ _ _ _ _ _ _ call
  have executeOk : execute p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
      0#usize 2#usize = .ok (.Ok (va,da)) := by
    change processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
      r p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = _ at call
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1 at call
    rw [← boundary]
    raw_success8 call
  rw [logEq,fold_append]
  change Variant8 (entry key) (s p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
    (fold u s v w entry initial) key)
  by_cases addressed : instructionWritable p.instruction key
  · have domain := physical_domain_variant8 entry (fold u s v w entry initial) borrow key token tokenId owner hv
      source dest rs rd ne ((writable key).mp addressed)
    obtain ⟨t,tp,_,_,_,size,_,_⟩ := domain.2
    exact variant_trans8 _ _ _ hv size (tokenRow.2 _ _ _ _ _ _ _ built domain ok)
  · rw [frame _ _ _ _ _ _ _ _ executeOk key addressed]
    exact hv

end AspisRefine.Pool.VaultConfig.Prefix8
end
