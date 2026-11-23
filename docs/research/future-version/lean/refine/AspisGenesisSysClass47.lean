import AspisSysShape47
import AspisTxGenesisSystem42

/-! Round 47, part 3b. Kind 3 (FreshGenesis, System-created page), create_account branch: the kind class `TxClass47.kind` is
inhabited by the round 42 transaction, with `trace` (`Raw6` at the genesis System root `GenesisSysRoot38`), `rules`
(`PoolRules45`: the System call's atom keeps every owner except the page's, whose change from the System program to the Pool
is an instance of `RuntimeOwnerChange8 system system true []`, the page being System-owned, writable and with empty data in the
entry world; the lane and page-prefix atoms are `Splice10` writes) and `spl` (`tag12Packs47`, from `copies_pack46` on the
state after the System call). The System call's body is the concrete atom of round 38, not an existentially closed leg.
Hypotheses: those of `tx_witness42_genesisSystem`, unchanged, and no other. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix47
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.Payment AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31 AspisRefine.BorrowFix38 AspisRefine.BorrowFix40
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix16 AspisRefine.BorrowFix41 AspisRefine.BorrowFix40G
open AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45 AspisRefine.BorrowFix46
open AspisRefine.Pool.VaultCons.Trace6
attribute [local instance] Classical.propDecidable

theorem b'_other47 (c : Ctx38) (key : solana_pubkey.Pubkey) (h2 : key ≠ (c.a 2).key) (h8 : key ≠ (c.a 8).key) :
    b'38 c key = b38 c key := by
  simp [b'38, h2, h8]

theorem owner_other47 (c : Ctx38) (key : solana_pubkey.Pubkey) (h2 : key ≠ (c.a 2).key)
    (h82 : (c.a 8).key ≠ (c.a 2).key) :
    (b'38 c key).copied_owner = (b38 c key).copied_owner := by
  by_cases h8 : key = (c.a 8).key
  · subst h8; simp [b'38, h82]
  · simp [b'38, h2, h8]

theorem tx_class47_genesisSystem
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent rentS : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (m lam : U64) (ix : solana_instruction.Instruction)
    (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (distinct : Distinct28 (Accounts38 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (systemKey : (raw 9).key = system)
    (nonzeroKeys : NonzeroKeyDomain28 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt28
      (Accounts38 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (zeroLamports : lamports (Accounts38 pool token loader system nativeLoader raw 2).lamports = 0#u64)
    (builderEq : solana_system_interface.instruction.create_account (raw 8).key (raw 2).key
      (core.cmp.impls.OrdU64.max m 1#u64) 8256#u64 pool = .ok ix) :
    let a := Accounts38 pool token loader system nativeLoader raw
    let V := V38 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize),
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
      (AspisRefine.PoolHash27.GenesisTree27 empty)
    let images := EntryImages38 token base bytes masterImage laneImage
    let cells := Cells28 a images
    let c : Ctx38 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
    let root := GenesisSysRoot38 c
    ObsConsistent38 pool token loader system nativeLoader vaultAuthority zero rent rentS a V bytes images g r lamports
      back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump
      m (core.cmp.impls.OrdU64.max m 1#u64) lam ix (CreatedPage30 pool lam)
      (SeedsBump30 (bytes 1) 0#u64 pageBump) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs38 pool token loader system nativeLoader vaultAuthority rent rentS a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back m lam ix →
     HandlerSuccess38 pool a rent runtime runtime ∧
     Antecedent40 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction28 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root ∧
     ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
     (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
     ∀ (initial : account_write.AccountCopyV1),
     TxClass47 pool token (a 6).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
       (Rss42 token root)) := by
  have w := AspisRefine.BorrowFix40G.genesis_system_witness40c pool token loader system nativeLoader vaultAuthority
    raw deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump base rest rent
    rentS runtime lamports m lam ix g r back fixed keyReturnTotality programsDifferent poolNotSystem
    systemTokenRow builderRow boundRow existRow distinct tokenKey systemKey nonzeroKeys separation
    nonzeroBindings chunks zeroLamports builderEq
  dsimp only at w ⊢
  obtain ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, consistent, final⟩ := w
  refine ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, consistent, ?_⟩
  intro carried clone obs
  obtain ⟨handler, ant, frames, rowS⟩ := final carried clone obs
  refine ⟨handler, ant, frames, rowS, ?_⟩
  intro fp prior nonce nonceSystem initial
  obtain ⟨systemId, tokenId⟩ := ids26_42 ant.1
  have systemNotToken : system ≠ token := systemTokenRow system token systemId tokenId
  obtain ⟨s, sid, hs⟩ := builderRow _ _ _ _ _ ix builderEq
  have sEq : s = system := Result.ok_injective (sid.symm.trans systemId)
  rw [sEq] at hs
  have sysNotPool : ix.program_id ≠ pool := by
    rw [hs]; exact fun h => poolNotSystem h.symm
  let a := Accounts38 pool token loader system nativeLoader raw
  let V := V38 pool token loader raw
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
    (AspisRefine.PoolHash27.GenesisTree27 empty)
  let images := EntryImages38 token base bytes masterImage laneImage
  let cells := Cells28 a images
  let c : Ctx38 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
    Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
  let x := Tx41.genesisSystemCreated system _ _ _ _ _ _ _ _ _ _ _ ⟨systemTokenRow, boundRow⟩ ant frames rowS
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_genesisSysRoot42 _ programsDifferent sysNotPool))
  have uniqueA : Function.Injective (fun i : Fin 10 => (a i.val).key) := by
    intro i j h; apply Fin.ext; exact distinct i.val j.val i.isLt j.isLt h
  have handlesA : Function.Injective (fun i : Fin 10 => (a i.val).data) :=
    data_handles_distinct28 a g separation uniqueA
  obtain ⟨-, -, v3, v4, v5, v6, v7⟩ := view38_at pool token loader system nativeLoader raw
  have v4' : V 4 = a 4 := v4
  have v6' : V 6 = a 6 := v6
  have k42 : (a 4).key ≠ (a 2).key := fun h => absurd (distinct 4 2 (by decide) (by decide) h) (by decide)
  have k48 : (a 4).key ≠ (a 8).key := fun h => absurd (distinct 4 8 (by decide) (by decide) h) (by decide)
  have k62 : (a 6).key ≠ (a 2).key := fun h => absurd (distinct 6 2 (by decide) (by decide) h) (by decide)
  have k68 : (a 6).key ≠ (a 8).key := fun h => absurd (distinct 6 8 (by decide) (by decide) h) (by decide)
  have k46 : (V 4).key ≠ (V 6).key := by
    rw [v4', v6']; exact fun h => absurd (distinct 4 6 (by decide) (by decide) h) (by decide)
  have e4 : b'38 c (V 4).key = InfoCopy10 cells lamports (V 4) := by
    rw [v4']
    exact (b'_other47 c _ k42 k48).trans (entry_world_at28 a distinct cells lamports rest 4 (by decide))
  have e6 : b'38 c (V 6).key = InfoCopy10 cells lamports (V 6) := by
    rw [v6']
    exact (b'_other47 c _ k62 k68).trans (entry_world_at28 a distinct cells lamports rest 6 (by decide))
  have c4 : cells (V 4).data = (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) 1#u8).copied_data.deref := by
    rw [v4']
    have := cells_at28 a images handlesA ⟨4, by decide⟩
    simpa [images, EntryImages38] using this
  have c6 : cells (V 6).data = (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) 0#u8).copied_data.deref := by
    rw [v6']
    have := cells_at28 a images handlesA ⟨6, by decide⟩
    simpa [images, EntryImages38] using this
  have pageEntry : b38 c (a 2).key = InfoCopy10 cells lamports (a 2) :=
    entry_world_at28 a distinct cells lamports rest 2 (by decide)
  have pageData : (b38 c (a 2).key).copied_data.deref.val = [] := by
    rw [pageEntry]
    have h2 := cells_at28 a images handlesA ⟨2, by decide⟩
    have h2' : (cells (a 2).data).val = [] := by
      have : (cells (a 2).data) = Slice.from [] (by simp) := by simpa [images, EntryImages38] using h2
      rw [this]; rfl
    simpa [InfoCopy10, alloc.vec.Vec.deref, alloc.vec.Vec.val] using h2'
  have k82 : (a 8).key ≠ (a 2).key := fun h => absurd (distinct 8 2 (by decide) (by decide) h) (by decide)
  have own0 : OwnerRow44 system (b38 c) (b'38 c) := by
    intro key hne
    by_cases hp : key = (a 2).key
    · subst hp
      refine ⟨true, ?_, rfl, ?_⟩
      · rw [pageEntry]; simp [InfoCopy10, a, Accounts38]
      · rw [pageData]; simp
    · exact absurd (owner_other47 c key hp k82) hne
  obtain ⟨writes, exec, trace, rules, spl⟩ := sys_shape47 pool token system programsDifferent poolNotSystem
    systemNotToken (EntryInstruction28 pool a) ix (Plan14 token V).instruction rfl hs rfl
    (Entry26 (layout26 .genesis) a) (SystemInfos26 (layout26 .genesis) a) (Settle26 (layout26 .genesis) a)
    [(a 8).key,(a 2).key] [(a 5).key]
    (b38 c) (b'38 c) (c38 c) (w1_38 c) (w2_38 c) own0
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (fun key => copies_pack46 token V cells lamports base (b'38 c) (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) k46 e4 e6 c4 c6 key)
  exact TxClass47.kind x rfl writes exec trace rules spl

#print axioms tx_class47_genesisSystem
end AspisRefine.BorrowFix47
end
