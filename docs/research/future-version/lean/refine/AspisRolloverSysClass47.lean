import AspisSysShape47
import AspisTxRolloverSystem42

/-! Round 47, part 3c. Kind 4 (FreshRollover, System-created page), create_account branch: the kind class `TxClass47.kind` is
inhabited by the round 42 transaction, as `tx_class47_genesisSystem` for kind 3 (AspisGenesisSysClass47.lean), over the rollover root
`RolloverRoot30` (page 3 created, payer 9 debited, Token window accounts 5 and 7). The owner row at the System call's atom is
`RuntimeOwnerChange8 system system true []` for the page, System-owned, writable and empty in the entry world. Hypotheses: those of
`tx_witness42_rolloverSystem`, unchanged, and no other. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix47
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix30 AspisRefine.BorrowFix31 AspisRefine.PoolHash3 AspisRefine.PoolHash30
open AspisRefine.PoolHash2 AspisRefine.Pool AspisRefine.Payment AspisRefine.BorrowFix40R
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix16 AspisRefine.BorrowFix41
open AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45 AspisRefine.BorrowFix46
open AspisRefine.Pool.VaultCons.Trace6
attribute [local instance] Classical.propDecidable

theorem b'_other47r (c : Ctx30) (key : solana_pubkey.Pubkey) (h2 : key ≠ (c.a 3).key) (h8 : key ≠ (c.a 9).key) :
    b'30 c key = b30 c key := by
  simp [b'30, h2, h8]

theorem owner_other47r (c : Ctx30) (key : solana_pubkey.Pubkey) (h2 : key ≠ (c.a 3).key)
    (h82 : (c.a 9).key ≠ (c.a 3).key) :
    (b'30 c key).copied_owner = (b30 c key).copied_owner := by
  by_cases h8 : key = (c.a 9).key
  · subst h8; simp [b'30, h82]
  · simp [b'30, h2, h8]

theorem tx_class47_rolloverSystem
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump0 pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent rentS : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (m lam : U64) (ix : solana_instruction.Instruction)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (distinct : Distinct30 (Accounts30 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token) (systemKey : (raw 10).key = system)
    (nonzeroKeys : NonzeroKeyDomain30 token (Accounts30 pool token loader system nativeLoader raw))
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30
      (Accounts30 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (zeroLamports : lamports (Accounts30 pool token loader system nativeLoader raw 3).lamports = 0#u64)
    (builderEq : solana_system_interface.instruction.create_account (raw 9).key (raw 3).key
      (core.cmp.impls.OrdU64.max m 1#u64) 8256#u64 pool = .ok ix) :
    let a := Accounts30 pool token loader system nativeLoader raw
    let V := V30 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize),
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
    let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
    let images := EntryImages30 token base bytes masterImage laneImage pageImage
    let cells := Cells30 a images
    let c : Ctx30 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
    let root := RolloverRoot30 c
    ObsConsistent30 pool token loader system nativeLoader vaultAuthority zero rent rentS a V bytes images g r lamports
      back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump
      pageBump m (core.cmp.impls.OrdU64.max m 1#u64) lam ix (CreatedPage30 pool lam)
      (SeedsBump30 (bytes 1) 1#u64 pageBump) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs30 pool token loader system nativeLoader vaultAuthority rent rentS a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump0 pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back m lam ix →
     HandlerSuccess30 pool a rent runtime runtime ∧
     Antecedent40 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction30 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root ∧
     ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
     (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
     ∀ (initial : account_write.AccountCopyV1),
     TxClass47 pool token (a 7).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
       (Rss42 token root)) := by
  have w := AspisRefine.BorrowFix40R.rollover_system_witness40rc pool token loader system nativeLoader vaultAuthority
    raw deployment registry authority binding masterBump laneBump pageBump0 pageBump vaultBump authorityBump base rest rent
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
  let a := Accounts30 pool token loader system nativeLoader raw
  let V := V30 pool token loader raw
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
  let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
  let images := EntryImages30 token base bytes masterImage laneImage pageImage
  let cells := Cells30 a images
  let c : Ctx30 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
    Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
  let x := Tx41.rolloverSystemCreated system _ _ _ _ _ _ _ _ _ _ _ ⟨systemTokenRow, boundRow⟩ ant frames rowS
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_rolloverSysRoot42 _ programsDifferent sysNotPool))
  have uniqueA : Function.Injective (fun i : Fin 11 => (a i.val).key) := by
    intro i j h; apply Fin.ext; exact distinct i.val j.val i.isLt j.isLt h
  have handlesA : Function.Injective (fun i : Fin 11 => (a i.val).data) :=
    data_handles_distinct30 a g separation uniqueA
  obtain ⟨-, -, v3, v4, v5, v6, v7⟩ := view30_at pool token loader system nativeLoader raw
  have v4' : V 4 = a 5 := v4
  have v6' : V 6 = a 7 := v6
  have k53 : (a 5).key ≠ (a 3).key := fun h => absurd (distinct 5 3 (by decide) (by decide) h) (by decide)
  have k59 : (a 5).key ≠ (a 9).key := fun h => absurd (distinct 5 9 (by decide) (by decide) h) (by decide)
  have k73 : (a 7).key ≠ (a 3).key := fun h => absurd (distinct 7 3 (by decide) (by decide) h) (by decide)
  have k79 : (a 7).key ≠ (a 9).key := fun h => absurd (distinct 7 9 (by decide) (by decide) h) (by decide)
  have k46 : (V 4).key ≠ (V 6).key := by
    rw [v4', v6']; exact fun h => absurd (distinct 5 7 (by decide) (by decide) h) (by decide)
  have e4 : b'30 c (V 4).key = InfoCopy10 cells lamports (V 4) := by
    rw [v4']
    exact (b'_other47r c _ k53 k59).trans (entry_world_at30 a distinct cells lamports rest 5 (by decide))
  have e6 : b'30 c (V 6).key = InfoCopy10 cells lamports (V 6) := by
    rw [v6']
    exact (b'_other47r c _ k73 k79).trans (entry_world_at30 a distinct cells lamports rest 7 (by decide))
  have c4 : cells (V 4).data = (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) 1#u8).copied_data.deref := by
    rw [v4']
    have := cells_at30 a images handlesA ⟨5, by decide⟩
    simpa [images, EntryImages30] using this
  have c6 : cells (V 6).data = (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) 0#u8).copied_data.deref := by
    rw [v6']
    have := cells_at30 a images handlesA ⟨7, by decide⟩
    simpa [images, EntryImages30] using this
  have pageEntry : b30 c (a 3).key = InfoCopy10 cells lamports (a 3) :=
    entry_world_at30 a distinct cells lamports rest 3 (by decide)
  have pageData : (b30 c (a 3).key).copied_data.deref.val = [] := by
    rw [pageEntry]
    have h2 := cells_at30 a images handlesA ⟨3, by decide⟩
    have h2' : (cells (a 3).data).val = [] := by
      have : (cells (a 3).data) = Slice.from [] (by simp) := by simpa [images, EntryImages30] using h2
      rw [this]; rfl
    simpa [InfoCopy10, alloc.vec.Vec.deref, alloc.vec.Vec.val] using h2'
  have k93 : (a 9).key ≠ (a 3).key := fun h => absurd (distinct 9 3 (by decide) (by decide) h) (by decide)
  have own0 : OwnerRow44 system (b30 c) (b'30 c) := by
    intro key hne
    by_cases hp : key = (a 3).key
    · subst hp
      refine ⟨true, ?_, rfl, ?_⟩
      · rw [pageEntry]; simp [InfoCopy10, a, Accounts30]
      · rw [pageData]; simp
    · exact absurd (owner_other47r c key hp k93) hne
  obtain ⟨writes, exec, trace, rules, spl⟩ := sys_shape47 pool token system programsDifferent poolNotSystem
    systemNotToken (EntryInstruction30 pool a) ix (Plan14 token V).instruction rfl hs rfl
    (Entry26 (layout26 .rollover) a) (SystemInfos26 (layout26 .rollover) a) (Settle26 (layout26 .rollover) a)
    [(a 9).key,(a 3).key] [(a 6).key]
    (b30 c) (b'30 c) (c30 c) (w1_30 c) (w2_30 c) own0
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (fun key => copies_pack46 token V cells lamports base (b'30 c) (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) k46 e4 e6 c4 c6 key)
  exact TxClass47.kind x rfl writes exec trace rules spl

#print axioms tx_class47_rolloverSystem
end AspisRefine.BorrowFix47
end
