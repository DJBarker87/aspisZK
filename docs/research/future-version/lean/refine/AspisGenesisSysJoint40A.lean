import AspisGenesisSysLegs40
import AspisGenesisSysPrepare39

/-! Round 40, item 3, genesis, `allocate` + `assign` branch (the page holds `L` lamports,
`L ≥ required`, so no transfer). `genesis_system_witness40a`: one tuple for every premise of
`deposit_layer1_40_genesis`,

  `HandlerSuccess38 ∧ Antecedent40 ∧ CpiFrames26 root ∧ SystemBodies26 system root`,

together with `ObsConsistent40`, on the tree `GenesisRoot39 c` whose System leg is the two
calls `allocate`, `assign`. `Antecedent40` contains `HelperLink40` on the canonical
decomposition (the helper's instruction list is `[ixA, ixG]`, from the emitted
`fresh_account_creation_amounts_v1` at the page's `L` lamports) and `LastSystemCopyRow40` (the
adopted copy-out row at the occurrence's own seeds and index). The balance observations are
those of the tuple: the page holds `L ≥ required` lamports at entry (`pageLamports`,
`ObsCreateA39`), no lamports move, and the created page holds `lam = L` (`lamEq`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40G
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.Payment AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31 AspisRefine.BorrowFix38 AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

/-- The consistency check of the System-leg externals: each is a singleton list. -/
def CreateC40a (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m : U64) (ixA ixG : solana_instruction.Instruction)
    (lam : U64) (laneBytes : Array U8 32#usize) (pageBump : U8) : Prop :=
  Functional13 [((),Result.ok (core.result.Result.Ok rentS :
    core.result.Result solana_rent.Rent solana_program_error.ProgramError))] ∧
  Functional13 [((rentS,8256#usize),Result.ok m)] ∧
  Functional13 [(((a 2).key,8256#u64),Result.ok ixA)] ∧
  Functional13 [(((a 2).key,pool),Result.ok ixG)] ∧
  Functional13 [((ixA,SysSlice31 (a 8) (a 2) (a 9),SignerSeeds30 (SeedsBump30 laneBytes 0#u64 pageBump)),
    Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))] ∧
  Functional13 [((ixG,SysSlice31 (a 8) (a 2) (a 9),SignerSeeds30 (SeedsBump30 laneBytes 0#u64 pageBump),1#usize),
    Result.ok (core.result.Result.Ok (CreatedPage30 pool lam) :
      core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))]

theorem createC40a (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m : U64) (ixA ixG : solana_instruction.Instruction)
    (lam : U64) (laneBytes : Array U8 32#usize) (pageBump : U8) :
    CreateC40a pool a rentS m ixA ixG lam laneBytes pageBump :=
  ⟨functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
   functional_singleton14 _ _,functional_singleton14 _ _⟩

/-- `HelperLink40` holds of the witness trace. -/
theorem helper_link_witness40a (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey) (c : Ctx39)
    (ixA ixG : solana_instruction.Instruction) (rentS : solana_rent.Rent) (m L : U64)
    (hleg : c.leg = legA40 c.pool c.a ixA ixG c.lam)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c)))
    (systemToken : system ≠ c.token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (nonzero : L ≠ 0#u64) (enough : (core.cmp.impls.OrdU64.max m 1#u64).val ≤ L.val)
    (signer8 : (c.a 8).is_signer = true) (writable8 : (c.a 8).is_writable = true)
    (executable8 : (c.a 8).executable = false) (owner8 : (c.a 8).owner = system)
    (key9 : (c.a 9).key = system) (owner9 : (c.a 9).owner = nativeLoader)
    (executable9 : (c.a 9).executable = true) (signer9 : (c.a 9).is_signer = false)
    (writable9 : (c.a 9).is_writable = false) (owner2 : (c.a 2).owner = system)
    (rentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS))
    (empty : solana_account_info.AccountInfo.data_is_empty (c.a 2) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (c.a 2) = .ok L)
    (bA : solana_system_interface.instruction.allocate (c.a 2).key 8256#u64 = .ok ixA)
    (bG : solana_system_interface.instruction.assign (c.a 2).key c.pool = .ok ixG) :
    HelperLink40 c.pool system c.a (GenesisRoot39 c) := by
  intro entryIx b w2 sys tok rest hroot hnot hshape is hinstrs
  have sysEq := canonical_root40 system c systemToken legf entryIx b w2 sys tok rest hroot hnot hshape
  subst sysEq
  obtain ⟨rentVal,req,accl,hget,hamt,cases⟩ := hinstrs
  have rentEq : rentVal = rentS :=
    core.result.Result.Ok.inj (Result.ok_injective (hget.symm.trans rentGet))
  subst rentEq
  have amounts := amounts39 fixed system nativeLoader c.a systemId nativeId rentVal m L signer8 writable8 executable8
    owner8 key9 owner9 executable9 signer9 writable9 owner2 empty minimum lam
  have pair := core.result.Result.Ok.inj (Result.ok_injective (hamt.symm.trans amounts))
  obtain ⟨hreq',haccl⟩ := Prod.mk.inj pair
  subst hreq'
  have haccl' : L = accl := haccl.symm
  subst haccl'
  have dz := deficit_zero39 _ L enough
  have target : (sys39 c).map CallIx31 = [some ixA,some ixG] := by
    simp [sys39,hleg,legA40,stepsExec39,stepsA40,sysCall39,CallIx31]
  rw [target]
  rcases cases with ⟨ha,-⟩ | ⟨-,hs,-⟩ | ⟨-,-,i2,i3,hb2,hb3,rfl⟩
  · exact absurd ha nonzero
  · exact absurd dz hs
  · rw [cast8256_39] at hb2
    have e2 : i2 = ixA := Result.ok_injective (hb2.symm.trans bA)
    have e3 : i3 = ixG := Result.ok_injective (hb3.symm.trans bG)
    subst e2 e3
    rfl


theorem last_copy_row_witness40a (system : solana_pubkey.Pubkey) (c : Ctx39)
    (ixA ixG : solana_instruction.Instruction)
    (hleg : c.leg = legA40 c.pool c.a ixA ixG c.lam)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c)))
    (systemToken : system ≠ c.token)
    (laneBytes : Array U8 32#usize) (pageBump : U8) (inputs : pair_forest.DepositInputsV1)
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry26 (layout26 .genesis) c.a) OneData10 =
      .ok (.Ok inputs))
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry26 (layout26 .genesis) c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned pageBump,3#usize,10#usize)))
    (asRefOk : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key =
      .ok (Array.to_slice laneBytes))
    (obs : account_write.invoke_signed_copy_v1 ixG (SysSlice31 (c.a 8) (c.a 2) (c.a 9))
      (SignerSeeds30 (SeedsBump30 laneBytes 0#u64 pageBump)) 1#usize = .ok (.Ok (CreatedPage30 c.pool c.lam))) :
    LastSystemCopyRow40 c.pool system c.a OneData10 (GenesisRoot39 c) := by
  intro entryIx b w2 sys tok rest hroot hnot hshape q hq inputs' bump s load' select' asref' ix infos
  have hsys := canonical_root40 system c systemToken legf entryIx b w2 sys tok rest hroot hnot hshape
  subst hsys
  have lastQ : (sys39 c).getLast? = some (sysCall39 (SystemInfos26 (layout26 .genesis) c.a)
      [(c.a 8).key,(c.a 2).key] ixG
      (aState40 c.pool (c.a 2).key c.lam (b39 c))
      (finA40 c.pool (c.a 2).key c.lam (b39 c))) := by
    simp [sys39,hleg,legA40,stepsExec39,stepsA40,finA40]
  have hq' := Option.some.inj (hq.symm.trans lastQ)
  subst hq'
  have e1 := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans loadOk))
  subst e1
  have e2 := core.result.Result.Ok.inj (Result.ok_injective (select'.symm.trans selectOk))
  obtain ⟨hmode,-⟩ := Prod.mk.inj e2
  have hbump := (pair_forest.PairForestDepositPageModeV1.FreshGenesis.inj hmode).2
  subst hbump
  have e3 := Result.ok_injective (asref'.symm.trans asRefOk)
  subst e3
  intro reached copy account hrun hidx
  obtain ⟨-,signers,bf,af,body,hq''⟩ := reached
  simp only [sysCall39,Execution21.call.injEq] at hq''
  obtain ⟨hix,hinfos,-⟩ := hq''
  subst hix hinfos
  have hseeds : PageSeeds30 (Array.to_slice laneBytes) 0#u64 bump = SeedsBump30 laneBytes 0#u64 bump := rfl
  rw [hseeds] at hrun
  rw [sysSlice38_eq] at obs
  have same := core.result.Result.Ok.inj (Result.ok_injective (hrun.symm.trans obs))
  have index : Slice.index_usize (SystemInfos26 (layout26 .genesis) c.a) 1#usize = .ok (c.a 2) := by
    first
    | rfl
    | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
  have acc := Result.ok_injective (hidx.symm.trans index)
  subst acc
  rw [same]
  exact finA_page40 c.pool (c.a 2).key c.lam (b39 c)

#print axioms helper_link_witness40a
#print axioms last_copy_row_witness40a
end AspisRefine.BorrowFix40G
end
