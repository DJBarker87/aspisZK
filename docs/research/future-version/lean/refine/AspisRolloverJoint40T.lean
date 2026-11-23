import AspisRolloverLegs40
import AspisRolloverPrepare40
import AspisRolloverLink40
import AspisRolloverExtras40

/-! Round 40, item 3, rollover, `transfer` + `allocate` + `assign` branch (the page holds `L`
lamports, `0 < L < required`). `rollover_system_witness40t`: one tuple for every premise of
`deposit_layer1_40_rollover`,

  `HandlerSuccess38 ∧ Antecedent40 ∧ CpiFrames26 root ∧ SystemBodies26 system root`,

together with `ObsConsistent40`, on the tree `RolloverRoot40 c` whose System leg is the three
calls `transfer`, `allocate`, `assign`. `Antecedent40` contains `HelperLink40` on the canonical
decomposition (the helper's instruction list is `[ixT, ixA, ixG]`, from the emitted
`fresh_account_creation_amounts_v1` at the page's `L` lamports) and `LastSystemCopyRow40` (the
adopted copy-out row at the occurrence's own seeds and index). The balance observations are
those of the tuple: the page holds `L` lamports at entry (`pageLamports`, `ObsCreateT39`), the
transfer moves the deficit `required - L` from the payer, and the created page holds `lam =
required` (`lamEq`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.Pool AspisRefine.PoolHash2
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix26 AspisRefine.Payment AspisRefine.BorrowFix30
open AspisRefine.BorrowFix31 AspisRefine.BorrowFix39 AspisRefine.BorrowFix40
attribute [local instance] Classical.propDecidable

/-- The consistency check of the three System-leg externals: each is a singleton list. -/
def CreateC40rt (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (D lam : U64) (laneBytes : Array U8 32#usize) (pageBump : U8) : Prop :=
  Functional13 [((),Result.ok (core.result.Result.Ok rentS :
    core.result.Result solana_rent.Rent solana_program_error.ProgramError))] ∧
  Functional13 [((rentS,8256#usize),Result.ok m)] ∧
  Functional13 [(((a 9).key,(a 3).key,D),Result.ok ixT)] ∧
  Functional13 [(((a 3).key,8256#u64),Result.ok ixA)] ∧
  Functional13 [(((a 3).key,pool),Result.ok ixG)] ∧
  Functional13 [((ixT,SysSlice31 (a 9) (a 3) (a 10)),Result.ok (core.result.Result.Ok () :
    core.result.Result Unit solana_program_error.ProgramError))] ∧
  Functional13 [((ixA,SysSlice31 (a 9) (a 3) (a 10),SignerSeeds30 (SeedsBump30 laneBytes 1#u64 pageBump)),
    Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))] ∧
  Functional13 [((ixG,SysSlice31 (a 9) (a 3) (a 10),SignerSeeds30 (SeedsBump30 laneBytes 1#u64 pageBump),1#usize),
    Result.ok (core.result.Result.Ok (CreatedPage30 pool lam) :
      core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))]

theorem createC40rt (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rentS : solana_rent.Rent) (m : U64) (ixT ixA ixG : solana_instruction.Instruction)
    (D lam : U64) (laneBytes : Array U8 32#usize) (pageBump : U8) :
    CreateC40rt pool a rentS m ixT ixA ixG D lam laneBytes pageBump :=
  ⟨functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
   functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _⟩

/-- `HelperLink40` holds of the witness trace. -/
theorem helper_link_witness40rt (fixed : Fixed10) (system nativeLoader : solana_pubkey.Pubkey) (c : Ctx40R)
    (ixT ixA ixG : solana_instruction.Instruction) (rentS : solana_rent.Rent) (m L : U64)
    (hleg : c.leg = legT40r c.pool c.a ixT ixA ixG
      (core.num.U64.saturating_sub (core.cmp.impls.OrdU64.max m 1#u64) L) c.lam)
    (legf : LegFacts40R system c.pool c.a c.lam (b40r c) (c.leg (b40r c)))
    (systemToken : system ≠ c.token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader)
    (nonzero : L ≠ 0#u64) (below : L.val < (core.cmp.impls.OrdU64.max m 1#u64).val)
    (signer8 : (c.a 9).is_signer = true) (writable8 : (c.a 9).is_writable = true)
    (executable8 : (c.a 9).executable = false) (owner8 : (c.a 9).owner = system)
    (key9 : (c.a 10).key = system) (owner9 : (c.a 10).owner = nativeLoader)
    (executable9 : (c.a 10).executable = true) (signer9 : (c.a 10).is_signer = false)
    (writable9 : (c.a 10).is_writable = false) (owner2 : (c.a 3).owner = system)
    (rentGet : solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentS))
    (empty : solana_account_info.AccountInfo.data_is_empty (c.a 3) = .ok true)
    (minimum : solana_rent.Rent.minimum_balance rentS 8256#usize = .ok m)
    (lam : solana_account_info.AccountInfo.impl.lamports (c.a 3) = .ok L)
    (bT : solana_system_interface.instruction.transfer (c.a 9).key (c.a 3).key
      (core.num.U64.saturating_sub (core.cmp.impls.OrdU64.max m 1#u64) L) = .ok ixT)
    (bA : solana_system_interface.instruction.allocate (c.a 3).key 8256#u64 = .ok ixA)
    (bG : solana_system_interface.instruction.assign (c.a 3).key c.pool = .ok ixG) :
    HelperLink40 c.pool system c.a (RolloverRoot40 c) := by
  intro entryIx b w2 sys tok rest hroot hnot hshape is hinstrs
  have sysEq := canonical_root40r system c systemToken legf entryIx b w2 sys tok rest hroot hnot hshape
  subst sysEq
  obtain ⟨rentVal,req,accl,hget,hamt,cases⟩ := hinstrs
  have rentEq : rentVal = rentS :=
    core.result.Result.Ok.inj (Result.ok_injective (hget.symm.trans rentGet))
  subst rentEq
  have amounts := amounts40r fixed system nativeLoader c.a systemId nativeId rentVal m L signer8 writable8 executable8
    owner8 key9 owner9 executable9 signer9 writable9 owner2 empty minimum lam
  have pair := core.result.Result.Ok.inj (Result.ok_injective (hamt.symm.trans amounts))
  obtain ⟨hreq',haccl⟩ := Prod.mk.inj pair
  subst hreq'
  have haccl' : L = accl := haccl.symm
  subst haccl'
  have dne := deficit_ne39 _ L below
  have target : (sys40r c).map CallIx31 = [some ixT,some ixA,some ixG] := by
    simp [sys40r,hleg,legT40r,stepsExec39,stepsT40,sysCall39,CallIx31]
  rw [target]
  rcases cases with ⟨ha,-⟩ | ⟨-,-,i1,i2,i3,hb1,hb2,hb3,rfl⟩ | ⟨-,hs,-⟩
  · exact absurd ha nonzero
  · rw [cast8256_39] at hb2
    have e1 : i1 = ixT := Result.ok_injective (hb1.symm.trans bT)
    have e2 : i2 = ixA := Result.ok_injective (hb2.symm.trans bA)
    have e3 : i3 = ixG := Result.ok_injective (hb3.symm.trans bG)
    subst e1 e2 e3
    rfl
  · exact absurd hs dne


theorem last_copy_row_witness40rt (system : solana_pubkey.Pubkey) (c : Ctx40R)
    (ixT ixA ixG : solana_instruction.Instruction) (D : U64)
    (hleg : c.leg = legT40r c.pool c.a ixT ixA ixG D c.lam)
    (legf : LegFacts40R system c.pool c.a c.lam (b40r c) (c.leg (b40r c)))
    (systemToken : system ≠ c.token)
    (laneBytes : Array U8 32#usize) (pageBump : U8) (inputs : pair_forest.DepositInputsV1)
    (loadOk : pair_forest.load_deposit_inputs_v1 c.pool (Entry26 (layout26 .rollover) c.a) OneData10 =
      .ok (.Ok inputs))
    (selectOk : pair_forest.select_deposit_page_mode_v1 c.pool (Entry26 (layout26 .rollover) c.a) (c.a 1) (c.a 2)
      inputs.lane inputs.append.root_sequence =
      .ok (.Ok (.FreshRollover .CreateOrAllocateSystemOwned 1#u64 pageBump,4#usize,11#usize)))
    (asRefOk : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (c.a 1).key =
      .ok (Array.to_slice laneBytes))
    (obs : account_write.invoke_signed_copy_v1 ixG (SysSlice31 (c.a 9) (c.a 3) (c.a 10))
      (SignerSeeds30 (SeedsBump30 laneBytes 1#u64 pageBump)) 1#usize = .ok (.Ok (CreatedPage30 c.pool c.lam))) :
    LastSystemCopyRow40 c.pool system c.a OneData10 (RolloverRoot40 c) := by
  intro entryIx b w2 sys tok rest hroot hnot hshape q hq inputs' next bump s load' select' asref' ix infos
  have hsys := canonical_root40r system c systemToken legf entryIx b w2 sys tok rest hroot hnot hshape
  subst hsys
  have lastQ : (sys40r c).getLast? = some (sysCall39 (SystemInfos26 (layout26 .rollover) c.a)
      [(c.a 9).key,(c.a 3).key] ixG
      (aState40 c.pool (c.a 3).key c.lam (tState40 (c.a 9).key (c.a 3).key D c.lam (b40r c)))
      (finT40 c.pool (c.a 9).key (c.a 3).key D c.lam (b40r c))) := by
    simp [sys40r,hleg,legT40r,stepsExec39,stepsT40,finT40]
  have hq' := Option.some.inj (hq.symm.trans lastQ)
  subst hq'
  have e1 := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans loadOk))
  subst e1
  have e2 := core.result.Result.Ok.inj (Result.ok_injective (select'.symm.trans selectOk))
  obtain ⟨hmode,-⟩ := Prod.mk.inj e2
  cases hmode
  have e3 := Result.ok_injective (asref'.symm.trans asRefOk)
  subst e3
  intro reached copy account hrun hidx
  obtain ⟨-,signers,bf,af,body,hq''⟩ := reached
  simp only [sysCall39,Execution21.call.injEq] at hq''
  obtain ⟨hix,hinfos,-⟩ := hq''
  subst hix hinfos
  have hseeds : PageSeeds30 (Array.to_slice laneBytes) 1#u64 pageBump = SeedsBump30 laneBytes 1#u64 pageBump := rfl
  rw [hseeds] at hrun
  rw [sysSlice31_eq] at obs
  have same := core.result.Result.Ok.inj (Result.ok_injective (hrun.symm.trans obs))
  have index : Slice.index_usize (SystemInfos26 (layout26 .rollover) c.a) 1#usize = .ok (c.a 3) := by
    first
    | rfl
    | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
  have acc := Result.ok_injective (hidx.symm.trans index)
  subst acc
  rw [same]
  exact finT_page40 c.pool (c.a 9).key (c.a 3).key D c.lam (b40r c)

#print axioms helper_link_witness40rt
#print axioms last_copy_row_witness40rt
end AspisRefine.BorrowFix40R
end
