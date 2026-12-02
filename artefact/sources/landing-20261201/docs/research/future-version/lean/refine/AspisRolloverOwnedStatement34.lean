import AspisRolloverOwnedShape34

/-! Round 34. The Layer 1 theorem `deposit_layer1_34` for ONE rollover deposit with
the program-owned zeroed next page, and the Layer 2 plug `deposit_layer2_plug34`.

Before/after relative to `Statement30` (the System-created page):
 * the antecedent is `Antecedent26 .rollover` plus the one conjunct
   `PageProgramOwned34` (the next page's entry owner is the pool); the three
   round-30 conjuncts `pool ≠ system`, `ReadBack30`, `SysMetas30` are not taken
   and no `PageSystemOwned30`;
 * candidate row S (`SystemBodies26`) is not taken: the emitted preparation makes
   no System call in this mode, so the prefix shape is empty;
 * the adopted row `poolSystemTokenDistinct` is not taken by the Layer 1 theorem
   (it was used only to show that System children carry no Token receipts);
   `CpiFrames26 root` (the adopted METAS-form clause at the Token call) is kept;
 * the conclusion is verbatim `Statement26 .rollover`, with the preparation in the
   existential instantiated to `ProgramOwnedZeroed`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix29 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix26Plug AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- Clause 6: RootSuccess. -/
theorem rootSuccess34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    root.RootSuccess := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape34 h
  rw [shape]
  rfl

/-- Clause 7: Endpoints4. -/
theorem endpoints34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Endpoints4 pool token [] root := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape34 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have program := (plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source30 source)).1
  rw [shape]
  simp [Endpoints4,Execution21.pre,Execution21.post,ixProgram,program,different]

/-- Clause 9: Nested4. -/
theorem nested34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Nested4 pool token [] root := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape34 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have program := (plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source30 source)).1
  rw [shape]
  simp [Nested4,ixProgram,program,different,Ne.symm different]

/-- Clause 11: Scope4. -/
theorem scope34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Scope4 pool token (a 7).key [] root := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape34 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source30 source)
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
    plan.amount plan.decimals plan.instruction [pool] wire
  rw [shape]
  simp [Scope4,ixProgram,program,different,decoded]

/-- Clause 10: TokenEffects4. -/
theorem tokenEffects34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    TokenEffects4 pool token (a 7).key [] root := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape34 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source30 source)
  obtain ⟨n,decoded⟩ := transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
    plan.amount plan.decimals plan.instruction [] wire
  have hpre : root.pre = b := by rw [shape]; rfl
  have domain : NonNative3 token (b (a 7).key) := by
    rw [← hpre]; exact nonnative
  let child := Execution21.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody
  have reachedChild : ReachedCall [child] 0 plan.instruction (Settle26 (layout26 .rollover) a) child :=
    ⟨rfl,signers,b,c,tokenBody,rfl⟩
  obtain ⟨op,observed,raw⟩ := rows.2 reachedChild program (a 7).key domain
  have opEq := Option.some.inj (observed.symm.trans decoded)
  subst op
  have width := transfer_width16 (a 5).key (a 7).key (a 7).key n (b (a 7).key) (c (a 7).key) raw
  have decodedParent : instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 5).key (a 7).key n) := decoded
  rw [shape]
  simpa [TokenEffects4,ixProgram,program,different] using
    And.intro domain (And.intro width (show ∃ op, instructionOp3 (plan.instruction,[pool]) = some op ∧
      RawEffect3 op (a 7).key (b (a 7).key) (c (a 7).key) from ⟨_,decodedParent,raw⟩))

/-- Clause 8: Frames4, from the METAS-form frame at the Token call and the guards of
the two physical writes (lane [0,768), next page [0,96)); the next page's data
length is read from its own entry data, not from a created copy. -/
theorem frames34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (frame : CpiFrames26 root) :
    Frames4 pool token (a 7).key [] root := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,
    laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩ := shape34 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source30 source)
  have hpre : root.pre = b := by rw [shape]; rfl
  rw [shape] at frame
  have f : ChildFrames26 (.seq (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody)
      (.seq (.atom c w1) (.atom w1 w2))) := frame
  have reachedChild : ReachedCall
      [Execution21.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody] 0
      plan.instruction (Settle26 (layout26 .rollover) a)
      (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody) :=
    ⟨rfl,signers,b,c,tokenBody,rfl⟩
  have tokenFrame : ∀ key, (∀ m ∈ plan.instruction.accounts.val, m.pubkey ≠ key) → c key = b key :=
    f.1 reachedChild
  have unpassed := unpassed30 distinct token plan wire
  have hLane : c (a 1).key = b (a 1).key := tokenFrame _ (unpassed _ (Or.inl rfl))
  have hPage : c (a 3).key = b (a 3).key := tokenFrame _ (unpassed _ (Or.inr rfl))
  have laneLenPhys := entry_length29 (Entry26 (layout26 .rollover) a) cells root (a 1) 1#usize laneLen carried
    entryData (entry_index30 a 1 (by decide)) laneRead
  have pageLenPhys := entry_length29 (Entry26 (layout26 .rollover) a) cells root (a 3) 3#usize pageLen carried
    entryData (entry_index30 a 3 (by decide)) pageRead
  rw [hpre] at laneLenPhys pageLenPhys
  have laneBounds : WriteBounds16 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c := by
    refine ⟨laneFit.1,laneFit.2.1,?_⟩
    rw [hLane,← laneLenPhys]
    exact laneFit.2.2
  have laneAfter := (wl laneBounds.1 laneBounds.2.1 laneBounds.2.2 laneWrite).2.2.2
  have pageDifferent : (a 3).key ≠ (a 1).key := ne30 a distinct 3 1 (by omega) (by omega) (by omega)
  have pageBounds : WriteBounds16 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) w1 := by
    refine ⟨pageFit.1,pageFit.2.1,?_⟩
    rw [laneAfter (a 3).key pageDifferent,hPage,← pageLenPhys]
    exact pageFit.2.2
  have pageAfter := (wr pageBounds.1 pageBounds.2.1 pageBounds.2.2 pageWrite).2.2.2
  have vaultLane : (a 7).key ≠ (a 1).key := ne30 a distinct 7 1 (by omega) (by omega) (by omega)
  have vaultPage : (a 7).key ≠ (a 3).key := ne30 a distinct 7 3 (by omega) (by omega) (by omega)
  have fl := laneAfter (a 7).key vaultLane
  have fr := pageAfter (a 7).key vaultPage
  rw [shape]
  simp [Frames4,ixProgram,program,different,fl,fr]

/-- Layer 1 target for ONE rollover deposit with the program-owned zeroed next page. -/
def Statement34 : Prop :=
  ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
  Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
  CpiFrames26 root →
  let L := layout26 .rollover
  LocalPhysical10 pool token (a (L.token + 3)).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1) (bump : U8)
      (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8),
    SourceSites26 pool .rollover a data inputs prep bump plan prefixBytes ∧
    plan.instruction.program_id = token ∧
    plan.source = (a (L.token + 1)).key ∧ plan.mint = (a L.token).key ∧
    plan.vault = (a (L.token + 3)).key ∧ plan.authority = (a (L.token + 2)).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a (L.token + 1)).key (a L.token).key (a (L.token + 3)).key
      (a (L.token + 2)).key plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key =
      .ok ((a (L.token + 3)).key,bump')

/-- The receipt at any source tuple of this execution (the tuple is unique). -/
theorem receipts_at34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
    (prefixBytes : Slice U8)
    (source : SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan prefixBytes) :
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] := by
  obtain ⟨inputs',bump',plan',prefixBytes',source',receipts⟩ := receipts34 h
  obtain ⟨hi,-,-,hp,-⟩ := source_sites_unique30 pool a data inputs inputs' _ _ bump bump' plan plan' _ _ source source'
  subst hi hp
  exact receipts

/-- Every clause of the conclusion of `Statement26 .rollover`, from the same
antecedent, for the program-owned zeroed next page. -/
theorem deposit_layer1_34 : Statement34 := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h frame
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared34 h
  exact ⟨⟨rootSuccess34 h,endpoints34 h,frames34 h frame,nested34 h,tokenEffects34 h,scope34 h⟩,depth34 h,
    inputs,.ProgramOwnedZeroed,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,
    receipts_at34 h inputs bump plan prefixBytes source,pda⟩

/-- Layer 2 for one rollover deposit with the program-owned zeroed next page, from
the proved Layer 1 theorem. -/
theorem deposit_layer2_plug34 :
    ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
    Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
    CpiFrames26 root →
    ∀ (t : ObservedTransaction13) (rss : List (List Receipt1)), system ≠ token →
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 → t.1.committed = true →
    t.1.instructions = t.2.map Prod.fst → t.2.map Prod.fst = [root] →
    Thread21 t.1.instructions t.1.entry t.1.tentative →
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) → PoolCalls11 pool root = 1 →
    PhysicalTransaction pool token (a 7).key t rss ∧
    SolvencyConclusion4 pool token (a 7).key [rss] t.1.before t.1.after := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h frame
    t rss systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly onlyPool
  have result := deposit_layer1_34 pool token system a data rent runtime runtimeOut cells lamports root
    entryIx depth top h frame
  obtain ⟨h26,-⟩ := h
  obtain ⟨-,-,-,-,-,-,nonnative,-,-,-,-,-,-,-,-,-,-,-,-,-,allSuccess,-⟩ := h26
  exact layer2_of_local26 pool token _ system root nonnative allSuccess result.1 t rss systemDifferent
    preprocess committed rootEnumeration soleRoot threading receiptAssembly

#print axioms deposit_layer1_34
#print axioms deposit_layer2_plug34
end AspisRefine.BorrowFix34
end
