# Round 26 full statements

All items are propositions or compiled theorems in the files named. Statement26 is a TARGET; no clause of it is proved this round.

## `Layout26` (AspisDepositFresh26.lean:35)

```lean
structure Layout26 where
  count : Nat
  page : Nat
  token : Nat
  payer : Nat
  system : Nat
  small : count ≤ 11

def layout26 : Mode26 → Layout26
  | .genesis => ⟨10, 2, 3, 8, 9, by decide⟩
  | .rollover => ⟨11, 3, 4, 9, 10, by decide⟩
```

## `ModeEntry26` (AspisDepositFresh26.lean:83)

```lean
def ModeEntry26 (pool system : solana_pubkey.Pubkey) (m : Mode26)
    (a : Nat → solana_account_info.AccountInfo) (before : PhysicalAccountState) : Prop :=
  match m with
  | .genesis =>
      (a 1).owner = pool ∧ LaneNext26 before (a 1).key 0 ∧
      PageFresh26 pool system before (a 2).key
  | .rollover =>
      (a 1).owner = pool ∧ (a 2).owner = pool ∧
      ∃ n : Nat, LaneNext26 before (a 1).key n ∧ 0 < n ∧ n + 1 < 2^64 ∧ n / 256 ≠ (n + 1) / 256 ∧
        PageFresh26 pool system before (a 3).key
```

## `SourceSites26` (AspisDepositFresh26.lean:96)

```lean
def SourceSites26 (pool : solana_pubkey.Pubkey) (m : Mode26)
    (a : Nat → solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1)
    (bump : U8) (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8) : Prop :=
  let L := layout26 m
  pair_forest.load_deposit_inputs_v1 pool (Entry26 L a) data = .ok (.Ok inputs) ∧
  (match m with
   | .genesis =>
      pair_forest.select_deposit_page_mode_v1 pool (Entry26 L a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence =
        .ok (.Ok (.FreshGenesis prep bump, 3#usize, 10#usize)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (Entry26 L a) inputs 3#usize 10#usize = .ok (.Ok plan) ∧
      ∃ bytes, history.new_root_page_prefix_two_v1 (a 1).key 0#u64 0#u64 inputs.lane.tree.root
        inputs.append.root = .ok bytes ∧ prefixBytes = Array.to_slice bytes
   | .rollover =>
      ∃ next, pair_forest.select_deposit_page_mode_v1 pool (Entry26 L a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence =
        .ok (.Ok (.FreshRollover prep next bump, 4#usize, 11#usize)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (Entry26 L a) inputs 4#usize 11#usize = .ok (.Ok plan) ∧
      ∃ bytes, history.new_root_page_prefix_one_v1 (a 1).key next inputs.append.root_sequence
        inputs.append.root = .ok bytes ∧ prefixBytes = Array.to_slice bytes)
```

## `PrefixShape26` (AspisDepositLayer1Statement26.lean:42)

```lean
def PrefixShape26 (system : solana_pubkey.Pubkey) (payer page : solana_account_info.AccountInfo)
    (infos : Slice solana_account_info.AccountInfo) (prep : processor.FreshPdaPreparationV1)
    (sys : List Execution21) : Prop :=
  match prep with
  | .ProgramOwnedZeroed => sys = []
  | .CreateOrAllocateSystemOwned =>
      (sys.length = 1 ∨ sys.length = 2 ∨ sys.length = 3) ∧
      ∀ p ∈ sys, ∃ ix signers b c body,
        p = Execution21.call ix infos signers b c true body ∧ ix.program_id = system ∧
        ∃ pk tk config debit, systemCall5 ix pk tk config debit ∧ tk = page.key ∧
          (pk = payer.key ∨ pk = page.key)
```

## `AtSuccessfulSites26` (AspisDepositLayer1Statement26.lean:64)

```lean
def AtSuccessfulSites26 (pool token system : solana_pubkey.Pubkey) (m : Mode26)
    (a : Nat → solana_account_info.AccountInfo) (data : Slice U8) (root : Execution21) : Prop :=
  let L := layout26 m
  ∀ inputs prep bump plan prefixBytes,
    SourceSites26 pool m a data inputs prep bump plan prefixBytes →
  ∃ (b b' c w1 w2 : PhysicalAccountState) (sys : List Execution21) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (entryIx : solana_instruction.Instruction),
    entryIx.program_id = pool ∧
    PrefixShape26 system (a L.payer) (a L.page) (SystemInfos26 L a) prep sys ∧
    Chain26 b b' sys ∧
    root = .call entryIx (Entry26 L a) [] b w2 true
      (Body26 sys (.call plan.instruction (Settle26 L a) signers b' c true tokenBody)
        (.seq (.atom c w1) (.atom w1 w2))) ∧
    (let child := Execution21.call plan.instruction (Settle26 L a) signers b' c true tokenBody
     let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
       account_write.invoke_copy_two_v1 ix infos first second
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
       plan.instruction (Settle26 L a) EmptySeeds10 0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
       plan.instruction (Settle26 L a) child) ∧
    WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
    WriteAt10 (a L.page) 0#usize (PageEnd26 m) prefixBytes w1 w2
```

## `ChildFrames26` (AspisDepositLayer1Statement26.lean:89)

```lean
def ChildFrames26 : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => ChildFrames26 x ∧ ChildFrames26 y
  | .call ix infos signers b c success body =>
      AspisContracts.RuntimeCpi.unpassedAccountsAt18
        [Execution21.call ix infos signers b c success body] 0 ix infos
        (Execution21.call ix infos signers b c success body)

def CpiFrames26 : Execution21 → Prop
  | .call _ _ _ _ _ _ body => ChildFrames26 body
  | _ => True
```

## `AtomsFrame26` (AspisDepositLayer1Statement26.lean:103)

```lean
def AtomsFrame26 (ix : solana_instruction.Instruction) : Execution21 → Prop
  | .atom b a => ∀ key, (∀ m ∈ ix.accounts.val, m.pubkey ≠ key) → a key = b key
  | .seq x y => AtomsFrame26 ix x ∧ AtomsFrame26 ix y ∧ x.post = y.pre
  | .call .. => False

def SysBodies26 (system : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => SysBodies26 system x ∧ SysBodies26 system y
  | .call ix _ _ b c success body =>
      ix.program_id = system → success = true →
        body.pre = b ∧ body.post = c ∧ AtomsFrame26 ix body

/-- CANDIDATE row S (not adopted). A call to the System program changes only
the accounts named in that call and makes no further calls. Taken for the
direct children of the entry body. -/
def SystemBodies26 (system : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call _ _ _ _ _ _ body => SysBodies26 system body
  | _ => True
```

## `Antecedent26` (AspisDepositLayer1Statement26.lean:123)

```lean
def Antecedent26 (m : Mode26)
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  let L := layout26 m
  Fixed10 ∧
  entryIx.data.slice = data ∧
  pool ≠ token ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  (∀ i j, i < L.count → j < L.count → (a i).key = (a j).key → i = j) ∧
  ModeEntry26 pool system m a root.pre ∧
  NonNative3 token (root.pre (a (L.token + 3)).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry26 L a) root ∧
  AspisContracts.EntryLamports lamports (Entry26 L a) root ∧
  AspisContracts.EntryOwner (Entry26 L a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry26 L a) ∧
  AtSuccessfulSites26 pool token system m a data root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry26 L a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (Entry26 L a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
  depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry26 L a) data rent runtime =
    .ok (.Ok (),runtimeOut)
```

## `Statement26` (AspisDepositLayer1Statement26.lean:156)

```lean
def Statement26 (m : Mode26) : Prop :=
  ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
  Antecedent26 m pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
  CpiFrames26 root →
  SystemBodies26 system root →
  let L := layout26 m
  LocalPhysical10 pool token (a (L.token + 3)).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1) (bump : U8)
      (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8),
    SourceSites26 pool m a data inputs prep bump plan prefixBytes ∧
    plan.instruction.program_id = token ∧
    plan.source = (a (L.token + 1)).key ∧ plan.mint = (a L.token).key ∧
    plan.vault = (a (L.token + 3)).key ∧ plan.authority = (a (L.token + 2)).key ∧
    plan.amount.val = inputs.amount.val ∧
    TransferChecked10 token (a (L.token + 1)).key (a L.token).key (a (L.token + 3)).key
      (a (L.token + 2)).key plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key =
      .ok ((a (L.token + 3)).key,bump')
```

## `layer2_of_local26` (AspisDepositLayer2Plug26.lean:20)

```lean
theorem layer2_of_local26 (pool token vaultKey system : solana_pubkey.Pubkey) (root : Execution21)
    (nonnative : NonNative3 token (root.pre vaultKey))
    (allSuccess : AllCallsSucceeded root)
    (localResult : LocalPhysical10 pool token vaultKey root)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    PhysicalTransaction pool token vaultKey t rss ∧
    SolvencyConclusion4 pool token vaultKey [rss] t.1.before t.1.after := by
  have rootList : t.1.instructions = [root] := rootEnumeration.trans soleRoot
  have entryLink : root.pre = t.1.entry := by
    rw [rootList] at threading
    cases threading with | cons _ _ _ _ h _ => exact h
  have rootMember (r) (hr : r ∈ t.2) : r.1 = root := by
    have hm : r.1 ∈ t.2.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    simpa only [soleRoot,List.mem_singleton] using hm
  have entryToken : (t.1.entry vaultKey).copied_owner = token := by
    rw [← entryLink]
    exact nonnative.1
  have preprocessingData : (t.1.entry vaultKey).copied_data =
      (t.1.before vaultKey).copied_data := by
    obtain ⟨owner,frame | nonce⟩ := preprocess.2 vaultKey
    · exact frame
    · exact False.elim (systemDifferent (nonce.symm.trans (owner.symm.trans entryToken)))
  have physical : PhysicalTransaction pool token vaultKey t rss := by
    refine ⟨⟨preprocessingData,?_⟩,?_,?_⟩
    · rw [committed]
      refine ⟨rootEnumeration,threading,receiptAssembly,?_⟩
      intro r hr
      rw [rootMember r hr]
      exact localResult
    · intro failed
      rw [committed] at failed
      cases failed
    · intro _ e he
      rw [rootList] at he
      have eq : e = root := List.mem_singleton.mp he
      simpa only [eq] using allSuccess
  have width : (t.1.before vaultKey).copied_data.deref.val.length = 165 := by
    rw [← preprocessingData,← entryLink]
    exact nonnative.2.1
  refine ⟨physical,?_⟩
  exact layer2_proved7 pool token vaultKey (t.1.before vaultKey)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)
```

## `deposit_layer2_plug26` (AspisDepositLayer2Plug26.lean:73)

```lean
theorem deposit_layer2_plug26 (m : Mode26) (statement : Statement26 m)
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent26 m pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (cpiFrames : CpiFrames26 root) (systemBodies : SystemBodies26 system root)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a ((layout26 m).token + 3)).key t rss ∧
    SolvencyConclusion4 pool token (a ((layout26 m).token + 3)).key [rss] t.1.before t.1.after := by
  have result := statement pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top
    h cpiFrames systemBodies
  obtain ⟨_,_,_,_,_,_,nonnative,_,_,_,_,_,_,_,_,_,_,_,_,_,allSuccess,_⟩ := h
  exact layer2_of_local26 pool token _ system root nonnative allSuccess result.1 t rss systemDifferent
    preprocess committed rootEnumeration soleRoot threading receiptAssembly
```

## `metas_clause_not_frames26` (AspisDepositFrameGap26.lean:33)

```lean
theorem metas_clause_not_frames26 (pool token system vault : solana_pubkey.Pubkey)
    (b b' : PhysicalAccountState)
    (hpt : pool ≠ token) (hst : system ≠ token) (hsp : system ≠ pool)
    (changes : (b' vault).copied_data ≠ (b vault).copied_data) :
    CpiFrames26 (gapTree26 pool system b b') ∧ ¬ Frames4 pool token vault [] (gapTree26 pool system b b') := by
  constructor
  · intro reached key unpassed
    simp [Execution21.post, Execution21.pre]
  · intro frames
    dsimp only [gapTree26] at frames
    unfold Frames4 at frames
    have h1 := frames rfl hpt (fun _ => rfl)
    have h2 := h1 rfl hst (fun h => absurd h hsp)
    exact changes h2.1

/-- With the candidate row S the same tree is excluded. -/
theorem gap_tree_violates_S26 (pool token system vault : solana_pubkey.Pubkey)
    (b b' : PhysicalAccountState)
    (changes : (b' vault).copied_data ≠ (b vault).copied_data) :
    ¬ SystemBodies26 system (gapTree26 pool system b b') := by
  intro s
  simp only [gapTree26, SystemBodies26, SysBodies26] at s
  have atomsFrame := (s rfl trivial).2.2
  have first := atomsFrame.1 vault (by
      intro m hm
      have e : (noMetaCall26 system).accounts.val = [] := rfl
      rw [e] at hm
      exact absurd hm List.not_mem_nil)
  exact changes (congrArg (fun x => x.copied_data) first)
```
