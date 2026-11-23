import AspisHistoryTop55
import AspisWorldAgreement56
import AspisWithdrawV1Class56
import AspisTreeAppendIndex56

/-! Round 56, part 3. `history56`: `history55` with the withdrawal tower of `AspisWithdrawV1Class56` (separate anchor root, nullifier digest, change commitment, checkpoint root; the destination token
account image's owner field a parameter `o`), the note link of `AspisTreeAppendIndex56`, and the premise `cross` weakened.

BEFORE (`history55`, AspisHistoryTop55.lean:77): one digest `z` (the lane digest) was the first retained root of the page and the withdrawal's anchor root, nullifier, change commitment, checkpoint root and result root;
the destination token account's image had its own key bytes as owner field; `cross : ∀ i j, (raw_d i).key = (raw_w j).key → Shared54 i j` excluded a withdrawal that pays out to the deposit's source token account.
AFTER (`history56`): the nullifier digest `nul` is obtained (`lane_digest53`: it routes to the lane the deposit landed in); the first retained root `p0`, the change commitment `chg`, the result root `rtr`
and the owner field `o` (with `ownerKey`, `ownerCtor`) are parameters; the anchor root and the checkpoint root are `next.root`, the root of the tree the deposit appended to. The conclusion adds the request and
checkpoint equations and the authentication path of the deposited leaf digest in that tree (`Climb56`: left sibling the first leaf, right siblings the empty roots), with the old tree index 1 recovered
from the append. `cross` is weakened to `Shared54 i j ∨ (i = 4 ∧ j = 13)`: the withdrawal's destination account (13) may be the deposit's source account (4); in that case the new premise
`ownerLink : (raw_d 4).key = (raw_w 13).key → ownerKey = (raw_d 5).key` says the owner field of that one token account is the depositor's wallet (one account, one owner field in both executions), and the
world agreement carries a seventh shared pair (`world_agreement56`, `Shared56`).
Changed quantifiers: `z` is no longer existential at the head for every role (only `nul` is); new universal parameters `p0 chg rtr o ownerKey` with their canonicality/constructor facts. Other premises: those of `history55`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix56
open AspisRefine.BorrowFix55 AspisRefine.PoolHash56 AspisRefine.PoolHash3
open AspisRefine.BorrowFix54
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix22 AspisRefine.BorrowFix46 AspisRefine.PoolHash52 AspisRefine.BorrowFix52 AspisRefine.BorrowFix51
open AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix25
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Sequence17
attribute [local instance] Classical.propDecidable

-- Declaration-scoped limit. This declaration composes the two witness theorems, the world agreement up to lamports with a seventh shared pair, the owner-field identification and about fifty small `simp`
-- steps over the eight- and seventeen-account tables (image, owner and lamport projections of `Accounts13` / `Accounts22`); the same composition in rounds 54 and 55 exceeded 200000 heartbeats, and the
-- limit is kept at that value. No concrete hash, tree or recurrence is reduced.
set_option maxHeartbeats 800000 in
theorem history56
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw_d : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (gD : Fin 8 → Guard14) (rD : Fin 8 → Release14)
    (backD : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (adoptedBytes : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (uniqueD : Function.Injective (fun i => (raw_d i).key))
    (tokenKeyD : (raw_d 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw_d)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt23 (Accounts13 pool token loader raw_d) gD)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (raw_w : Fin 17 → solana_account_info.AccountInfo)
    (p0 chg rtr : Digest12) (p0C : CanonicalWords11 p0) (chgC : CanonicalWords11 chg) (rtrC : CanonicalWords11 rtr)
    (ownerKey : solana_pubkey.Pubkey) (o : Array U8 32#usize) (ownerCtor : solana_pubkey.Pubkey.new_from_array o = .ok ownerKey)
    (profile release : Array U8 32#usize) (checkpointBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash) (slot : U64)
    (gW : Fin 17 → Guard14) (rW : Fin 17 → Release14) (backW : Fin 17 → solana_account_info.AccountInfo → Unit)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (verifierPool : (raw_w 9).key ≠ pool) (verifierToken : (raw_w 9).key ≠ token)
    (uniqueW : Function.Injective (fun i => (raw_w i).key))
    (systemKey : (raw_w 6).key = system) (tokenKeyW : (raw_w 15).key = token)
    (guards : Function.Injective gW) (handles : Function.Injective (fun i => (raw_w i).data))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct) (systemDifferent : system ≠ token)
    (k0 : (raw_d 0).key = (raw_w 0).key) (k1 : (raw_d 1).key = (raw_w 2).key) (k2 : (raw_d 2).key = (raw_w 3).key)
    (k3 : (raw_d 3).key = (raw_w 11).key) (k6 : (raw_d 6).key = (raw_w 12).key) (k7 : (raw_d 7).key = (raw_w 15).key)
    (cross : ∀ i j, (raw_d i).key = (raw_w j).key → Shared54 i j ∨ (i = 4 ∧ j = 13))
    (ownerLink : (raw_d 4).key = (raw_w 13).key → ownerKey = (raw_d 5).key)
    (lamportsW : PoolCellLamports) (foreign : solana_pubkey.Pubkey) (foreignPool : foreign ≠ pool) (foreignToken : foreign ≠ token)
    (bg15 : background 15 = Slice.from [] (by simp))
    (rest0 : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (prior bal bal2 : U64) (fpVault : (raw_d 6).key ≠ fp) :
    ∃ (nul : Digest12), CanonicalWords11 nul ∧
    ∃ (zeroD : solana_pubkey.Pubkey) (bytesD : Fin 7 → Img32_54)
      (masterImage : Img384_54) (laneImage : Img768_54)
      (inputsD : pair_forest.DepositInputsV1) (rootBytes : Img32_54) (pageImage : Img8256_54),
    DepExposed54 p0 token (raw_w 14).key zeroD (Accounts13 pool token loader raw_d) bytesD deployment registry authority binding
      masterBump laneBump masterImage laneImage inputsD rootBytes pageImage ∧
    ∃ (registryKey : solana_pubkey.Pubkey) (bytesW : Fin 18 → Img32_54) (zeroW : solana_pubkey.Pubkey),
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw_w) i) = .ok (bytesW i)) ∧
    ∀ (_ : ∀ b ∈ [bytesW 17,bytesW 0,bytesW 11,bytesW 15,deployment,registry,authority,binding,bytesW 1,bytesW 13,profile,release,bytesW 2,bytesW 9],
      NonzeroBytes18 b) (_ : hints.next_page = 0#u8),
    ∃ (wire : Slice U8) (requestImage : Img320_54) (m : Img384_54)
      (c : Img192_54) (l : Img768_54) (inputsW : pair_forest.TerminalInputsV1)
      (markerImage : Img208_54) (seed : Img32_54)
      (ri : Img128_54) (ei : Img192_54) (result : TerminalResult18)
      (nextImage : Img768_54) (resultImage : Img792_54),
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
      (MasterValue12 (bytesW 0) (bytesW 11) (bytesW 15) deployment registry authority binding 1#u32 masterBump) = .ok (.Ok m) ∧
    l = laneBytes3 (bytesW 0) inputsW.lane.lane_id laneBump inputsW.lane.tree ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok inputsW.lane.lane_id) ∧
    inputsW.lane.lane_id = inputsD.lane.lane_id ∧
    inputsW.request = ⟨profile,release,bytesW 17,.Withdrawal (WithdrawalValue56 inputsW.lane.tree.root nul chg (bytesW 0) deployment (bytesW 13))⟩ ∧
    inputsW.checkpoint = CheckpointValue56 inputsW.lane.tree.root (bytesW 0) deployment checkpointBump ∧
    (∃ (leafDigest : Digest12) (empty : EmptyRoots12),
      aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
        inputsD.lane.tree leafDigest empty = .ok (.Ok (inputsW.lane.tree,inputsD.append)) ∧
      CanonicalWords11 leafDigest ∧
      inputsD.lane.tree.next_leaf_index = 1#u64 ∧
      ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (inputsD.lane.tree.frontier.val[0]'(by simp)) leafDigest = .ok c ∧
        Climb56 empty 1 c inputsW.lane.tree.root) ∧
    let aD := Accounts13 pool token loader raw_d
    let imagesD := EntryImages14 token base bytesD masterImage laneImage pageImage
    let cellsD := Cells14 aD imagesD
    let aW := Accounts22 pool token loader system nativeLoader registryKey raw_w
    let imagesW := FullImages22 ri ei (PrefixImages56 background m c l (Page53 p0 (bytesW 2) inputsD.lane.tree.root inputsW.lane) token base bytesW o)
    let cellsW := Cells18 aW imagesW
    let B := WdOnlyWorld54 aW cellsW lamportsW rest0
    let R := DepOnlyWorld54 token aD cellsD lamports base (Head14 (bytesD 3) (bytesD 4)) rest0
    let dispatch := Dispatch22 aW requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    let plan := Plan21 token aW hints.vault_authority
    let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
    let append := PageAppend52 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
    let rootD := WitnessRoot10 pool token aD cellsD lamports base B (Head14 (bytesD 3) (bytesD 4))
      (Head14 (bytesD 3) (bytesD 5)) inputsD.next_lane_image rootBytes
    let rootW := WitnessRoot22 pool aW wire cellsW lamportsW R dispatch plan verified marker append
      (TokenImage10 base token (Head14 (bytesW 11) (bytesW 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytesW 11) o) 1#u8)
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellsD →
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellsW →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
    Obs14 pool token loader (raw_w 14).key aD (bytesD 0) (bytesD 1) (bytesD 3) (bytesD 2) (bytesD 4) (bytesD 5)
      pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputsD cellsD lamports base gD rD backD →
    Obs56 nul p0 inputsD.lane.tree.root pool token loader system nativeLoader registryKey aW bytesW o inputsW m c l ri ei imagesW
      profile release rb eb hints digest seed hash base rent lamportsW gW rW backW dispatch verified markerImage →
    Initial11 token (raw_d 3).key (raw_w 14).key (InfoCopy10 cellsD lamports (aD 6)) →
    (rootD.post fp).copied_owner = system →
    bal.val ≤ (rootD.post fp).copied_lamports.val →
    HistoryOutcome55 pool token (aD 6).key rootD rootW fp prior bal bal2 foreign := by
  obtain ⟨commitment,commitmentOk,commitmentCanon⟩ := note_commitment_success chunks ZeroDigest11 ZeroDigest11 (1#u32) (1#u32)
    zero_canonical11 zero_canonical11 (by decide) (by decide)
  obtain ⟨L,laneOkC,laneRangeC⟩ := deposit_lane_success commitment commitmentCanon
  obtain ⟨nul,nulC,route⟩ := lane_digest53 L laneRangeC
  refine ⟨nul,nulC,?_⟩
  have D := tx_class54_existing p0 p0C pool token loader (raw_w 14).key raw_d deployment registry authority binding
    masterBump laneBump pageBump vaultBump authorityBump base rent runtime lamports gD rD backD fixed adoptedBytes
    programsDifferent uniqueD tokenKeyD nonzeroKeys separation nonzeroBindings chunks system systemId systemTokenRow
  dsimp only at D
  obtain ⟨zeroD,bytesD,masterImage,laneImage,inputsD,rootBytes,pageImage,hm,laneMaster,laneBumpEq,facts,pageEq,rootEq,Drest⟩ := D
  have keysEqD : ∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token (raw_w 14).key zeroD (Accounts13 pool token loader raw_d) i) =
      .ok (bytesD i) := (Drest rest0).2.2.1
  refine ⟨zeroD,bytesD,masterImage,laneImage,inputsD,rootBytes,pageImage,
    ⟨hm,laneMaster,laneBumpEq,facts,pageEq,rootEq,keysEqD⟩,?_⟩
  have facts' := facts
  obtain ⟨empty,commitment',leaf,leafDigest,next,emptyOk,commitOk',laneOk',laneRange',singleOk,digestOk,digestCanon,rootCanon,
    nodes,shape1,valid1,laneImgEq,appendNext,nextIdx,nextRoot,nextNodes,nextShape,nextValid,appendRoot,appendSeq,imageEq,
    prepareOk,masterEncD⟩ := facts'
  have commitSame : commitment' = commitment := Result.ok_injective (commitOk'.symm.trans commitmentOk)
  rw [commitSame] at laneOk'
  have laneIdEq : inputsD.lane.lane_id = L :=
    core.result.Result.Ok.inj (Result.ok_injective (laneOk'.symm.trans laneOkC))
  have W := tx_class56_withdrawalV1 next.root nul chg next.root rtr p0 rfl nextRoot nulC chgC nextRoot rtrC p0C pool token loader system nativeLoader raw_w deployment registry authority binding
    profile release inputsD.lane.tree.root rootCanon empty next emptyOk nextIdx nextRoot nextNodes
    (by rw [nextIdx]; exact nextShape)
    masterBump checkpointBump laneBump rb eb delay hdelay hints background digest hash base rent runtime lamportsW
    (DepOnlyWorld54 token (Accounts13 pool token loader raw_d)
      (Cells14 (Accounts13 pool token loader raw_d) (EntryImages14 token base bytesD masterImage laneImage pageImage))
      lamports base (Head14 (bytesD 3) (bytesD 4)) rest0)
    slot gW rW backW o ownerKey ownerCtor fixed adoptedBytes candidateC thenRow programsDifferent verifierPool verifierToken uniqueW systemKey
    tokenKeyW guards handles systemId systemTokenRow
  dsimp only at W
  obtain ⟨registryKey,bytesW,zeroW,registryCtor,registryReturned,zeroCtor,returnedW,cont⟩ := W
  refine ⟨registryKey,bytesW,zeroW,returnedW,?_⟩
  intro nonzeroW nextZero
  obtain ⟨wire,requestImage,m,c,l,inputsW,markerImage,seed,ri,ei,result,nextImage,resultImage,requestEq,masterEq,checkpointEq,
    masterEncW,laneEqW,laneMasterW,laneTree,indexTwoW,laneRoute,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,
    decodedR,decodedE,nextIndexW,consistentW,allocation,wcomplete⟩ := cont nonzeroW nextZero
  have laneIdW : inputsW.lane.lane_id = inputsD.lane.lane_id := by
    have e := Result.ok_injective (laneRoute.symm.trans route)
    exact (core.result.Result.Ok.inj e).trans laneIdEq.symm
  have laneEqW' : l = laneBytes3 (bytesW 0) inputsW.lane.lane_id laneBump inputsW.lane.tree := by
    rw [laneTree]; exact laneEqW
  have ecan : CanonicalNodes12 empty := by
    obtain ⟨empty',emptyOk'',emptyCanonical''⟩ := empty_roots_success
    have : empty' = empty := Result.ok_injective (emptyOk''.symm.trans emptyOk)
    rw [← this]; exact emptyCanonical''
  have member := membership_of_append56 inputsD.lane.tree leafDigest empty digestCanon nodes ecan valid1 next inputsD.append appendNext nextIdx
  refine ⟨wire,requestImage,m,c,l,inputsW,markerImage,seed,ri,ei,result,nextImage,resultImage,masterEncW,laneEqW',laneRoute,
    laneIdW,by rw [laneTree]; exact requestEq,by rw [laneTree]; exact checkpointEq,
    ⟨leafDigest,empty,by rw [laneTree]; exact appendNext,digestCanon,member.1,by rw [laneTree]; exact member.2⟩,?_⟩
  intro aD imagesD cellsD aW imagesW cellsW B R dispatch verified plan marker append rootD rootW
    carriedD carriedW clone obsD obsW init payerD leD
  have uniqueAD : Function.Injective (fun i => (aD i).key) := uniqueD
  have uniqueAW : Function.Injective (fun i => (aW i).key) := by
    simpa only [aW,Accounts22,corrected_key20,raw_key22] using uniqueW
  have handlesAW : Function.Injective (fun i => (aW i).data) := by
    simpa only [aW,Accounts22,corrected_data20,raw_data22] using handles
  have keyD : ∀ i, (aD i).key = (raw_d i).key := fun i => rfl
  have keyW : ∀ j, (aW j).key = (raw_w j).key := by
    intro j; simp [aW,Accounts22,corrected_key20,raw_key22]
  have sameKey : ∀ (k1 k2 : solana_pubkey.Pubkey) (b1 b2 : Array U8 32#usize), k1 = k2 →
      solana_pubkey.Pubkey.to_bytes k1 = .ok b1 → solana_pubkey.Pubkey.to_bytes k2 = .ok b2 → b1 = b2 := by
    intro k1 k2 b1 b2 e h1 h2
    subst e
    exact Result.ok_injective (h1.symm.trans h2)
  -- the two witnesses
  obtain ⟨consistentD,cellsEqD,keysEqD2,finalD⟩ := Drest B
  obtain ⟨handler,hyp,ant,frame,write,post,txD⟩ := finalD carriedD clone obsD
  obtain ⟨⟨completed,concluded⟩,checkpointAddress,txW⟩ := wcomplete carriedW clone obsW
  have cD := txD fp prior none (by intro nk d h; simp at h) (InfoCopy10 cellsD lamports (aD 6))
  have cW0 := txW fp bal2 none (by intro nk d h; simp at h) (InfoCopy10 cellsD lamports (aD 6))
  have kk : (aW 12).key = (aD 6).key := by rw [keyW,keyD]; exact k6.symm
  have cW : TxClass51 pool token (aD 6).key (InfoCopy10 cellsD lamports (aD 6))
      (TxOf42 rootW (Preimage42 rootW.pre fp bal2 none)) (Rss42 token rootW) := by
    rw [← kk]; exact cW0
  -- bytes of the shared keys
  have hb0 : bytesD 0 = bytesW 0 := by
    refine sameKey (aD 0).key (aW 0).key _ _ (by rw [keyD,keyW]; exact k0) ?_ ?_
    · simpa [KeyRoles14] using keysEqD 0
    · simpa [Key19] using returnedW 0
  have hb1 : bytesD 1 = bytesW 2 := by
    refine sameKey (aD 1).key (aW 2).key _ _ (by rw [keyD,keyW]; exact k1) ?_ ?_
    · simpa [KeyRoles14] using keysEqD 1
    · simpa [Key19] using returnedW 2
  have hb3 : bytesD 3 = bytesW 11 := by
    refine sameKey (aD 3).key (aW 11).key _ _ (by rw [keyD,keyW]; exact k3) ?_ ?_
    · simpa [KeyRoles14] using keysEqD 3
    · simpa [Key19] using returnedW 11
  have hb2 : bytesD 2 = bytesW 15 := by
    refine sameKey token (aW 15).key _ _ (by rw [keyW]; exact tokenKeyW.symm) ?_ ?_
    · simpa [KeyRoles14] using keysEqD 2
    · simpa [Key19] using returnedW 15
  have hb5 : bytesD 5 = bytesW 14 := by
    refine sameKey (raw_w 14).key (aW 14).key _ _ (by rw [keyW]) ?_ ?_
    · simpa [KeyRoles14] using keysEqD 5
    · simpa [Key19] using returnedW 14
  -- the images
  have masterEq' : masterImage = m := by
    rw [hm,hb0,hb3,hb2] at masterEncD
    exact core.result.Result.Ok.inj (Result.ok_injective (masterEncD.symm.trans masterEncW))
  have laneEq' : inputsD.next_lane_image = l := by
    rw [imageEq,laneEqW',laneIdW,laneTree,laneMaster,laneBumpEq,hb0]
  have pageEq' : PageImage52 (bytesD 1) (digestEncoderBytes p0) (digestEncoderBytes inputsD.lane.tree.root) rootBytes =
      Page53 p0 (bytesW 2) inputsD.lane.tree.root inputsW.lane := by
    unfold Page53
    rw [laneTree,← appendRoot,hb1,rootEq]
  have imD : ∀ i, cellsD (aD i).data = imagesD i := cellsEqD
  have imW : ∀ j, cellsW (aW j).data = imagesW j := fun j => cells_at18 aW imagesW handlesAW j
  have iD0 : imagesD 0 = Array.to_slice masterImage := by simp [imagesD,EntryImages14]
  have iD1 : imagesD 1 = Array.to_slice laneImage := by simp [imagesD,EntryImages14]
  have iD2 : imagesD 2 = Array.to_slice pageImage := by simp [imagesD,EntryImages14]
  have iD3 : imagesD 3 = Array.to_slice MintImage14 := by simp [imagesD,EntryImages14]
  have iD6 : imagesD 6 = (TokenImage10 base token (Head14 (bytesD 3) (bytesD 5)) 0#u8).copied_data.deref := by
    simp [imagesD,EntryImages14]
  have iD7 : imagesD 7 = Slice.from [] (by simp) := by simp [imagesD,EntryImages14]
  have iW0 : imagesW 0 = Array.to_slice m := by simp [imagesW,FullImages22,PrefixImages56,PrefixImages21,LayoutImages20,LoadImages19]
  have iW2 : imagesW 2 = Array.to_slice l := by simp [imagesW,FullImages22,PrefixImages56,PrefixImages21,LayoutImages20,LoadImages19]
  have iW3 : imagesW 3 = Array.to_slice (Page53 p0 (bytesW 2) inputsD.lane.tree.root inputsW.lane) := by
    simp [imagesW,FullImages22,PrefixImages56,PrefixImages21,LayoutImages20,LoadImages19]
  have iW11 : imagesW 11 = Array.to_slice MintImage14 := by simp [imagesW,FullImages22,PrefixImages56,PrefixImages21]
  have iW12 : imagesW 12 = (TokenImage10 base token (Head14 (bytesW 11) (bytesW 14)) 1#u8).copied_data.deref := by
    simp [imagesW,FullImages22,PrefixImages56,PrefixImages21]
  have iW15 : imagesW 15 = Slice.from [] (by simp) := by
    rw [← bg15]; simp [imagesW,FullImages22,PrefixImages56,PrefixImages21,LayoutImages20,LoadImages19]
  -- records at the shared accounts
  have putEq : ∀ (x : account_write.AccountCopyV1) (s : Slice U8) (y : account_write.AccountCopyV1),
      x.copied_owner = y.copied_owner →
      s.val = y.copied_data.deref.val → SameOD55 (PutData10 x s) y := by
    intro x s y h1 h3
    apply sameOD_of55
    · exact h1
    · simpa [PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using h3
  have lamD : ∀ i, (aD i).lamports = (raw_d i).lamports := fun i => rfl
  have lamW : ∀ j, (aW j).lamports = (raw_w j).lamports := by
    intro j
    simp only [aW,Accounts22,Accounts20,Accounts19,Raw22]
    split_ifs <;> rfl
  have own00 : (aD 0).owner = (aW 0).owner := by simp [aD,aW,Accounts13,Accounts22,Accounts20,Accounts19,Raw22]
  have own12 : (aD 1).owner = (aW 2).owner := by simp [aD,aW,Accounts13,Accounts22,Accounts20,Accounts19,Raw22]
  have own23 : (aD 2).owner = (aW 3).owner := by simp [aD,aW,Accounts13,Accounts22,Accounts20,Accounts19,Raw22]
  have own311 : (aD 3).owner = (aW 11).owner := by simp [aD,aW,Accounts13,Accounts22,Accounts20,Accounts19,Raw22]
  have own612 : (aD 6).owner = (aW 12).owner := by simp [aD,aW,Accounts13,Accounts22,Accounts20,Accounts19,Raw22]
  have own715 : (aD 7).owner = (aW 15).owner := by simp [aD,aW,Accounts13,Accounts22,Accounts20,Accounts19,Raw22]
  have infoField : ∀ (cc : PoolCellBytes) (ll : PoolCellLamports) (x : solana_account_info.AccountInfo),
      (InfoCopy10 cc ll x).copied_owner = x.owner ∧ (InfoCopy10 cc ll x).copied_lamports = ll x.lamports ∧
      (InfoCopy10 cc ll x).copied_data.deref.val = (cc x.data).val := by
    intro cc ll x
    simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,pOther⟩ := post
  have ownerBytes : (raw_d 4).key = (raw_w 13).key → bytesD 4 = o := by
    intro e
    have link := ownerLink e
    obtain ⟨key',ctor',ret'⟩ := fixed.2.1.2 o
    have same : key' = ownerKey := Result.ok_injective (ctor'.symm.trans ownerCtor)
    subst same
    have r4 : solana_pubkey.Pubkey.to_bytes (raw_d 5).key = .ok (bytesD 4) := by simpa [KeyRoles14,aD,Accounts13] using keysEqD2 4
    rw [link] at ret'
    exact Result.ok_injective (r4.symm.trans ret')
  have iW13 : imagesW 13 = (TokenImage10 base token (Head14 (bytesW 11) o) 0#u8).copied_data.deref := by
    simp [imagesW,FullImages22,PrefixImages56]
  have own413 : (aD 4).owner = (aW 13).owner := by simp [aD,aW,Accounts13,Accounts22,Accounts20,Accounts19,Raw22]
  have sharedRec : ∀ i j, Shared56 ((raw_d 4).key = (raw_w 13).key) i j →
      SameOD55 (FinalAfter10 pool token aD cellsD lamports base B (Head14 (bytesD 3) (bytesD 4)) (Head14 (bytesD 3) (bytesD 5))
        inputsD.next_lane_image rootBytes (aD i).key) (InfoCopy10 cellsW lamportsW (aW j)) := by
    intro i j h
    rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl,heq⟩
    · rw [p0]
      exact infocopy_same55 cellsD cellsW lamports lamportsW (aD 0) (aW 0) own00 (by rw [imD,imW,iD0,iW0,masterEq'])
    · rw [p1]
      exact putEq _ _ _ (by rw [(infoField _ _ _).1,(infoField _ _ _).1]; exact own12)
        (by rw [(infoField _ _ _).2.2,imW,iW2,laneEq'])
    · rw [p2]
      exact putEq _ _ _ (by rw [(infoField _ _ _).1,(infoField _ _ _).1]; exact own23)
        (by rw [(infoField _ _ _).2.2,imW,iW3,pageEq'])
    · rw [p3]
      exact infocopy_same55 cellsD cellsW lamports lamportsW (aD 3) (aW 11) own311 (by rw [imD,imW,iD3,iW11])
    · rw [p6]
      unfold VaultCopy10
      exact putEq _ _ _ (by rw [(infoField _ _ _).1,(infoField _ _ _).1]; exact own612)
        (by rw [(infoField _ _ _).2.2,imW,iW12,hb3,hb5])
    · rw [p7]
      exact infocopy_same55 cellsD cellsW lamports lamportsW (aD 7) (aW 15) own715 (by rw [imD,imW,iD7,iW15])
    · rw [p4]
      unfold SourceCopy10
      exact putEq _ _ _ (by rw [(infoField _ _ _).1,(infoField _ _ _).1]; exact own413)
        (by rw [(infoField _ _ _).2.2,imW,iW13,hb3,ownerBytes heq])
  have depOnlyRec : ∀ i, (∀ j, ¬ Shared56 ((raw_d 4).key = (raw_w 13).key) i j) →
      FinalAfter10 pool token aD cellsD lamports base B (Head14 (bytesD 3) (bytesD 4)) (Head14 (bytesD 3) (bytesD 5))
        inputsD.next_lane_image rootBytes (aD i).key = R (aD i).key := by
    intro i h
    fin_cases i
    · exact absurd (Or.inl (Or.inl ⟨rfl,rfl⟩)) (h 0)
    · exact absurd (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩))) (h 2)
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) (h 3)
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))) (h 11)
    · exact p4.trans (depOnly_four54 token aD cellsD lamports base (Head14 (bytesD 3) (bytesD 4)) rest0).symm
    · exact p5.trans (depOnly_five54 token aD uniqueAD cellsD lamports base (Head14 (bytesD 3) (bytesD 4)) rest0).symm
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))) (h 12)
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))) (h 15)
  have agreeW : ∀ k, SameOD55 (EntryWorld22 aW cellsW lamportsW R k)
      (FinalAfter10 pool token aD cellsD lamports base B (Head14 (bytesD 3) (bytesD 4)) (Head14 (bytesD 3) (bytesD 5))
        inputsD.next_lane_image rootBytes k) := by
    refine world_agreement56 aD aW uniqueAD uniqueAW (Shared56 ((raw_d 4).key = (raw_w 13).key)) ?_ ?_ cellsW lamportsW B R _ sharedRec depOnlyRec pOther ?_ ?_
    · intro i j e
      rcases cross i j (by rw [← keyD,← keyW]; exact e) with h | ⟨rfl,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl,rfl,by rw [← keyD,← keyW]; exact e⟩
    · intro i j h
      rw [keyD,keyW]
      rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl,e⟩
      exacts [k0,k1,k2,k3,k6,k7,e]
    · intro j h
      exact wdOnly_at54 aW uniqueAW cellsW lamportsW rest0 j (fun i hi => h i (Or.inl hi))
    · intro k hD hW
      have hB : B k = rest0 k := wdOnly_other54 aW cellsW lamportsW rest0 k (fun j hj => absurd hj (hW j))
      have hR : R k = rest0 k := depOnly_other54 token aD cellsD lamports base (Head14 (bytesD 3) (bytesD 4)) rest0 k
        (fun e => hD 4 e.symm) (fun e => hD 5 e.symm)
      rw [hB,hR]
  have agree : ∀ k, SameOD55 (rootW.pre k) (rootD.post k) := agreeW
  have w6 : rootD.pre (aD 6).key = InfoCopy10 cellsD lamports (aD 6) := entry_world_at10 aD uniqueAD cellsD lamports B 6
  have atKey : Preimage42 rootD.pre fp prior none (aD 6).key = InfoCopy10 cellsD lamports (aD 6) := by
    have ne : (aD 6).key ≠ fp := fpVault
    apply copy_ext54
    · show (rootD.pre (aD 6).key).copied_owner = _
      rw [w6]
    · show (if (aD 6).key = fp then prior else (rootD.pre (aD 6).key).copied_lamports) = _
      rw [if_neg ne,w6]
    · show (rootD.pre (aD 6).key).copied_data.deref.val = _
      rw [w6]
  have th := thread_history55 pool token system (raw_w 14).key (raw_d 3).key (aD 6).key foreign
    (InfoCopy10 cellsD lamports (aD 6)) rootD rootW fp prior bal bal2 systemId systemDifferent foreignPool foreignToken
    agree init atKey payerD leD cD cW
  -- the vault amounts
  have amt0 : vaultAmount1 (Preimage42 rootD.pre fp prior none (aD 6).key) = some 0 := by
    rw [atKey]
    have := vault_amount_put54 base token (Head14 (bytesD 3) (bytesD 5)) 0#u8 (InfoCopy10 cellsD lamports (aD 6))
      ((Slice.eq_iff _ _).2 (by rw [(infoField _ _ _).2.2,imD,iD6]))
    simpa using this
  have amt1 : vaultAmount1 (rootD.post (aD 6).key) = some 1 := by
    have e : rootD.post (aD 6).key = VaultCopy10 token aD cellsD lamports base (Head14 (bytesD 3) (bytesD 5)) := p6
    rw [e]
    have := vault_amount_put54 base token (Head14 (bytesD 3) (bytesD 5)) 1#u8
      (VaultCopy10 token aD cellsD lamports base (Head14 (bytesD 3) (bytesD 5)))
      ((Slice.eq_iff _ _).2 (by simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val]))
    simpa using this
  have amt2 : vaultAmount1 (FeeRollback43 rootD.post fp bal none (aD 6).key) = some 1 := amt1
  have amtT : vaultAmount1 (Preimage42 rootW.pre fp bal2 none (aD 6).key) = some 1 := by
    have h1 : SameOD55 (Preimage42 rootW.pre fp bal2 none (aD 6).key) (rootW.pre (aD 6).key) := ⟨rfl,rfl⟩
    rw [vault_amount_sameOD55 _ _ (sameOD_trans55 h1 (agree (aD 6).key))]
    exact amt1
  have ne12 : ∀ j : Fin 17, j ≠ 12 → (aW 12).key ≠ (aW j).key := fun j hj e => hj (uniqueAW e).symm
  have post12 : rootW.post (aW 12).key = TokenImage10 base token (Head14 (bytesW 11) (bytesW 14)) 0#u8 := by
    simp [rootW,WitnessRoot22,Execution21.post,splice_other54,ne12 2 (by decide),ne12 3 (by decide),ne12 4 (by decide),
      TokenPost21]
  have amt3 : vaultAmount1 (rootW.post (aD 6).key) = some 0 := by
    rw [← kk,post12]
    have := (token_image_amount10 base token (Head14 (bytesW 11) (bytesW 14)) 0#u8).2
    simpa using this
  -- the receipts and the sums
  have tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tokenId, -⟩ := ant
    exact tokenId
  have chosenBoth := chosen_wire10 pool token aD uniqueAD inputsD.next_lane_image rootBytes fixed.1 fixed.2.2.1 tokenId
  have recD : scopedReceipts16 token [] rootD = [((Chosen10 pool token aD inputsD.next_lane_image rootBytes).1,[pool])] :=
    receipts_dep54 pool token aD cellsD lamports base B (Head14 (bytesD 3) (bytesD 4)) (Head14 (bytesD 3) (bytesD 5))
      inputsD.next_lane_image rootBytes programsDifferent chosenBoth.1
  have verifierNe : dispatch.selected_verifier ≠ token := by
    show (aW 9).key ≠ token
    rw [keyW]; exact verifierToken
  have recW : scopedReceipts16 token [] rootW = [(plan.instruction,[pool])] :=
    receipts_wd54 pool token aW wire cellsW lamportsW R dispatch plan verified marker append
      (TokenImage10 base token (Head14 (bytesW 11) (bytesW 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytesW 11) o) 1#u8) programsDifferent verifierNe rfl
  have neD : (aD 4).key ≠ (aD 6).key := fun e => absurd (uniqueAD e) (by decide)
  have neW : (aD 6).key ≠ (aW 13).key := by
    rw [← kk]; exact fun e => absurd (uniqueAW e) (by decide)
  have contD := contribution_dep54 pool token (aD 4).key (aD 6).key _ chosenBoth.1 chosenBoth.2 neD
  have opW : instructionOp3 (plan.instruction,[]) = some (AmountOp3.transfer (aD 6).key (aW 13).key 1) := by
    rw [← kk]; exact AspisRefine.BorrowFix2.transfer_one_decodes2 token (aW 12).key (aW 11).key (aW 13).key (aW 14).key
  have contW := contribution_wd54 pool token (aD 6).key (aW 13).key plan.instruction rfl opW neW
  have recT := lamp_receipts55 token foreign (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none) foreignToken
  have sumD : sequenceSum17 (deposits16 pool token (aD 6).key)
      [Rss42 token rootD, [],
        [scopedReceipts16 token [] (call6 foreign (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none)
          (.atom (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none)))],
        Rss42 token rootW] = 1 := by
    simp [sequenceSum17,Rss42,recD,recW,recT,deposits16,contD,contW]
  have sumW : sequenceSum17 (debits16 pool token (aD 6).key)
      [Rss42 token rootD, [],
        [scopedReceipts16 token [] (call6 foreign (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none)
          (.atom (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none)))],
        Rss42 token rootW] = 1 := by
    simp [sequenceSum17,Rss42,recD,recW,recT,debits16,contD,contW]
  exact ⟨agree,th.1,th.2,amt0,amt1,amt2,amtT,amt3,sumD,sumW⟩

#print axioms history56
end AspisRefine.BorrowFix56
end
