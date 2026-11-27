# Round 22 statements and hypotheses

Each complete source below includes every statement, explicit premise and proof. Locations refer to the source files; the index also distinguishes plain definitions from local refinements and relative witnesses. These are not complete Layer 1 theorems.

## AspisWithdrawAntecedent22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawAntecedent22.lean`. SHA256 `9ce27450026f13fbf124e06ff43c3e06de54dca3e3c65541b6c19b4fecdfd100`. Receipt `BFIX22-antecedent-05`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawAntecedent22.lean:21`: `theorem antecedent_from_source22`.

```lean
import AspisWithdrawRoot22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
/-- Assemble the whole antecedent from one actual source tuple and its
primitive observations. The final relative witness discharges these local
source precursors in order; no such precursor is a new trust row. -/
theorem antecedent_from_source22 (pool token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (images : Fin 17 → Slice U8)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (base : account_write.AccountCopyV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) (master mint authority destination : Array U8 32#usize)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (handles : Function.Injective (fun i => (a i).data))
    (different : pool ≠ token) (verifierPool : (a 9).key ≠ pool) (verifierToken : (a 9).key ≠ token)
    (owners : (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧ (a 12).owner = token)
    (tag : wire.val[5]? = some (2#u8))
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, images 2 = LaneCounter10 headBytes tailBytes)
    (zeroMarker : (images 4).val = List.replicate 208 (0#u8))
    (vaultImage : images 12 = (TokenImage10 base token (Head14 mint authority) 1#u8).copied_data.deref)
    (destinationImage : images 13 = (TokenImage10 base token (Head14 mint destination) 0#u8).copied_data.deref)
    (source : SourceSites18 pool a wire slot rent runtime runtime inputs header marker plan verified dispatch append)
    (planEq : plan = Plan21 token a inputs.hints.vault_authority)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images))
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (lengths : ∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i)))
    (empty : ∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = [])))
    (balances : ∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports))
    (sdk : account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
      (SignedSeeds18 master plan.authority_bump) 0#usize 2#usize =
      .ok (.Ok (TokenImage10 base token (Head14 mint authority) 0#u8,
        TokenImage10 base token (Head14 mint destination) 1#u8)))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (height : processor.runtime_stack_height_v1 = .ok 1#usize)
    (top : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize)
    (handler : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) wire slot rent runtime = .ok (.Ok (),runtime)) :
    let v := TokenImage10 base token (Head14 mint authority) 0#u8
    let d := TokenImage10 base token (Head14 mint destination) 1#u8
    let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append v d
    WithdrawAntecedent18 pool token a wire slot rent runtime runtime (Cells18 a images) lamports root
      (EntryInstruction22 pool a wire) 1#usize 1#usize 1 := by
  dsimp only
  let cells := Cells18 a images
  let b := EntryWorld22 a cells lamports rest
  have entryData (i : Fin 17) : (b (a i).key).copied_data.deref = images i := by
    dsimp only [b]
    rw [entry_at22 a unique cells lamports rest i]
    simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using cells_at18 a images handles i
  have beforeV := amount_from_data10 (b (a 12).key) base token (Head14 mint authority) 1#u8
    ((entryData 12).trans vaultImage)
  have beforeD := amount_from_data10 (b (a 13).key) base token (Head14 mint destination) 0#u8
    ((entryData 13).trans destinationImage)
  have vInfo := token_image_amount10 base token (Head14 mint authority) 0#u8
  have dInfo := token_image_amount10 base token (Head14 mint destination) 1#u8
  let root := WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append
      (TokenImage10 base token (Head14 mint authority) 0#u8) (TokenImage10 base token (Head14 mint destination) 1#u8)
  have entryRows : AspisContracts.EntryData cells (Entry18 a) root ∧
      AspisContracts.EntryLamports lamports (Entry18 a) root ∧ AspisContracts.EntryOwner (Entry18 a) root := by
    dsimp only [root,WitnessRoot22]
    exact entry_rows22 a unique cells lamports rest (EntryInstruction22 pool a wire) _ _
  have runtimeRows := witness_runtime22 pool a wire cells lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 mint authority) 0#u8) (TokenImage10 base token (Head14 mint destination) 1#u8) height
  refine ⟨fixed,rfl,tag,different,verifierPool,verifierToken,unique,owners.1,owners.2.1,owners.2.2.1,?_,?_,?_,
    carried,entryRows.1,entryRows.2.1,entryRows.2.2,cloneRow,
    metadata22 a images handles lamports lengths empty balances,
    witness_sites22 pool token a wire slot rent runtime cells lamports rest inputs header marker plan verified dispatch append _ _ master
      unique source bytes planEq sdk beforeV beforeD vInfo.2 dInfo.2,tokenId,
    runtimeRows.1,runtimeRows.2.1,top,rfl,rfl,runtimeRows.2.2,handler⟩
  · change SamePageEntry10 b (a 2).key 1
    obtain ⟨headBytes,tailBytes,counter⟩ := counter
    have shape := lane_counter10 headBytes tailBytes
    refine ⟨?_,?_,by decide,by decide,by decide⟩
    · rw [entryData 2,counter]; exact shape.1
    · rw [entryData 2,counter]; exact shape.2
  · change (b (a 4).key).copied_data.deref.val = _
    rw [entryData 4]; exact zeroMarker
  · change NonNative3 token (b (a 12).key)
    have own : (b (a 12).key).copied_owner = token := by
      dsimp only [b]
      rw [entry_at22 a unique cells lamports rest 12]; exact owners.2.2.2
    have nn := (token_image_amount10 base token (Head14 mint authority) 1#u8).1
    refine ⟨own,?_⟩
    rw [entryData 12,vaultImage]
    exact nn.2

#print axioms antecedent_from_source22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawAudit22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawAudit22.lean`. SHA256 `f041517d4740bcda9e7eea35854c550b3ec2b22667d92bfbb766bbaad5513eb1`. Receipt `BFIX22-audit-01`, exit 0.


```lean
import AspisWithdrawCoherentWitness22
import AspisWithdrawLayer2Plug22
import AspisDepositRelativeWitness18

/-! Joint consumer and target audit. Existing proof receipts are reused. -/
#print axioms AspisRefine.BorrowFix22.relative_whole_and_consistent22c
#print axioms AspisRefine.BorrowFix22.authenticated_lane_encoding_goal_false22
#print axioms AspisRefine.BorrowFix22.statement22_to18
#print axioms AspisRefine.BorrowFix22.withdraw_layer2_with_debit22
#print axioms AspisRefine.BorrowFix18m.write_physical_admission17m
#print axioms AspisRefine.BorrowFix18m.relative_whole_and_consistent17m
#print axioms AspisRefine.BorrowFix18.WithdrawalRequestBoundedGoal18
#print axioms AspisRefine.BorrowFix18.HintSplitGoal18
#print axioms AspisRefine.BorrowFix18.CheckpointCodecGoal18
#print axioms AspisRefine.BorrowFix19.InvariantFrontierGoal19
#print axioms AspisRefine.BorrowFix18.MarkerEncodingGoal18
#print axioms AspisRefine.BorrowFix18.MarkerPackGoal18
#print axioms AspisRefine.BorrowFix21.RegistryImagesGoal21
#print axioms AspisRefine.BorrowFix22.WithdrawalResultValidationGoal22
#print axioms AspisRefine.BorrowFix18.NextLaneRowGoal18
#print axioms AspisRefine.BorrowFix22.AuthenticatedLanePositiveGoal22
#print axioms AspisRefine.BorrowFix18.ResultEncodingGoal18
#print axioms AspisRefine.BorrowFix18.TerminalResultCodecGoal18
#print axioms AspisRefine.BorrowFix22.WithdrawalWireTagGoal22
```

## AspisWithdrawCoherentValues22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawCoherentValues22.lean`. SHA256 `b5b2329505eb99de36574c5e595eb8373169553caf5df6d394a87b9c7c9cf77f`. Receipt `BFIX22-coherent-values-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawCoherentValues22.lean:17`: `def ClosedValues22c`.
- `docs/research/future-version/lean/refine/AspisWithdrawCoherentValues22.lean:21`: `def Closed22c`.
- `docs/research/future-version/lean/refine/AspisWithdrawCoherentValues22.lean:24`: `theorem continuation_values_final22c`.

```lean
import AspisWithdrawEncodingCorrection22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- Only the five plain continuation computations consumed by the final
witness; the unused diagnostic invariant-loop target is excluded. -/
def ClosedValues22c : Prop :=
  WithdrawalResultValidationGoal22 ∧ NextLaneRowGoal18 ∧ AuthenticatedLanePositiveGoal22 ∧
    ResultEncodingGoal18 ∧ TerminalResultCodecGoal18

def Closed22c : Prop :=
  ClosedLoad19 ∧ ClosedMarker21 ∧ RegistryImagesGoal21 ∧ ClosedValues22c ∧ WithdrawalWireTagGoal22

theorem continuation_values_final22c (fixed : Fixed10)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (closed : ClosedValues22c)
    (master checkpoint lane deployment destination : Array U8 32#usize) (old : Lane12) (output : U8)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldMaster : old.master = master) (oldRange : old.lane_id.val < 8)
    (oldIndex : old.tree.next_leaf_index = 1#u64)
    (rootCanonical : CanonicalWords11 old.tree.root) (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output)) :
    ∃ (result : TerminalResult18) (next : Lane12) (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 master checkpoint lane deployment old output result)
        (WithdrawalValue19 master deployment destination)) result = .ok (.Ok ()) ∧
    pair_forest.next_pair_forest_lane_v1 old result = .ok (.Ok next) ∧
    pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice resultImage) = .ok (.Ok result) := by
  obtain ⟨empty,emptyOk,emptyCanonical⟩ := empty_roots_success
  have frontier := empty_frontier22 empty emptyCanonical 2#u64
  let result := ResultValue22 master lane output empty
  obtain ⟨valid,against⟩ := closed.1 candidateC master checkpoint lane deployment destination old output empty
    nonzero oldIndex rootCanonical nodes routed emptyOk emptyCanonical
  obtain ⟨next,nextOk,nextMaster,nextBump,nextId,nextIndex,nextRoot,nextFrontier⟩ :=
    closed.2.1 candidateC old result empty emptyOk (by rw [oldIndex]; decide)
      (by simp [result,ResultValue22,oldIndex]) frontier.2
  have nextNonzero : NonzeroBytes18 next.master := by rw [nextMaster,oldMaster]; exact nonzero _ (by simp)
  have nextRange : next.lane_id.val < 8 := by rw [nextId]; exact oldRange
  have nextBound : next.tree.next_leaf_index.val ≤ 1048576 := by rw [nextIndex]; change (2#u64).val ≤ 1048576; decide
  have nextCanonical : CanonicalWords11 next.tree.root := by rw [nextRoot]; exact zero_canonical11
  have nextNodes : CanonicalNodes12 next.tree.frontier := by rw [nextFrontier]; exact frontier.1
  have nextPositive : 0 < next.tree.next_leaf_index.val := by
    rw [nextIndex]; change 0 < (2#u64).val; decide
  have nextShape : FrontierShape12 next.tree.next_leaf_index next.tree.frontier empty := by
    rw [nextIndex,nextFrontier]; exact frontier.2
  obtain ⟨nextImage,nextEncoded⟩ := closed.2.2.1 next empty emptyOk nextNonzero nextRange nextPositive nextBound nextCanonical nextNodes nextShape
  obtain ⟨resultImage,resultEncoded⟩ := closed.2.2.2.1 result valid
  exact ⟨result,next,nextImage,resultImage,rfl,against,nextOk,nextEncoded,resultEncoded,
    closed.2.2.2.2 fixed.2.2.2.2.1 result resultImage resultEncoded⟩

#print axioms Closed22c
#print axioms continuation_values_final22c
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawCoherentWitness22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawCoherentWitness22.lean`. SHA256 `4843c444c97c8d220e548631980ef4907bbd8a4b68d19440644ac4d74a6b6e27`. Receipt `BFIX22-coherent-joint-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawCoherentWitness22.lean:25`: `theorem relative_whole_and_consistent22c`.

```lean
import AspisWithdrawCoherentValues22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment
/- Corrected complete relative withdrawal witness. The refuted canonical-only
encoder target is replaced with its explicitly shaped positive-index target. All keys and plain source outputs
are selected before Obs. Consistency is proved before Obs is assumed. -/
-- This declaration composes thirteen symbolic targets with seventeen-account
-- tables; it performs no concrete hash, tree or recurrence reduction.
set_option maxHeartbeats 400000 in
-- Resolve the normalized AccountInfo aliases transparently during composition.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem relative_whole_and_consistent22c
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ closed : Closed22c,
    (∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9],
      NonzeroBytes18 b) → hints.next_page = 0#u8 →
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
      (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistent21 pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key)) := by
  obtain ⟨registryKey,registryCtor,registryReturned⟩ := fixed.2.1.2 registry
  let a := Accounts22 pool token loader system nativeLoader registryKey raw
  obtain ⟨bytes,returned,_⟩ := select_key_table19 fixed.2.1 total (Key19 pool a)
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 ZeroKeyBytes20
  refine ⟨registryKey,bytes,zero,registryCtor,registryReturned,zeroCtor,returned,?_⟩
  intro closed nonzero nextZero
  have nz (b) (hb : b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9]) := nonzero b hb
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,laneMaster,indexOne,
    laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,prepared⟩ :=
    relative_prefix22 pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release
      masterBump checkpointBump laneBump hints digest hash base rent runtime (lamports (a 4).lamports) g r
      fixed closed.1 closed.2.1 unique systemKey tokenKey returned
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto) nextZero
  obtain ⟨ri,ei,decodedR,decodedE⟩ := closed.2.2.1 fixed.2.2.2.2.1 (bytes 0) (bytes 9) authority binding profile release rb eb
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
  obtain ⟨result,next,nextImage,resultImage,nextIndex,against,nextOk,nextEncoded,resultEncoded,resultDecoded⟩ :=
    continuation_values_final22c fixed candidateC closed.2.2.2.1 (bytes 0) (bytes 1) (bytes 2) deployment (bytes 13)
      inputs.lane inputs.output_lane
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
      laneMaster laneRange indexOne canonical nodes routed
  have tagImage := closed.2.2.2.2 inputs.request (WithdrawalValue19 (bytes 0) deployment (bytes 13)) requestImage
    (by rw [requestEq]) requestEncoded
  have tag : wire.val[5]? = some (2#u8) := by
    rw [wireBytes]
    simpa only [List.getElem?_append,requestImage.length_eq,UScalar.ofNatCore_val_eq,
      show (5:Nat) < 320 from by decide,ite_true] using tagImage
  let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
  let dispatch := Dispatch22 a requestImage
  let verified := VerifiedImage21 result nextImage resultImage
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,Accounts22,corrected_key20,raw_key22] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,Accounts22,corrected_data20,raw_data22] using handles
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have consistent := obs_consistent21 fixed pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints
    profile release rb eb digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage
    uniqueA guards handlesA returned registryReturned zeroCtor master mint checkpoint laneMaster
    (by simp [images,FullImages22,PrefixImages21]) nextIndex
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,nextIndex,
    consistent,allocation_consistent22 result nextImage resultImage,?_⟩
  intro carried cloneRow obs
  have completed := complete_observed22 pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release
    masterBump checkpointBump rb eb hints background wire requestImage m c l inputs markerImage digest seed hash base rent runtime lamports rest
    g r back ri ei result next nextImage resultImage slot fixed unique handles different verifierPool verifierToken tokenKey registryCtor returned
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
    requestEq masterEq checkpointEq counter requestEncoded tag decodedR decodedE against nextOk nextEncoded resultEncoded resultDecoded prepared
    carried cloneRow obs
  exact ⟨completed,obs.1.1.1.2.2.2.2.1.2.2.2⟩

#print axioms relative_whole_and_consistent22c
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawComplete22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawComplete22.lean`. SHA256 `5122054027cfc1f5acf968133f68029b3e9776d7f12c8d2b952be9d74a8512c9`. Receipt `BFIX22-complete-03`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawComplete22.lean:20`: `def Completed22`.
- `docs/research/future-version/lean/refine/AspisWithdrawComplete22.lean:44`: `theorem complete_observed22`.

```lean
import AspisWithdrawObservations22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
local notation "hostRuntime" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
/-- One common execution's source stages, whole antecedent, and exact
registered verifier observation. This is a conclusion, never a hypothesis. -/
def Completed22 (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 17 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 18 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValue21) (entryImage : Array U8 192#usize)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (bump : U8) : Prop :=
  let plan := Plan21 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
  SourceSites18 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,2#u16⟩ marker plan verified dispatch append ∧
  pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)
    inputs.lane verified markerImage none = .ok (.Ok ()) ∧
  WithdrawAntecedent18 pool token a wire slot rent runtime runtime (Cells18 a images) lamports root
    (EntryInstruction22 pool a wire) 1#usize 1#usize 1 ∧
  VerifierConclusion22 a dispatch (a 9).key (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) entry ∧
  solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice entryImage) ∧
  aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice entryImage) = .ok (.Ok entry)

theorem complete_observed22
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump rb eb : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (wire : Slice U8) (requestImage : Array U8 320#usize)
    (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize) (slot : U64)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (raw i).key))
    (handles : Function.Injective (fun i => (raw i).data))
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (tokenKey : (raw 15).key = token)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registry = .ok registryKey)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [registry,authority,binding], NonzeroBytes18 b)
    (requestEq : inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩)
    (masterEq : inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump)
    (checkpointEq : inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump)
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice l = LaneCounter10 headBytes tailBytes)
    (requestEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage))
    (tag : wire.val[5]? = some (2#u8))
    (decodedR : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (Registry21 (bytes 0) authority binding rb)))
    (decodedE : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)))
    (against : aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result)
        (WithdrawalValue19 (bytes 0) deployment (bytes 13))) result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage))
    (resultDecoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice resultImage) = .ok (.Ok result))
    (prepared : let a := Accounts22 pool token loader system nativeLoader registryKey raw
      ObsPrepare21 pool token loader system nativeLoader a bytes inputs m c l (Page20 (bytes 2) inputs.lane)
        hints digest seed hash base rent (lamports (a 4).lamports) g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (Plan21 token a hints.vault_authority),none),runtime)) :
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
    Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
      hints digest seed hash base rent lamports g r back dispatch verified markerImage →
    Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
      (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority := by
  dsimp only
  let a := Accounts22 pool token loader system nativeLoader registryKey raw
  let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
  let verified := VerifiedImage21 result nextImage resultImage
  let dispatch := Dispatch22 a requestImage
  intro carried cloneRow obs
  obtain ⟨obsPrepare,obsRegistry,clones,call,allocation,signed,writes,lengths,empty,balances,height,top,returnSet⟩ := obs
  obtain ⟨loaded,hintsEq,preparedOk⟩ := prepared obsPrepare
  obtain ⟨br,rr,be,re,findR,findE⟩ := obsRegistry
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,Accounts22,corrected_key20,raw_key22] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,Accounts22,corrected_data20,raw_data22] using handles
  have tokenKeyA : (a 15).key = token := by simpa only [a,Accounts22,corrected_key20,raw_key22] using tokenKey
  have metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true := by
    simp [a,Accounts22,Accounts20,Accounts19]
  have transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false := by
    simp [a,Accounts22,Accounts20,Accounts19,Raw22]
  have readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧ (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false := by simp [a,Accounts22,Accounts20,Accounts19,Raw22]
  have entry : ∀ i ∈ ([0,1,2] : List (Fin 17)), (a i).owner = pool ∧ (a i).executable = false ∧ (a i).is_signer = false := by
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [a,Accounts22,Accounts20,Accounts19]
  obtain ⟨_,_,_,_,_,_,_,_,_,loaderId,tokenId,_⟩ := obsPrepare.2.2.1
  have auth := registry_auth21 fixed a registryKey (bytes 0) (bytes 9) registry authority binding profile release rb eb ri ei slot g r
    nonzero readonly (returned 0) registryCtor decodedR decodedE br rr be re findR findE
  have dispatched := dispatch22 fixed pool loader a (bytes 17) (bytes 0) (bytes 9) registry authority binding profile release
    (WithdrawalValue19 (bytes 0) deployment (bytes 13)) slot requestImage uniqueA (returned 17) (returned 0) (returned 9)
    metadata transport entry loaderId (by rw [←requestEq]; exact requestEncoded) auth
  have dispatched' : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch) := by
    rw [requestEq,masterEq]; exact dispatched
  have invoked := verifier_invoke22 fixed a loader dispatch result resultImage back uniqueA rfl metadata transport loaderId resultDecoded clones call allocation
  have kb0 : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have kb1 : solana_pubkey.Pubkey.to_bytes (a 1).key = .ok (bytes 1) := returned 1
  have kb2 : solana_pubkey.Pubkey.to_bytes (a 2).key = .ok (bytes 2) := returned 2
  have commonOk : pair_forest.terminal_common_box_v1 (a 0).key (a 1).key (a 2).key inputs.master inputs.checkpoint
      inputs.lane inputs.output_lane result =
      .ok (Common22 (bytes 0) (bytes 1) (bytes 2) deployment inputs.lane inputs.output_lane result) := by
    simp [pair_forest.terminal_common_box_v1,kb0,kb1,kb2,masterEq,checkpointEq,
      MasterValue12,CheckpointValue19,Common22,lift,bind_tc_eq]
  have validated : pair_forest.validate_authenticated_terminal_result_v1 (a 0).key (a 1).key (a 2).key
      inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result = .ok (.Ok ()) := by
    simp only [pair_forest.validate_authenticated_terminal_result_v1,commonOk,bind_ok,requestEq,
      pair_forest.withdrawal_terminal_statement_box_v1,against,core.result.Result.map_err]
  have checked := verify_from_calls22 pool a inputs slot dispatch result next nextImage resultImage dispatched' invoked validated nextOk nextEncoded resultEncoded
  have settled := settle21 fixed token a hints.vault_authority uniqueA tokenKeyA base _ _ (bytes 0) (bytes 11) (bytes 14) (bytes 13)
    back runtime (returned 0) (fixed.2.1.1 _ _ (returned 11)) (fixed.2.1.1 _ _ (returned 14))
    (fixed.2.1.1 _ _ (returned 13)) tokenId rfl rfl signed
  have wrote := writes21 a inputs.lane verified markerImage l (Page20 (bytes 2) inputs.lane) g r
    obsPrepare.1.1.2.2.2.2.2.1 obsPrepare.1.1.2.2.2.2.2.2.1 obsPrepare.1.2.1.1 obsPrepare.1.2.1.2.1
    obsPrepare.2.1.2.1 obsPrepare.2.1.2.2 writes
  have handler := handler_from_stages22 pool a wire slot rent runtime inputs
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified loaded preparedOk checked settled wrote returnSet
  have appendOk := page_append_two12 (⟨(a 2).key,0#u64,0#u64,2#u16⟩ : history.RootPageHeaderV1)
    result.verified_afterstate.next_root (digestEncoderBytes result.verified_afterstate.next_root) rfl (digest_encoder_returns _)
  have sites : SourceSites18 pool a wire slot rent runtime runtime inputs ⟨(a 2).key,0#u64,0#u64,2#u16⟩
      ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified dispatch
      (PageAppend12 (digestEncoderBytes result.verified_afterstate.next_root)) :=
    ⟨loaded,preparedOk,rfl,dispatched',checked,settled,appendOk⟩
  have whole := antecedent_from_source22 pool token a wire slot rent runtime images lamports rest base inputs _
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩ (Plan21 token a hints.vault_authority) verified dispatch
    (PageAppend12 (digestEncoderBytes result.verified_afterstate.next_root)) (bytes 0) (bytes 11) (bytes 14) (bytes 13)
    fixed uniqueA handlesA different
    (by simpa only [a,Accounts22,corrected_key20,raw_key22] using verifierPool)
    (by simpa only [a,Accounts22,corrected_key20,raw_key22] using verifierToken)
    (by simp [a,Accounts22,Accounts20,Accounts19]) tag
    (by simpa [images,FullImages22,PrefixImages21,LayoutImages20,LoadImages19] using counter)
    (by simp [-List.reduceReplicate,images,FullImages22,PrefixImages21,zeroBytes3,Array.to_slice])
    (by simp [images,FullImages22,PrefixImages21]) (by simp [images,FullImages22,PrefixImages21]) sites
    (by rw [hintsEq]) (returned 0) carried cloneRow lengths empty balances signed.2 tokenId height top handler
  refine ⟨sites,wrote,whole,?_,be,re,decodedE⟩
  exact ⟨rfl,returned 9,rfl,call,rfl,rfl,by simp [VerifierInstruction18,alloc.vec.Vec.val]⟩

#print axioms complete_observed22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawContinuationGoals22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean`. SHA256 `030bb72e6bd0805dbfa82a7938fab6f0437c07c592151635456a7cc0da93f585`. Receipt `BFIX22-continuation-values-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:15`: `def EmptyFrontier22`.
- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:18`: `def ResultValue22`.
- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:21`: `def Common22`.
- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:31`: `def WithdrawalResultValidationGoal22`.
- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:46`: `def WithdrawalWireTagGoal22`.
- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:52`: `def ClosedContinuation22`.
- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:57`: `theorem empty_frontier22`.
- `docs/research/future-version/lean/refine/AspisWithdrawContinuationGoals22.lean:67`: `theorem continuation_values22`.

```lean
import AspisWithdrawLoadFacts22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

def EmptyFrontier22 (empty : EmptyRoots12) : Frontier12 :=
  Array.make 20#usize (empty.val.take 20) (by simp)

def ResultValue22 (master lane : Array U8 32#usize) (output : U8) (empty : EmptyRoots12) : TerminalResult18 :=
  ⟨.Withdrawal,master,lane,output,ZeroDigest11,⟨2#u64,ZeroDigest11,EmptyFrontier22 empty⟩⟩

def Common22 (master checkpoint lane deployment : Array U8 32#usize) (old : Lane12)
    (output : U8) (result : TerminalResult18) :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1 :=
  ⟨master,checkpoint,lane,output,1#u64,ZeroDigest11,
    ⟨⟨master,deployment,old.tree.next_leaf_index,old.tree.next_leaf_index,old.tree.root,old.tree.frontier⟩,
      result.verified_afterstate⟩⟩

/-- Plain statement/result validation on canonical live-snapshot values.
The result is a defined observation candidate, with no verifier-reason claim.
C is explicit because the late-statement encoder reaches optional-U64 equality. -/
def WithdrawalResultValidationGoal22 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 →
  ∀ (master checkpoint lane deployment destination : Array U8 32#usize)
    (old : Lane12) (output : U8) (empty : EmptyRoots12),
  (∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b) →
  old.tree.next_leaf_index = 1#u64 → CanonicalWords11 old.tree.root → CanonicalNodes12 old.tree.frontier →
  aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output) →
  empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty → CanonicalNodes12 empty →
  let result := ResultValue22 master lane output empty
  aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) ∧
  aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
    (.Withdrawal (Common22 master checkpoint lane deployment old output result)
      (WithdrawalValue19 master deployment destination)) result = .ok (.Ok ())

/-- The tag is an encoder property on plain bytes, not a runtime observation. -/
def WithdrawalWireTagGoal22 : Prop :=
  ∀ (request : Request18) (pub : WithdrawalPublic18) (bytes : Array U8 320#usize),
    request.public = .Withdrawal pub →
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) →
    bytes.val[5]? = some (2#u8)

def ClosedContinuation22 : Prop :=
  InvariantCanonicalGoal22 ∧ RegistryImagesGoal21 ∧ WithdrawalResultValidationGoal22 ∧
  NextLaneRowGoal18 ∧ AuthenticatedLaneEncodingGoal18 ∧ ResultEncodingGoal18 ∧
  TerminalResultCodecGoal18 ∧ WithdrawalWireTagGoal22

theorem empty_frontier22 (empty : EmptyRoots12) (canonical : CanonicalNodes12 empty) (n : U64) :
    CanonicalNodes12 (EmptyFrontier22 empty) ∧ FrontierShape12 n (EmptyFrontier22 empty) empty := by
  constructor
  · intro node member
    exact canonical node (List.mem_of_mem_take (by simpa only [EmptyFrontier22,Array.make_val] using member))
  · intro i _
    simp [EmptyFrontier22,List.getElem?_take,i.isLt]

/-- Pure values and images selected before any CPI observation. Every
precursor here is an emitted computation on plain bytes/fields/integers. -/
theorem continuation_values22 (fixed : Fixed10)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (closed : ClosedContinuation22)
    (master checkpoint lane deployment destination : Array U8 32#usize) (old : Lane12) (output : U8)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldMaster : old.master = master) (oldRange : old.lane_id.val < 8)
    (oldIndex : old.tree.next_leaf_index = 1#u64)
    (rootCanonical : CanonicalWords11 old.tree.root) (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output)) :
    ∃ (result : TerminalResult18) (next : Lane12) (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 master checkpoint lane deployment old output result)
        (WithdrawalValue19 master deployment destination)) result = .ok (.Ok ()) ∧
    pair_forest.next_pair_forest_lane_v1 old result = .ok (.Ok next) ∧
    pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice resultImage) = .ok (.Ok result) := by
  obtain ⟨empty,emptyOk,emptyCanonical⟩ := empty_roots_success
  have frontier := empty_frontier22 empty emptyCanonical 2#u64
  let result := ResultValue22 master lane output empty
  obtain ⟨valid,against⟩ := closed.2.2.1 candidateC master checkpoint lane deployment destination old output empty
    nonzero oldIndex rootCanonical nodes routed emptyOk emptyCanonical
  obtain ⟨next,nextOk,nextMaster,nextBump,nextId,nextIndex,nextRoot,nextFrontier⟩ :=
    closed.2.2.2.1 candidateC old result empty emptyOk (by rw [oldIndex]; decide)
      (by simp [result,ResultValue22,oldIndex]) frontier.2
  have nextNonzero : NonzeroBytes18 next.master := by rw [nextMaster,oldMaster]; exact nonzero _ (by simp)
  have nextRange : next.lane_id.val < 8 := by rw [nextId]; exact oldRange
  have nextBound : next.tree.next_leaf_index.val ≤ 1048576 := by rw [nextIndex]; change (2#u64).val ≤ 1048576; decide
  have nextCanonical : CanonicalWords11 next.tree.root := by rw [nextRoot]; exact zero_canonical11
  have nextNodes : CanonicalNodes12 next.tree.frontier := by rw [nextFrontier]; exact frontier.1
  obtain ⟨nextImage,nextEncoded⟩ := closed.2.2.2.2.1 next nextNonzero nextRange nextBound nextCanonical nextNodes
  obtain ⟨resultImage,resultEncoded⟩ := closed.2.2.2.2.2.1 result valid
  exact ⟨result,next,nextImage,resultImage,rfl,against,nextOk,nextEncoded,resultEncoded,
    closed.2.2.2.2.2.2.1 fixed.2.2.2.2.1 result resultImage resultEncoded⟩

#print axioms WithdrawalResultValidationGoal22
#print axioms WithdrawalWireTagGoal22
#print axioms ClosedContinuation22
#print axioms empty_frontier22
#print axioms continuation_values22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawDispatch22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawDispatch22.lean`. SHA256 `7ac3e723f9d119f4491a60b066836b30223bd2556b626c1aa1ab12937c69296d`. Receipt `BFIX22-dispatch-04`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawDispatch22.lean:16`: `def ObsLoaderMap22`.
- `docs/research/future-version/lean/refine/AspisWithdrawDispatch22.lean:21`: `def Dispatch22`.
- `docs/research/future-version/lean/refine/AspisWithdrawDispatch22.lean:27`: `theorem dispatch22`.

```lean
import AspisWithdrawVerifierInvoke22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- A defined std map on None in loader-policy matching. It calls no closure. -/
def ObsLoaderMap22 (loader : solana_pubkey.Pubkey) : Prop :=
  core.option.Option.map
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool
    none loader = .ok none

def Dispatch22 (a : Fin 17 → solana_account_info.AccountInfo) (image : Array U8 320#usize) :
    pair_forest_dispatch.PlannedPairForestDispatchV1 := ⟨(a 9).key,⟨Array.to_slice image⟩⟩

/-- Registry authentication, transport checks and the exact request encoding
compose into the actual terminal dispatch. The registry helper is a local
precursor discharged by registry_auth21 at the joint application. -/
theorem dispatch22 (fixed : Fixed10) (pool loader : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (program master verifier registryBytes authority binding profile release : Array U8 32#usize)
    (pub : WithdrawalPublic18) (slot : U64) (image : Array U8 320#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (poolBytes : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (verifierBytes : solana_pubkey.Pubkey.to_bytes (a 9).key = .ok verifier)
    (metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false)
    (entry : ∀ i ∈ ([0,1,2] : List (Fin 17)),
      (a i).owner = pool ∧ (a i).executable = false ∧ (a i).is_signer = false)
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader)
    (encoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      ⟨profile,release,program,.Withdrawal pub⟩ = .ok (.Ok image))
    (authenticated : AspisX2.registry.authenticate_verifier_selection_v1 (a 0).key
      (policy3 registryBytes authority binding) (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelection21 (policy3 registryBytes authority binding) master verifier profile release slot))) :
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      (policy3 registryBytes authority binding) (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
      ⟨profile,release,program,.Withdrawal pub⟩ slot = .ok (.Ok (Dispatch22 a image)) := by
  have programOk := verifier_program21 fixed a loader metadata loaderId
  have transportOk := verifier_transport21 fixed a unique transport
  have distinct := checkpoint_distinct21 fixed a unique
  have e0 := entry 0 (by simp)
  have e1 := entry 1 (by simp)
  have e2 := entry 2 (by simp)
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have bytesVec := clone_bytes14 (Array.to_slice image)
  have mapNone : ObsLoaderMap22 loader := by rfl
  unfold ObsLoaderMap22 at mapNone
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
  simp only [encoded,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok]
  simp only [alloc.slice.Slice.to_vec,Slice.clone,bytesVec,bind_ok]
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
  simp [poolBytes,transportOk,programOk,distinct,verifierBytes,authenticated,masterBytes,
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner,
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches,AuthSelection21,mapNone,metadata.1,
    core.option.Option.unwrap_or,core.array.equality.PartialEqArray.eq,core.array.equality.PartialEqArray.ne,
    byte_array_eq3,byte_zip_self12,eqRow,unique.eq_iff,e0.1,e0.2.1,e0.2.2,e1.1,e1.2.1,e1.2.2,e2.1,e2.2.1,e2.2.2,
    Dispatch22,Array.to_slice,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms dispatch22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawEncodingCorrection22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean`. SHA256 `134fd03285780ad7aa86577609c811dfd4df5389487f326b0879f4993990392b`. Receipt `BFIX22-encoding-correction-03`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:15`: `def OneDigest22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:17`: `def BadNode22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:20`: `def BadFrontier22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:23`: `def BadLane22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:26`: `theorem bad_node22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:40`: `theorem bad_frontier_canonical22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:49`: `theorem bad_frontier_rejects22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:79`: `theorem bad_lane_rejects22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:93`: `theorem authenticated_lane_encoding_goal_false22`.
- `docs/research/future-version/lean/refine/AspisWithdrawEncodingCorrection22.lean:104`: `def AuthenticatedLanePositiveGoal22`.

```lean
import AspisWithdrawLayer2Plug22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

def OneDigest22 : Digest12 := Array.make 8#usize [1#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32]

def BadNode22 (empty : EmptyRoots12) : Digest12 :=
  if emptyAt3 empty 0 = ZeroDigest11 then OneDigest22 else ZeroDigest11

def BadFrontier22 (empty : EmptyRoots12) : Frontier12 :=
  Array.make 20#usize (BadNode22 empty :: List.replicate 19 ZeroDigest11) (by simp)

def BadLane22 (empty : EmptyRoots12) : Lane12 :=
  ⟨0#u8,OneBytes18,0#u8,⟨2#u64,ZeroDigest11,BadFrontier22 empty⟩⟩

theorem bad_node22 (empty : EmptyRoots12) : CanonicalWords11 (BadNode22 empty) ∧ BadNode22 empty ≠ emptyAt3 empty 0 := by
  have one : OneDigest22 ≠ ZeroDigest11 := by
    intro eq
    have first := congrArg (fun a : Digest12 => a.val.head?) eq
    simp [OneDigest22,ZeroDigest11,Array.repeat_val,Array.make_val] at first
  have oneCanonical : CanonicalWords11 OneDigest22 := by
    intro x hx
    simp only [OneDigest22,Array.make_val,List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
    rcases hx with rfl | rfl <;> decide
  unfold BadNode22
  split
  next eq => exact ⟨oneCanonical,by rw [eq]; exact one⟩
  next ne => exact ⟨zero_canonical11,Ne.symm ne⟩

theorem bad_frontier_canonical22 (empty : EmptyRoots12) : CanonicalNodes12 (BadFrontier22 empty) := by
  intro node member
  simp only [BadFrontier22,Array.make_val,List.mem_cons,List.mem_replicate] at member
  rcases member with rfl | ⟨_,rfl⟩
  · exact (bad_node22 empty).1
  · exact zero_canonical11

/-- Only the first failed frontier cell is reduced; the remaining nineteen
cells are not visited. -/
theorem bad_frontier_rejects22 (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop0 2#u64 (BadFrontier22 empty) true 0#usize = .ok false := by
  have readEmpty := empty_read_level3 empty 0#usize (by decide)
  have readNode : Array.index_usize (BadFrontier22 empty) 0#usize = .ok (BadNode22 empty) := by
    simp [BadFrontier22,Array.index_usize,Array.make_val]
  have different := (bad_node22 empty).2
  have valsDifferent : (BadNode22 empty).val ≠ (emptyAt3 empty 0).val := by
    intro eq; apply different; apply Aeneas.Std.Array.ext; exact eq
  have compare : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (BadNode22 empty) (emptyAt3 empty 0) = .ok false := by
    rw [field_array_eq3]
    simp [valsDifferent]
  have add : Usize.wrapping_add 0#usize 1#usize = 1#usize := usize_add_eq _ _ _ (by decide)
  have castZero : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  have shift : U64.wrapping_shr 2#u64 0#u32 = 2#u64 := by decide
  have step : pair_forest.encode_lane_from_authenticated_result_v1_loop0.body 2#u64 (BadFrontier22 empty) true 0#usize =
      .ok (.cont (false,1#usize)) := by
    unfold pair_forest.encode_lane_from_authenticated_result_v1_loop0.body
    simp only [ite_true,aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH]
    simp [castZero,shift,readNode,emptyOk,readEmpty,compare,add,lift,bind_tc_eq]
  unfold pair_forest.encode_lane_from_authenticated_result_v1_loop0
  rw [loop.eq_1]
  dsimp only
  rw [step,bind_ok]
  dsimp only
  rw [loop.eq_1]
  simp [pair_forest.encode_lane_from_authenticated_result_v1_loop0.body]

theorem bad_lane_rejects22 (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) :
    pair_forest.encode_lane_from_authenticated_result_v1 (BadLane22 empty) =
      .ok (.Err (.Custom (UScalar.cast .U32 (read_discriminant error.PoolV1ProgramError.StateHistoryMismatch)))) := by
  have nz : NonzeroBytes18 OneBytes18 := by simp [NonzeroBytes18,OneBytes18,Array.make_val]
  have loopOk := bad_frontier_rejects22 empty emptyOk
  simp [pair_forest.encode_lane_from_authenticated_result_v1,BadLane22,nonzero_compare3 OneBytes18 nz,
    pair_capacity_value3,loopOk,core.convert.IntoFrom.into,
    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError,
    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError.from,
    error.pool_v1_program_error_code,lift,bind_tc_eq]

/-- The inherited canonical-only target is false on its own positive-index
input domain. This refutes that target, not the shaped withdrawal witness. -/
theorem authenticated_lane_encoding_goal_false22 : ¬ AuthenticatedLaneEncodingGoal18 := by
  intro target
  obtain ⟨empty,emptyOk,_⟩ := empty_roots_success
  have nonzero : NonzeroBytes18 OneBytes18 := by simp [NonzeroBytes18,OneBytes18,Array.make_val]
  obtain ⟨image,encoded⟩ := target (BadLane22 empty) nonzero (by change (0#u8).val < 8; decide)
    (by change (2#u64).val ≤ 1048576; decide) zero_canonical11 (bad_frontier_canonical22 empty)
  rw [bad_lane_rejects22 empty emptyOk] at encoded
  cases Result.ok_injective encoded

/-- Corrected plain encoder target for the positive-index branch consumed
by this witness. Inactive frontier entries are explicitly linked. -/
def AuthenticatedLanePositiveGoal22 : Prop :=
  ∀ (lane : Lane12) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    NonzeroBytes18 lane.master → lane.lane_id.val < 8 →
    0 < lane.tree.next_leaf_index.val → lane.tree.next_leaf_index.val ≤ 1048576 →
    CanonicalWords11 lane.tree.root → CanonicalNodes12 lane.tree.frontier →
    FrontierShape12 lane.tree.next_leaf_index lane.tree.frontier empty →
    ∃ bytes : Array U8 768#usize,
      pair_forest.encode_lane_from_authenticated_result_v1 lane = .ok (.Ok bytes)

#print axioms bad_node22
#print axioms bad_frontier_canonical22
#print axioms bad_frontier_rejects22
#print axioms bad_lane_rejects22
#print axioms authenticated_lane_encoding_goal_false22
#print axioms AuthenticatedLanePositiveGoal22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawLayer1Statement22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawLayer1Statement22.lean`. SHA256 `5b5ffa804eab1010e2a31890474e90588484616f341734e9effdcdfaa95e3b5c`. Receipt `BFIX22-statement-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawLayer1Statement22.lean:17`: `def WithdrawLayer1Statement22`.
- `docs/research/future-version/lean/refine/AspisWithdrawLayer1Statement22.lean:55`: `abbrev Statement22`.
- `docs/research/future-version/lean/refine/AspisWithdrawLayer1Statement22.lean:61`: `theorem statement22_to18`.
- `docs/research/future-version/lean/refine/AspisWithdrawLayer1Statement22.lean:72`: `theorem verifier_metas_readonly22`.

```lean
import AspisWithdrawRelativeWitness22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultCons.Hybrid16
def WithdrawLayer1Statement22 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n →
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    plan.amount.val = pub.amount.val ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8)
      (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      VerifierConclusion22 a dispatch reported returnedBytes entry ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref =
        .ok (.Ok verified.authenticated.value)

abbrev Statement22 := WithdrawLayer1Statement22

/-- The new conclusion exposes the registered callee, exact instruction,
reported setter, outcome and decoded bytes for the same call. It preserves
the old antecedent and every old conclusion clause. Neither Layer 1
proposition is asserted proved by this statement-level projection. -/
theorem statement22_to18 (layer1 : Statement22) : Statement18 := by
  intro pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent
  obtain ⟨physical,depthOne,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate,_⟩ :=
      layer1 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent
  exact ⟨physical,depthOne,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate⟩

/-- Every meta sent at the selected verifier call is read-only. -/
theorem verifier_metas_readonly22 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) :
    ∀ accountMeta ∈ (VerifierInstruction18 a dispatch).accounts.val, accountMeta.is_writable = false := by
  intro accountMeta member
  simp only [VerifierInstruction18,alloc.vec.Vec.val,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

#print axioms WithdrawLayer1Statement22
#print axioms statement22_to18
#print axioms verifier_metas_readonly22

end AspisRefine.BorrowFix22
end
```

## AspisWithdrawLayer2Plug22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawLayer2Plug22.lean`. SHA256 `a2e171800b1796d243f4dcc7584ab978ff7054779897be5e8cc25f421fb3c669`. Receipt `BFIX22-plug-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawLayer2Plug22.lean:19`: `theorem withdraw_layer2_with_debit22`.

```lean
import AspisWithdrawLayer1Statement22
import AspisWithdrawConsumer18
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Payment AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
theorem withdraw_layer2_with_debit22 (layer1 : Statement22)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rss] t.1.before t.1.after ∧
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  exact withdraw_layer2_with_debit18 (statement22_to18 layer1) pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h system t rss systemDifferent preprocess committed rootEnumeration
    soleRoot threading receiptAssembly onlyPool

#print axioms withdraw_layer2_with_debit22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawLoad22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawLoad22.lean`. SHA256 `1c640e027311546a9d3f9276d12de32e8f2b60514c16c51e154aceb13549ef31`. Receipt `BFIX22-load-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawLoad22.lean:18`: `theorem load_relative22`.

```lean
import AspisWithdrawVerify22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

theorem load_relative22
    (pool token loader system : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (program masterBytes mint tokenBytes deployment registry authority binding checkpointBytes destination profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (fixed : Fixed10) (closed : ClosedLoad19)
    (nonzero : ∀ b ∈ [program,masterBytes,mint,tokenBytes,deployment,registry,authority,binding,checkpointBytes,destination,profile,release],
      NonzeroBytes18 b) :
    let a := Accounts19 pool token loader system raw
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1),
    inputs.request = ⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination)⟩ ∧
    inputs.master = MasterValue12 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump ∧
    inputs.checkpoint = CheckpointValue19 masterBytes deployment checkpointBump ∧
    inputs.lane.master = masterBytes ∧
    inputs.lane.tree.next_leaf_index = 1#u64 ∧
    inputs.lane.lane_id = inputs.output_lane ∧ inputs.lane.lane_id.val < 8 ∧
    CanonicalWords11 inputs.lane.tree.root ∧ CanonicalNodes12 inputs.lane.tree.frontier ∧
    (∃ header : Array U8 88#usize, ∃ tail : Array U8 672#usize,
      Array.to_slice laneImage = LaneCounter10 header tail) ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok inputs.output_lane) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request =
      .ok (.Ok requestImage) ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
    ∀ g r, ObsLoad19 pool a program checkpointBytes inputs masterImage checkpointImage laneImage g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
  dsimp only
  let a := Accounts19 pool token loader system raw
  obtain ⟨requestTarget,hintTarget,checkpointTarget,frontierTarget⟩ := closed
  have nz (b) (member : b ∈ [program,masterBytes,mint,tokenBytes,deployment,registry,authority,binding,checkpointBytes,destination,profile,release]) := nonzero b member
  have publicDomain : PublicDomain18 (WithdrawalValue19 masterBytes deployment destination) := by
    change NonzeroBytes18 masterBytes ∧ NonzeroBytes18 deployment ∧ NonzeroBytes18 destination ∧
      (1#u32).val < 2147483647 ∧ CanonicalWords11 ZeroDigest11 ∧ CanonicalWords11 ZeroDigest11 ∧
      CanonicalWords11 ZeroDigest11 ∧ 0 < (1#u32).val ∧ (1#u32).val < 1073741824
    exact ⟨nz _ (by simp),nz _ (by simp),nz _ (by simp),by decide,zero_canonical11,
      zero_canonical11,zero_canonical11,by decide,by decide⟩
  obtain ⟨requestImage,requestEncoded,requestDecoded⟩ := requestTarget fixed.2.2.2.2.1
    profile release program (WithdrawalValue19 masterBytes deployment destination)
    (nz _ (by simp)) (nz _ (by simp)) (nz _ (by simp)) publicDomain (by change (1#u64).val ≤ 1048576; decide)
  obtain ⟨wire,wireBytes,splitOk⟩ := hintTarget requestImage hints
  obtain ⟨masterImage,masterEncoded,masterDecoded⟩ := AspisRefine.BorrowFix15.closed_targets15.1 fixed.2.2.2.2.1
    masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto) (by decide)
  have cpBindings := checkpoint_request_bindings19 masterBytes deployment destination checkpointBump
  obtain ⟨checkpointImage,checkpointEncoded,checkpointDecoded⟩ := checkpointTarget fixed.2.2.2.2.1
    (CheckpointValue19 masterBytes deployment checkpointBump) (nz masterBytes (by simp)) (nz deployment (by simp)) zero_canonical11 cpBindings.2.2.2.2
  obtain ⟨laneId,laneOk,laneRange⟩ := deposit_lane_success ZeroDigest11 zero_canonical11
  have outputOk : pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok laneId) := laneOk
  obtain ⟨empty,tree,emptyOk,indexOne,canonical,nodes,shape,valid⟩ := initial_tree19
  let laneImage := laneBytes3 masterBytes laneId laneBump tree
  let master := MasterValue12 masterBytes mint tokenBytes deployment registry authority binding (1#u32) masterBump
  let checkpoint := CheckpointValue19 masterBytes deployment checkpointBump
  let inputs : pair_forest.TerminalInputsV1 :=
    ⟨⟨profile,release,program,.Withdrawal (WithdrawalValue19 masterBytes deployment destination)⟩,
      hints,master,checkpoint,⟨laneBump,masterBytes,laneId,tree⟩,laneId,true⟩
  have counter : ∃ header : Array U8 88#usize, ∃ tail : Array U8 672#usize,
      Array.to_slice laneImage = LaneCounter10 header tail := by
    exact lane_counter_image3 masterBytes laneId laneBump tree indexOne
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,rfl,rfl,rfl,rfl,indexOne,
    rfl,laneRange,canonical,nodes,counter,outputOk,requestEncoded,wireBytes,checkpointEncoded,?_⟩
  intro g r obs
  obtain ⟨borrowM,readM,masterBytesOk,pdaM,checkpointObs,borrowL,readL,pdaL,programOk,checkpointBytesOk⟩ := obs
  have normalM : MasterInfo12 (a 0) pool = a 0 := by simp [a,Accounts19,MasterInfo12]
  have masterSuccess := terminal_master_from_image12 pool (a 0) master masterImage fixed (g 0) (r 0)
    (by simpa only [normalM] using borrowM) readM masterDecoded masterBytesOk pdaM
  rw [normalM] at masterSuccess
  have normalC : CheckpointInfo19 pool (a 1) = a 1 := by simp [a,Accounts19,CheckpointInfo19,MasterInfo12]
  have checkpointSuccess := checkpoint_from_image19 pool (a 0).key (a 1) checkpoint checkpointImage fixed (g 1) (r 1)
    checkpointDecoded (by simpa only [normalC] using checkpointObs)
  rw [normalC] at checkpointSuccess
  have laneSuccess := terminal_lane_boundary19 frontierTarget fixed pool (a 0).key (a 2)
    masterBytes laneId laneBump tree empty (nz _ (by simp)) laneRange
    (by rw [indexOne]; decide) (by rw [indexOne]; decide) canonical nodes shape emptyOk
    (by simp [a,Accounts19]) (by simp [a,Accounts19]) (by simp [a,Accounts19]) (by simp [a,Accounts19])
    (g 2) (r 2) borrowL readL masterBytesOk pdaL
  have accountsOk := request_accounts19 fixed pool a program masterBytes mint tokenBytes deployment registry authority binding
    checkpointBytes destination profile release masterBump laneBump checkpointBump laneId tree laneRange
    (nz _ (by simp)) (nz _ (by simp)) outputOk programOk masterBytesOk checkpointBytesOk pdaL
  dsimp only [a] at masterSuccess checkpointSuccess laneSuccess
  dsimp only [a,WithdrawalValue19] at accountsOk
  simp [pair_forest.load_terminal_inputs_v1,Entry18,Slice.index_usize,Slice.len,core.slice.Slice.is_empty,
    splitOk,pair_forest.decode_terminal_request_box_v1,requestDecoded,
    masterSuccess,checkpointSuccess,laneSuccess,accountsOk,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    outputOk,WithdrawalValue19,inputs,master,checkpoint,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms load_relative22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawLoadFacts22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawLoadFacts22.lean`. SHA256 `2003b859d8cbe17998c07149eee8b8a027c75fdb496deec6eae315daf21bb764`. Receipt `BFIX22-load-facts-03`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawLoadFacts22.lean:17`: `def InvariantCanonicalGoal22`.
- `docs/research/future-version/lean/refine/AspisWithdrawLoadFacts22.lean:25`: `theorem invariant_fields22`.
- `docs/research/future-version/lean/refine/AspisWithdrawLoadFacts22.lean:38`: `theorem load_fields22`.

```lean
import AspisWithdrawDispatch22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- Plain successful-loop canonicality target. There is no account, key,
borrow, runtime or helper-success observation in this target. -/
def InvariantCanonicalGoal22 : Prop :=
  ∀ (bytes : Slice U8) (index : U64) (frontier : Frontier12) (failure : U8),
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop bytes index
      (Array.repeat 20#usize (Array.repeat 8#usize aspis_core.field.M31.ZERO)) 0#u8 0#usize =
        .ok (frontier,failure) → failure ≠ 1#u8 → failure ≠ 2#u8 → CanonicalNodes12 frontier

/-- Successful invariant decoding exposes the scalar lane domain and the
plain frontier result, rather than assuming a successful account helper. -/
theorem invariant_fields22 (target : InvariantCanonicalGoal22)
    (bytes : Slice U8) (master : solana_pubkey.Pubkey) (id bump : U8) (lane : Lane12)
    (success : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master id bump = .ok (.Ok lane)) :
    lane.lane_id = id ∧ CanonicalNodes12 lane.tree.frontier := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    refine ⟨rfl,?_⟩
    apply target <;> assumption

/-- Necessary field facts for the SAME accepted load. -/
theorem load_fields22 (target : InvariantCanonicalGoal22)
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    inputs.lane.lane_id = inputs.output_lane ∧
    CanonicalNodes12 inputs.lane.tree.frontier ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
      (match inputs.request.public with | .Withdrawal p => p.nullifier | .PrivateTransfer p => p.nullifier) =
      .ok (.Ok inputs.output_lane) := by
  have laneFacts : ∀ id lane,
      pair_forest.decode_terminal_lane_box_v1 pool (a 0).key id (a 2) = .ok (.Ok lane) →
      lane.lane_id = id ∧ CanonicalNodes12 lane.tree.frontier := by
    intro id lane observed
    unfold pair_forest.decode_terminal_lane_box_v1 at observed
    accepted_steps observed
    all_goals
      have same := core.result.Result.Ok.inj (Result.ok_injective observed)
      cases same
      rename_i inner
      unfold pair_forest.decode_lane_account_from_program_invariant_v1 at inner
      accepted_steps inner
      all_goals apply invariant_fields22 target; assumption
  unfold pair_forest.load_terminal_inputs_v1 at success
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  simp only [at0,at2,bind_ok] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    obtain ⟨lid,nodes⟩ := laneFacts _ _ (by assumption)
    refine ⟨lid,nodes,?_⟩
    have routed : ∃ n, aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok n ∧ aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 n =
          .ok (.Ok inputs.output_lane) := by
      rw [←same]
      refine ⟨_,by assumption,?_⟩
      eapply mapped_source_ok10 <;> assumption
    rw [←same] at routed
    obtain ⟨n,hn,ho⟩ := routed
    simp only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier] at hn
    have eq := Result.ok_injective hn
    rw [←eq] at ho
    exact ho

#print axioms InvariantCanonicalGoal22
#print axioms invariant_fields22
#print axioms load_fields22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawObservations22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawObservations22.lean`. SHA256 `3b8ebe76a22032d976e8419c3cbeba4ab7ad48ffcb28992d1ad5a7364beda9ff`. Receipt `BFIX22-observations-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawObservations22.lean:15`: `def FullImages22`.
- `docs/research/future-version/lean/refine/AspisWithdrawObservations22.lean:19`: `def ObsRegistry22`.
- `docs/research/future-version/lean/refine/AspisWithdrawObservations22.lean:31`: `def Obs22`.
- `docs/research/future-version/lean/refine/AspisWithdrawObservations22.lean:61`: `def VerifierConclusion22`.
- `docs/research/future-version/lean/refine/AspisWithdrawObservations22.lean:76`: `def AllocationConsistent22`.
- `docs/research/future-version/lean/refine/AspisWithdrawObservations22.lean:83`: `theorem allocation_consistent22`.

```lean
import AspisWithdrawRelativePrefix22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

def FullImages22 (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (images : Fin 17 → Slice U8) (i : Fin 17) : Slice U8 :=
  if i = 7 then Array.to_slice ri else if i = 8 then Array.to_slice ei else images i

def ObsRegistry22 (a : Fin 17 → solana_account_info.AccountInfo) (registryKey : solana_pubkey.Pubkey)
    (master profile release : Array U8 32#usize) (rb eb : U8)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) = .ok (Array.to_slice ri) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice ei) ∧
  solana_pubkey.Pubkey.find_program_address (RegistrySeeds21 master) registryKey = .ok ((a 7).key,rb) ∧
  solana_pubkey.Pubkey.find_program_address (EntrySeeds21 master profile release) registryKey = .ok ((a 8).key,eb)

/-- Finite primitive SDK/runtime observations. There is exactly one combined
clear/invoke/read result. Its program attribution is explicit. -/
def Obs22 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (images : Fin 17 → Slice U8) (profile release : Array U8 32#usize) (rb eb : U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (lamports : PoolCellLamports) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (markerImage : Array U8 208#usize) : Prop :=
  ObsPrepare21 pool token loader system nativeLoader a bytes inputs m c l (Page20 (bytes 2) inputs.lane)
    hints digest seed hash base rent (lamports (a 4).lamports) g r ∧
  ObsRegistry22 a registryKey (bytes 0) profile release rb eb ri ei g r ∧
  ObsVerifierClones22 a back ∧ ObsVerifierCall22 a dispatch verified.result_bytes ∧
  alloc.vec.Vec.into_boxed_slice alloc.alloc.Global (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) =
    .ok verified.authenticated.exact_bytes ∧
  ObsSigned21 token a (bytes 0) hints.vault_authority
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) back ∧
  ObsWrites21 a verified.next_lane_image (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) markerImage ∧
  (∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i))) ∧
  (∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = []))) ∧
  (∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok 1#usize ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize ∧
  solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()

/-- The actual call's source-determined instruction, reported setter and
registered verifier bytes are all exposed. The wrapper reads only once. -/
def VerifierConclusion22 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (reported : solana_pubkey.Pubkey)
    (returnedBytes : alloc.vec.Vec U8) (entry : EntryValue21) : Prop :=
  dispatch.selected_verifier = (a 9).key ∧
  solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok entry.verifier_program ∧
  reported = dispatch.selected_verifier ∧
  account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
    .ok (.Ok (some (reported,returnedBytes))) ∧
  (VerifierInstruction18 a dispatch).program_id = dispatch.selected_verifier ∧
  (VerifierInstruction18 a dispatch).data = dispatch.request_bytes ∧
  (VerifierInstruction18 a dispatch).accounts.val =
    [⟨(a 10).key,false,false⟩,⟨(a 0).key,false,false⟩,⟨(a 1).key,false,false⟩,
      ⟨(a 2).key,false,false⟩,⟨(a 7).key,false,false⟩,⟨(a 8).key,false,false⟩,⟨(a 16).key,false,false⟩]

/-- Independent supplements to the complete round-21 finite tables. -/
def AllocationConsistent22 (result : TerminalResult18) (nextImage : Array U8 768#usize)
    (resultImage : Array U8 792#usize) : Prop :=
  Functional13 [((⟨Array.to_slice resultImage⟩ : alloc.vec.Vec U8),Result.ok
    (VerifiedImage21 result nextImage resultImage).authenticated.exact_bytes)] ∧
  (VerifiedImage21 result nextImage resultImage).authenticated.exact_bytes =
    (⟨Array.to_slice resultImage⟩ : alloc.vec.Vec U8).deref

theorem allocation_consistent22 (result : TerminalResult18) (nextImage : Array U8 768#usize)
    (resultImage : Array U8 792#usize) : AllocationConsistent22 result nextImage resultImage :=
  return_allocation_consistent21 result nextImage resultImage

#print axioms allocation_consistent22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawPhysical22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean`. SHA256 `25d840bdba8b902096c795d492c20b52d8ed17849c321f70902474f4cb0aae3b`. Receipt `BFIX22-physical-04`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean:16`: `def EntryInstruction22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean:21`: `def EntryWorld22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean:25`: `theorem entry_at22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean:34`: `theorem entry_selected22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean:47`: `theorem entry_rows22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean:69`: `theorem metadata22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPhysical22.lean:87`: `theorem source_sites_unique22`.

```lean
import AspisWithdrawLoad22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
def EntryInstruction22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) : solana_instruction.Instruction :=
  ⟨pool,⟨Slice.from ((List.ofFn a).map (fun info =>
    (⟨info.key,info.is_signer,info.is_writable⟩ : solana_instruction.account_meta.AccountMeta))) (by simp; scalar_tac)⟩,⟨wire⟩⟩

def EntryWorld22 (a : Fin 17 → solana_account_info.AccountInfo) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) : PhysicalAccountState := fun key =>
  if h : ∃ i, (a i).key = key then InfoCopy10 cells lamports (a (Classical.choose h)) else rest key

theorem entry_at22 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (i : Fin 17) :
    EntryWorld22 a cells lamports rest (a i).key = InfoCopy10 cells lamports (a i) := by
  unfold EntryWorld22
  split
  next h => rw [unique (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

theorem entry_selected22 (a : Fin 17 → solana_account_info.AccountInfo)
    (i : Usize) (info : solana_account_info.AccountInfo)
    (member : Slice.index_usize (Entry18 a) i = .ok info) : ∃ j, info = a j := by
  have bound : i.val < 17 := by
    by_contra h
    have bad : ¬ i.val < (Entry18 a).val.length := by simpa [Entry18] using h
    simp [Slice.index_usize,bad] at member
  refine ⟨⟨i.val,bound⟩,?_⟩
  have selected : Slice.index_usize (Entry18 a) i = .ok (a ⟨i.val,bound⟩) := by
    simp only [Entry18,Slice.index_usize,Slice.getElem?_Usize_eq,Slice.from_val]
    rw [List.getElem?_eq_getElem (by simpa using bound),List.getElem_ofFn]
  exact (Result.ok_injective (selected.symm.trans member)).symm

theorem entry_rows22 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) (cells : PoolCellBytes)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (after : PhysicalAccountState) (body : Execution21) :
    let root := Execution21.call ix (Entry18 a) [] (EntryWorld22 a cells lamports rest) after true body
    AspisContracts.EntryData cells (Entry18 a) root ∧
    AspisContracts.EntryLamports lamports (Entry18 a) root ∧ AspisContracts.EntryOwner (Entry18 a) root := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    intro i info member
    obtain ⟨j,rfl⟩ := entry_selected22 a i info member
  · change cells (a j).data = (EntryWorld22 a cells lamports rest (a j).key).copied_data.deref
    rw [entry_at22 a unique cells lamports rest j]
    simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val]
  · change lamports (a j).lamports = (EntryWorld22 a cells lamports rest (a j).key).copied_lamports
    rw [entry_at22 a unique cells lamports rest j]
    rfl
  · change (EntryWorld22 a cells lamports rest (a j).key).copied_owner = (a j).owner
    rw [entry_at22 a unique cells lamports rest j]
    rfl

theorem metadata22 (a : Fin 17 → solana_account_info.AccountInfo) (images : Fin 17 → Slice U8)
    (handles : Function.Injective (fun i => (a i).data)) (lamports : PoolCellLamports)
    (lengths : ∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i)))
    (empty : ∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = [])))
    (balances : ∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports)) :
    ReadMetadata10 (Cells18 a images) lamports (Entry18 a) := by
  intro i info member
  obtain ⟨j,rfl⟩ := entry_selected22 a i info member
  rw [cells_at18 a images handles j]
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have same := Result.ok_injective (hn.symm.trans (lengths j))
    rw [same]; simp [Slice.len]
  · intro b hb; exact Result.ok_injective (hb.symm.trans (empty j))
  · intro n hn; exact Result.ok_injective (hn.symm.trans (balances j))

/-- Uniqueness of reached snapshots for one source execution, used only to
identify the once-only occurrence contracts with their actual arguments. -/
theorem source_sites_unique22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1)
    (i j : pair_forest.TerminalInputsV1) (h k : history.RootPageHeaderV1)
    (m n : nullifier.PlannedPairForestNullifierMarkerV1) (p q : vault.LegacyWithdrawalTransferPlanV1)
    (v w : pair_forest.TerminalVerifiedV1) (d e : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (x y : history.RootPageAppendOneV1)
    (one : SourceSites18 pool a wire slot rent runtime runtime i h m p v d x)
    (two : SourceSites18 pool a wire slot rent runtime runtime j k n q w e y) :
    i = j ∧ h = k ∧ m = n ∧ p = q ∧ v = w ∧ d = e ∧ x = y := by
  have ij := core.result.Result.Ok.inj (Result.ok_injective (one.1.symm.trans two.1))
  subst j
  have prepared := congrArg Prod.fst (Result.ok_injective (one.2.1.symm.trans two.2.1))
  have values := core.result.Result.Ok.inj prepared
  have hk := pair_forest.PairForestSpendPageV1.SamePage.inj (congrArg (fun t => t.1.page) values)
  subst k
  have mn : m = n := congrArg (fun t => t.2.1) values
  subst n
  have pq : p = q := Option.some.inj (congrArg (fun t => t.2.2.1) values)
  subst q
  have de := core.result.Result.Ok.inj (Result.ok_injective (one.2.2.2.1.symm.trans two.2.2.2.1))
  subst e
  have vw := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective
    (one.2.2.2.2.1.symm.trans two.2.2.2.2.1)))
  subst w
  have xy := Result.ok_injective (one.2.2.2.2.2.2.symm.trans two.2.2.2.2.2.2)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,xy⟩

#print axioms entry_at22
#print axioms entry_selected22
#print axioms entry_rows22
#print axioms metadata22
#print axioms source_sites_unique22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawPureValues22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawPureValues22.lean`. SHA256 `c63cb318b4fb5607eaec3f1b68cc58f20423358e7f792b8ce250ca5753324db0`. Receipt `BFIX22-pure-values-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawPureValues22.lean:17`: `def ClosedValues22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPureValues22.lean:21`: `def Closed22`.
- `docs/research/future-version/lean/refine/AspisWithdrawPureValues22.lean:24`: `theorem continuation_values_final22`.

```lean
import AspisWithdrawComplete22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- Only the five plain continuation computations consumed by the final
witness; the unused diagnostic invariant-loop target is excluded. -/
def ClosedValues22 : Prop :=
  WithdrawalResultValidationGoal22 ∧ NextLaneRowGoal18 ∧ AuthenticatedLaneEncodingGoal18 ∧
    ResultEncodingGoal18 ∧ TerminalResultCodecGoal18

def Closed22 : Prop :=
  ClosedLoad19 ∧ ClosedMarker21 ∧ RegistryImagesGoal21 ∧ ClosedValues22 ∧ WithdrawalWireTagGoal22

theorem continuation_values_final22 (fixed : Fixed10)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (closed : ClosedValues22)
    (master checkpoint lane deployment destination : Array U8 32#usize) (old : Lane12) (output : U8)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldMaster : old.master = master) (oldRange : old.lane_id.val < 8)
    (oldIndex : old.tree.next_leaf_index = 1#u64)
    (rootCanonical : CanonicalWords11 old.tree.root) (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output)) :
    ∃ (result : TerminalResult18) (next : Lane12) (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 master checkpoint lane deployment old output result)
        (WithdrawalValue19 master deployment destination)) result = .ok (.Ok ()) ∧
    pair_forest.next_pair_forest_lane_v1 old result = .ok (.Ok next) ∧
    pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice resultImage) = .ok (.Ok result) := by
  obtain ⟨empty,emptyOk,emptyCanonical⟩ := empty_roots_success
  have frontier := empty_frontier22 empty emptyCanonical 2#u64
  let result := ResultValue22 master lane output empty
  obtain ⟨valid,against⟩ := closed.1 candidateC master checkpoint lane deployment destination old output empty
    nonzero oldIndex rootCanonical nodes routed emptyOk emptyCanonical
  obtain ⟨next,nextOk,nextMaster,nextBump,nextId,nextIndex,nextRoot,nextFrontier⟩ :=
    closed.2.1 candidateC old result empty emptyOk (by rw [oldIndex]; decide)
      (by simp [result,ResultValue22,oldIndex]) frontier.2
  have nextNonzero : NonzeroBytes18 next.master := by rw [nextMaster,oldMaster]; exact nonzero _ (by simp)
  have nextRange : next.lane_id.val < 8 := by rw [nextId]; exact oldRange
  have nextBound : next.tree.next_leaf_index.val ≤ 1048576 := by rw [nextIndex]; change (2#u64).val ≤ 1048576; decide
  have nextCanonical : CanonicalWords11 next.tree.root := by rw [nextRoot]; exact zero_canonical11
  have nextNodes : CanonicalNodes12 next.tree.frontier := by rw [nextFrontier]; exact frontier.1
  obtain ⟨nextImage,nextEncoded⟩ := closed.2.2.1 next nextNonzero nextRange nextBound nextCanonical nextNodes
  obtain ⟨resultImage,resultEncoded⟩ := closed.2.2.2.1 result valid
  exact ⟨result,next,nextImage,resultImage,rfl,against,nextOk,nextEncoded,resultEncoded,
    closed.2.2.2.2 fixed.2.2.2.2.1 result resultImage resultEncoded⟩

#print axioms Closed22
#print axioms continuation_values_final22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawRelativePrefix22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawRelativePrefix22.lean`. SHA256 `6156d73930498426eb2fcca8d59fd64a7bc63df6259c8bf3f4170e2f79e78a10`. Receipt `BFIX22-prefix-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawRelativePrefix22.lean:17`: `def Raw22`.
- `docs/research/future-version/lean/refine/AspisWithdrawRelativePrefix22.lean:22`: `def Accounts22`.
- `docs/research/future-version/lean/refine/AspisWithdrawRelativePrefix22.lean:26`: `theorem raw_key22`.
- `docs/research/future-version/lean/refine/AspisWithdrawRelativePrefix22.lean:31`: `theorem raw_data22`.
- `docs/research/future-version/lean/refine/AspisWithdrawRelativePrefix22.lean:41`: `theorem relative_prefix22`.

```lean
import AspisWithdrawAntecedent22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- Registry and verifier-checkpoint ownership are fixed before selecting
observations. Every supplied key and opaque handle is retained. -/
def Raw22 (registryKey : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (i : Fin 17) : solana_account_info.AccountInfo :=
  if i = 7 ∨ i = 8 then {raw i with owner := registryKey}
  else if i = 16 then {raw i with owner := (raw 9).key} else raw i

def Accounts22 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) :=
  Accounts20 pool token loader system nativeLoader (Raw22 registryKey raw)

@[simp] theorem raw_key22 (registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) :
    (Raw22 registryKey raw i).key = (raw i).key := by
  unfold Raw22
  split <;> first | rfl | (split <;> rfl)
@[simp] theorem raw_data22 (registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (i : Fin 17) :
    (Raw22 registryKey raw i).data = (raw i).data := by
  unfold Raw22
  split <;> first | rfl | (split <;> rfl)

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Exposes every plain image precursor before Obs, retaining one request,
checkpoint, lane and stored-bump CREATE. Source stages then follow in order. -/
theorem relative_prefix22
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (fixed : Fixed10) (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw) i) = .ok (bytes i))
    (nonzero : ∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
      NonzeroBytes18 b) (nextZero : hints.next_page = 0#u8) :
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
      (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    inputs.lane.lane_id = inputs.output_lane ∧ inputs.lane.lane_id.val < 8 ∧
    CanonicalWords11 inputs.lane.tree.root ∧ CanonicalNodes12 inputs.lane.tree.frontier ∧
    (∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, Array.to_slice laneImage = LaneCounter10 headBytes tailBytes) ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok inputs.output_lane) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok requestImage) ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    (ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage
      (Page20 (bytes 2) inputs.lane) hints digest seed hash base rent balance g r →
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧ inputs.hints = hints ∧
      pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
        .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
          ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (Plan21 token a hints.vault_authority),none),runtime)) := by
  dsimp only
  let raw' := Raw22 registryKey raw
  let a := Accounts20 pool token loader system nativeLoader raw'
  have uniqueRaw : Function.Injective (fun i => (raw' i).key) := by simpa only [raw',raw_key22] using unique
  have systemRaw : (raw' 6).key = system := by simpa only [raw',raw_key22] using systemKey
  have tokenRaw : (raw' 15).key = token := by simpa only [raw',raw_key22] using tokenKey
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,load⟩ :=
    load_relative22 pool token loader system raw' (bytes 17) (bytes 0) (bytes 11) (bytes 15)
      deployment registry authority binding (bytes 1) (bytes 13) profile release masterBump checkpointBump laneBump hints fixed closedLoad nonzero
  have nz : ∀ b ∈ [bytes 0,deployment,profile,release], NonzeroBytes18 b := by
    intro b hb; apply nonzero b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto
  obtain ⟨markerImage,encoded⟩ := closedMarker.1 _ (marker_valid21 (bytes 0) deployment profile release nz)
  obtain ⟨seed,packed,ascii⟩ := closedMarker.2 digest
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,
    wireBytes,checkpointEncoded,encoded,packed,ascii,?_⟩
  intro obs
  obtain ⟨layoutObs,markerObs,tokenObs,systemId,nativeId,lamports,exempt⟩ := obs
  have oldObs : ObsLoad19 pool (Accounts19 pool token loader system raw') (bytes 17) (bytes 1)
      inputs masterImage checkpointImage laneImage g r := by
    simpa [ObsLoad19,ObsCheckpoint19,a,Accounts22,Accounts20,raw'] using layoutObs.1
  have loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) := by
    rw [corrected_load20]; exact load g r oldObs
  have fields := load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded
  have withdrawal : inputs.withdrawal = true := by simpa only [requestEq] using fields.2
  have page := page_boundary20 fixed pool a inputs.lane (bytes 2) hints.current_page (g 3) (r 3)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19]) indexOne canonical layoutObs.2.1
  have page' : pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true (some inputs.hints.current_page) =
      .ok (.Ok ⟨(a 2).key,0#u64,0#u64,2#u16⟩) := by rw [fields.1]; exact page
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using uniqueRaw
  have layout := layout_from_page20 fixed pool a inputs.lane inputs.hints _ uniqueA indexOne
    (by rw [fields.1]; exact nextZero) layoutObs.2.2 page'
  have layout' : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) := by simpa only [withdrawal] using layout
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have address := marker_address21 fixed pool (a 0).key (a 4).key (bytes 0) digest seed ZeroDigest11 hash
    (Array.to_slice seed) zero_canonical11 masterBytes packed markerObs.1
  have markerPlain := marker_plan21 fixed pool a _ markerImage seed (g 4) (r 4)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by intro eq; have bad := congrArg Fin.val (uniqueA eq); norm_num at bad) masterBytes encoded address markerObs.2.1 markerObs.2.2
  have markerValue : MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13)) =
      MarkerPlain21 (bytes 0) deployment profile release := by
    simp [MarkerValue20,MarkerPlain21,masterEq,checkpointEq,requestEq,CheckpointValue19,WithdrawalValue19,MasterValue12]
  have markerOk : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13))) =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) := by rw [markerValue]; exact markerPlain
  have planned := token_plan21 fixed pool token loader system nativeLoader raw' bytes deployment registry authority binding profile release
    masterBump hints base g r uniqueRaw tokenRaw returned tokenObs
  have planned' : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints = .ok (.Ok (some (Plan21 token a hints.vault_authority))) := by
    rw [fields.1,masterEq,requestEq]; exact planned
  have payer := payer_corrected20 fixed pool token loader system nativeLoader raw' systemRaw systemId nativeId
  have prepared := prepare_from_plan21 fixed pool a inputs _ _ markerImage seed _ rent runtime (bytes 0)
    (by rw [requestEq]) masterBytes layout' payer markerOk planned' (g 4) (r 4) balance
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    markerObs.2.1 markerObs.2.2 lamports exempt
  exact ⟨loaded,fields.1,prepared⟩

#print axioms raw_key22
#print axioms raw_data22
#print axioms relative_prefix22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawRelativeWitness22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawRelativeWitness22.lean`. SHA256 `d613dbd19a337f4ad11df3ba8444da87baf8b9aa08ce7b8d352267c3f2597847`. Receipt `BFIX22-joint-03`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawRelativeWitness22.lean:24`: `theorem relative_whole_and_consistent22`.

```lean
import AspisWithdrawPureValues22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment
/- Complete relative withdrawal witness. All keys and plain source outputs
are selected before Obs. Consistency is proved before Obs is assumed. -/
-- This declaration composes thirteen symbolic targets with seventeen-account
-- tables; it performs no concrete hash, tree or recurrence reduction.
set_option maxHeartbeats 400000 in
-- Resolve the normalized AccountInfo aliases transparently during composition.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem relative_whole_and_consistent22
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ closed : Closed22,
    (∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9],
      NonzeroBytes18 b) → hints.next_page = 0#u8 →
    ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
      (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistent21 pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key)) := by
  obtain ⟨registryKey,registryCtor,registryReturned⟩ := fixed.2.1.2 registry
  let a := Accounts22 pool token loader system nativeLoader registryKey raw
  obtain ⟨bytes,returned,_⟩ := select_key_table19 fixed.2.1 total (Key19 pool a)
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 ZeroKeyBytes20
  refine ⟨registryKey,bytes,zero,registryCtor,registryReturned,zeroCtor,returned,?_⟩
  intro closed nonzero nextZero
  have nz (b) (hb : b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9]) := nonzero b hb
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,laneMaster,indexOne,
    laneOutput,laneRange,canonical,nodes,counter,routed,requestEncoded,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,prepared⟩ :=
    relative_prefix22 pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release
      masterBump checkpointBump laneBump hints digest hash base rent runtime (lamports (a 4).lamports) g r
      fixed closed.1 closed.2.1 unique systemKey tokenKey returned
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto) nextZero
  obtain ⟨ri,ei,decodedR,decodedE⟩ := closed.2.2.1 fixed.2.2.2.2.1 (bytes 0) (bytes 9) authority binding profile release rb eb
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
  obtain ⟨result,next,nextImage,resultImage,nextIndex,against,nextOk,nextEncoded,resultEncoded,resultDecoded⟩ :=
    continuation_values_final22 fixed candidateC closed.2.2.2.1 (bytes 0) (bytes 1) (bytes 2) deployment (bytes 13)
      inputs.lane inputs.output_lane
      (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
      laneMaster laneRange indexOne canonical nodes routed
  have tagImage := closed.2.2.2.2 inputs.request (WithdrawalValue19 (bytes 0) deployment (bytes 13)) requestImage
    (by rw [requestEq]) requestEncoded
  have tag : wire.val[5]? = some (2#u8) := by
    rw [wireBytes]
    simpa only [List.getElem?_append,requestImage.length_eq,UScalar.ofNatCore_val_eq,
      show (5:Nat) < 320 from by decide,ite_true] using tagImage
  let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
  let dispatch := Dispatch22 a requestImage
  let verified := VerifiedImage21 result nextImage resultImage
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,Accounts22,corrected_key20,raw_key22] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,Accounts22,corrected_data20,raw_data22] using handles
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have consistent := obs_consistent21 fixed pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints
    profile release rb eb digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage
    uniqueA guards handlesA returned registryReturned zeroCtor master mint checkpoint laneMaster
    (by simp [images,FullImages22,PrefixImages21]) nextIndex
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,nextIndex,
    consistent,allocation_consistent22 result nextImage resultImage,?_⟩
  intro carried cloneRow obs
  have completed := complete_observed22 pool token loader system nativeLoader registryKey raw bytes deployment registry authority binding profile release
    masterBump checkpointBump rb eb hints background wire requestImage m c l inputs markerImage digest seed hash base rent runtime lamports rest
    g r back ri ei result next nextImage resultImage slot fixed unique handles different verifierPool verifierToken tokenKey registryCtor returned
    (by intro b hb; apply nonzero b; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢; tauto)
    requestEq masterEq checkpointEq counter requestEncoded tag decodedR decodedE against nextOk nextEncoded resultEncoded resultDecoded prepared
    carried cloneRow obs
  exact ⟨completed,obs.1.1.1.2.2.2.2.1.2.2.2⟩

#print axioms relative_whole_and_consistent22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawRoot22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawRoot22.lean`. SHA256 `3d46bd473afbf7810b76fa57a5cf36f4c2bf1f5311e6303d6c949efe7c30254b`. Receipt `BFIX22-root-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawRoot22.lean:17`: `def WitnessRoot22`.
- `docs/research/future-version/lean/refine/AspisWithdrawRoot22.lean:34`: `theorem signed_copy_row22`.
- `docs/research/future-version/lean/refine/AspisWithdrawRoot22.lean:59`: `theorem witness_sites22`.
- `docs/research/future-version/lean/refine/AspisWithdrawRoot22.lean:101`: `theorem witness_runtime22`.

```lean
import AspisWithdrawPhysical22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons
def WitnessRoot22 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1) : Execution21 :=
  let b := EntryWorld22 a cells lamports rest
  let c := TokenPost21 a b v d
  let w1 := Splice10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c
  let w2 := Splice10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1
  let w3 := Splice10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2
  let w4 := Splice10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3
  .call (EntryInstruction22 pool a wire) (Entry18 a) [] b w4 true
    (Body18 (VerifierInstruction18 a dispatch) plan.instruction a [(a 14).key]
      b b c w1 w2 w3 w4 (.atom b c))

/-- One signed copy, with the actual emitted function, selected indices and
constructed post. No source success or physical equality is assumed here. -/
theorem signed_copy_row22 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (ix : solana_instruction.Instruction) (seeds : Slice (Slice (Slice U8)))
    (b : PhysicalAccountState) (v d : account_write.AccountCopyV1)
    (sdk : account_write.invoke_signed_copy_two_v1 ix (Settlement18 a) seeds 0#usize 2#usize = .ok (.Ok (v,d))) :
    let c := TokenPost21 a b v d
    let child := Execution21.call ix (Settlement18 a) [(a 14).key] b c true (.atom b c)
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
      (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
      [child] 0 ix (Settlement18 a) seeds 0#usize 2#usize child := by
  dsimp only
  intro reached v' d' src dst observed srcAt dstAt
  have copies := core.result.Result.Ok.inj (Result.ok_injective (sdk.symm.trans observed))
  have vEq : v = v' := congrArg Prod.fst copies
  have dEq : d = d' := congrArg Prod.snd copies
  subst v'; subst d'
  have srcEq : src = a 12 := by simpa [Settlement18,Slice.index_usize] using (Result.ok_injective srcAt).symm
  have dstEq : dst = a 13 := by simpa [Settlement18,Slice.index_usize] using (Result.ok_injective dstAt).symm
  subst src; subst dst
  have different : (a 13).key ≠ (a 12).key := by intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  change v.copied_data.deref = (TokenPost21 a b v d (a 12).key).copied_data.deref ∧
    d.copied_data.deref = (TokenPost21 a b v d (a 13).key).copied_data.deref
  simp [TokenPost21,different]

/-- All once-only site rows on this actual successful source tuple. -/
theorem witness_sites22 (pool token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (rest : PhysicalAccountState) (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1) (master : Array U8 32#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (source : SourceSites18 pool a wire slot rent runtime runtime inputs header marker plan verified dispatch append)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (planEq : plan = Plan21 token a inputs.hints.vault_authority)
    (sdk : account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
      (SignedSeeds18 master plan.authority_bump) 0#usize 2#usize = .ok (.Ok (v,d)))
    (preV : vaultAmount1 (EntryWorld22 a cells lamports rest (a 12).key) = some 1)
    (preD : vaultAmount1 (EntryWorld22 a cells lamports rest (a 13).key) = some 0)
    (postV : vaultAmount1 v = some 0) (postD : vaultAmount1 d = some 1) :
    AtSuccessfulSites18 pool token a wire slot rent runtime runtime
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d) := by
  intro i h m p z ds ap sites
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := source_sites_unique22 pool a wire slot rent runtime
    inputs i header h marker m plan p verified z dispatch ds append ap source sites
  let b := EntryWorld22 a cells lamports rest
  let c := TokenPost21 a b v d
  refine ⟨b,b,c,_,_,_,_,.atom b c,EntryInstruction22 pool a wire,master,rfl,bytes,rfl,?_,?_,
    write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _⟩
  · dsimp only
    intro _ _ _; rfl
  · refine ⟨?_,signed_copy_row22 a unique _ _ b v d sdk,?_⟩
    · rw [planEq]
      exact withdrawal_token_frame21 token a inputs.hints.vault_authority b v d
    · intro _ _ key domain
      have distinct : (a 12).key ≠ (a 13).key := by intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
      have transfer : instructionOp3 (plan.instruction,[]) = some (.transfer (a 12).key (a 13).key 1) := by
        rw [planEq]
        exact AspisRefine.BorrowFix2.transfer_one_decodes2 token (a 12).key (a 11).key (a 13).key (a 14).key
      refine ⟨_,transfer,?_⟩
      apply transfer_one_observations10 token (a 12).key (a 13).key distinct b c preV preD
      · simp [c,TokenPost21,postV]
      · simp [c,TokenPost21,Ne.symm distinct,postD]
      · intro k kv kd; simp [c,TokenPost21,kv,kd]
      · exact domain

theorem witness_runtime22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1)
    (height : processor.runtime_stack_height_v1 = .ok 1#usize) :
    let root := WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d
    ReachedInvocation [root] 0 (EntryInstruction22 pool a wire) (Entry18 a) root ∧
    AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
      [root] 0 (EntryInstruction22 pool a wire) (Entry18 a) root 1#usize ∧ AllCallsSucceeded root := by
  dsimp only
  refine ⟨⟨rfl,[],_,_,true,_,rfl⟩,fun _ => height,?_⟩
  simp [WitnessRoot22,Body18,AllCallsSucceeded]

#print axioms signed_copy_row22
#print axioms witness_sites22
#print axioms witness_runtime22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawVerifierInvoke22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawVerifierInvoke22.lean`. SHA256 `6e5c6a85f6bc31c784e6d2ec9499091bd8b039ec5668fb931243626458b9647d`. Receipt `BFIX22-invoke-04`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawVerifierInvoke22.lean:17`: `def ObsVerifierCall22`.
- `docs/research/future-version/lean/refine/AspisWithdrawVerifierInvoke22.lean:24`: `def ObsVerifierClones22`.
- `docs/research/future-version/lean/refine/AspisWithdrawVerifierInvoke22.lean:31`: `theorem verifier_invoke22`.

```lean
import AspisWithdrawReturnAllocation21
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- The one clear/invoke/read observation is keyed by the exact instruction
and ordered infos. The reported setter is explicit, not inferred from success. -/
def ObsVerifierCall22 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (bytes : Array U8 792#usize) : Prop :=
  account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
    .ok (.Ok (some ((a 9).key,⟨Array.to_slice bytes⟩)))

/-- Each clone is a primitive S2 observation, including the complete back function. -/
def ObsVerifierClones22 (a : Fin 17 → solana_account_info.AccountInfo)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit) : Prop :=
  ∀ i ∈ ([10,0,1,2,7,8,16,9] : List (Fin 17)),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)

/-- The actual emitted invocation and its single returned value. The decoder
precursor is a plain computation; allocation and CPI are separate observations. -/
theorem verifier_invoke22 (fixed : Fixed10)
    (a : Fin 17 → solana_account_info.AccountInfo) (loader : solana_pubkey.Pubkey)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (result : TerminalResult18)
    (bytes : Array U8 792#usize) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (unique : Function.Injective (fun i => (a i).key))
    (selected : dispatch.selected_verifier = (a 9).key)
    (metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false)
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader)
    (decoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice bytes) = .ok (.Ok result))
    (clones : ObsVerifierClones22 a back) (call : ObsVerifierCall22 a dispatch bytes)
    (allocation : alloc.vec.Vec.into_boxed_slice alloc.alloc.Global
      (⟨Array.to_slice bytes⟩ : alloc.vec.Vec U8) = .ok (Array.to_slice bytes)) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
      .ok (.Ok ⟨result,Array.to_slice bytes⟩,()) := by
  have program := verifier_program21 fixed a loader metadata loaderId
  have trans := verifier_transport21 fixed a unique transport
  have distinct := checkpoint_distinct21 fixed a unique
  have metas := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metas
  have c10 := clones 10 (by simp)
  have c0 := clones 0 (by simp)
  have c1 := clones 1 (by simp)
  have c2 := clones 2 (by simp)
  have c7 := clones 7 (by simp)
  have c8 := clones 8 (by simp)
  have c16 := clones 16 (by simp)
  have c9 := clones 9 (by simp)
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold ObsVerifierCall22 VerifierInstruction18 VerifierInfos18 at call
  rw [selected] at call
  have width : aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES = .ok 792#usize := by
    unfold aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
    rw [AspisRefine.Parser.usize_mul_result 3#usize 32#usize 96#usize (by decide)]
    simp only [bind_ok]
    rw [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide),
      AspisRefine.Parser.usize_add_result 8#usize 680#usize 688#usize (by decide)]
    simp only [bind_ok]
    exact AspisRefine.Parser.usize_add_result 104#usize 688#usize 792#usize (by decide)
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  rw [selected,program]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [trans]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [distinct]
  simp only [Array.to_slice,Array.make_val] at call decoded allocation
  simp [Registry18,VerifierCheckpoint18,Slice.len,Slice.index_usize,metas.2,c10,c0,c1,c2,c7,c8,c16,c9,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1,
    call,selected,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,eqRow,
    Array.to_slice,Array.make_val,alloc.slice.Slice.into_vec,alloc.vec.Vec.len,alloc.vec.Vec.val,alloc.vec.Vec.deref,
    width,bytes.length_eq,
    decoded,allocation,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms verifier_invoke22
end AspisRefine.BorrowFix22
end
```

## AspisWithdrawVerify22.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawVerify22.lean`. SHA256 `c2edc76ff9a54023b1c33bc8544c20f9caba590d7564361d505ee1cd8f84e35c`. Receipt `BFIX22-verify-04`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawVerify22.lean:20`: `theorem verify_from_calls22`.
- `docs/research/future-version/lean/refine/AspisWithdrawVerify22.lean:79`: `theorem handler_from_stages22`.

```lean
import AspisWithdrawContinuationGoals22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
local notation "hostRuntime" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1

/-- Composition of local source precursors. The joint witness below proves
them from plain targets and primitive observations on its common tuple. -/
theorem verify_from_calls22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize)
    (dispatched : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch))
    (invoked : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
      .ok (.Ok ⟨result,Array.to_slice resultImage⟩,()))
    (validated : pair_forest.validate_authenticated_terminal_result_v1 (a 0).key (a 1).key (a 2).key
      inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result =
      .ok (.Ok resultImage)) :
    pair_forest.verify_terminal_v1 hostRuntime pool (Entry18 a) inputs
      (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () =
      .ok (.Ok (VerifiedImage21 result nextImage resultImage),()) := by
  have add7 : Usize.wrapping_add 7#usize 2#usize = 9#usize := by
    apply UScalar.eq_of_val_eq
    simp only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq]
    change 9 % UScalar.size .Usize = 9
    exact small_mod12 9 (by decide)
  have add16 : Usize.wrapping_add 16#usize 1#usize = 17#usize := by
    apply UScalar.eq_of_val_eq
    simp only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq]
    change 17 % UScalar.size .Usize = 17
    exact small_mod12 17 (by decide)
  have registrySlice : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) (Entry18 a)
      ⟨7#usize,9#usize⟩ = .ok (Registry18 a) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Entry18,Registry18,List.slice,Slice.eq_iff]
  have checkpointSlice : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) (Entry18 a)
      ⟨16#usize,17#usize⟩ = .ok (VerifierCheckpoint18 a) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Entry18,VerifierCheckpoint18,List.slice,Slice.eq_iff]
  have hostCall : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify
      () pool (a 0) (a 1) (a 2) inputs.master.verifier_policy (Registry18 a) (a 9) (a 10)
      (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok ⟨result,Array.to_slice resultImage⟩,()) := by
    simp only [pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify,
      pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1,dispatched,
      core.result.Result.Insts.CoreOpsTry.branch,invoked,bind_ok,uncurry_apply_pair]
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at1 : Slice.index_usize (Entry18 a) 1#usize = .ok (a 1) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at9 : Slice.index_usize (Entry18 a) 9#usize = .ok (a 9) := by simp [Entry18,Slice.index_usize]
  have at10 : Slice.index_usize (Entry18 a) 10#usize = .ok (a 10) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.verify_terminal_v1
  simp only [Layout18,add7,add16,lift,bind_ok,registrySlice,checkpointSlice,at0,at1,at2,at9,at10]
  simp [pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1,hostCall,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,validated,
    pair_forest.next_lane_image_box_v1,nextOk,nextEncoded,pair_forest.terminal_result_bytes_box_v1,
    resultEncoded,VerifiedImage21,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Exact final handler sequencing, including the Pool's own return-data set. -/
theorem handler_from_stages22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (inputs : pair_forest.TerminalInputsV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs))
    (prepared : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,marker,some plan,none),runtime))
    (checked : pair_forest.verify_terminal_v1 hostRuntime pool (Entry18 a) inputs
      (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () = .ok (.Ok verified,()))
    (settled : pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan) =
      .ok (.Ok (),runtime))
    (written : pair_forest.write_terminal_accounts_v1 (Entry18 a)
      (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()))
    (returnSet : solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()) :
    pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) wire slot rent runtime = .ok (.Ok (),runtime) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.process_pair_forest_terminal_v1 pair_forest.process_pair_forest_terminal_with_host_v1
  simp only [loaded,bind_ok,prepared,uncurry_apply_pair]
  rw [checked]
  simp only [bind_ok,uncurry_apply_pair,at0]
  simp only [Layout18] at written ⊢
  simp [settled,nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker,written,
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data,
    returnSet,lift,bind_tc_eq]

#print axioms verify_from_calls22
#print axioms handler_from_stages22
end AspisRefine.BorrowFix22
end
```
