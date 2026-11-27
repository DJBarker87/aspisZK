# Round 21 statements and hypotheses

Each complete source below includes every statement, explicit premise and proof. Locations refer to the source files; the index also distinguishes plain definitions from local refinements and relative witnesses. These are not complete Layer 1 theorems.

## AspisWithdrawJointTail21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawJointTail21.lean`. SHA256 `098ddff0895692f2aefcc9992d0a5f6740f89cf0101acda5e2d15c5ffd01b81e`. Receipt `BFIX21-joint-tail-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawJointTail21.lean:18`: `theorem relative_prepare_tail21`.

```lean
import AspisWithdrawRelativePrepare21
import AspisWithdrawTokenFrame21
import AspisWithdrawObsConsistent21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem relative_prepare_tail21
    (pool token loader system nativeLoader : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    let a := Accounts20 pool token loader system nativeLoader raw
    ∃ (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
      (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
      ∀ (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21),
      (∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
        NonzeroBytes18 b) → hints.next_page = 0#u8 →
      ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
        (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
        (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
      inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
      inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
      inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
      inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
        (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
      nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
      (∀ x ∈ seed.val, x.val < 128) ∧
      let page := Page20 (bytes 2) inputs.lane
      let images := PrefixImages21 background masterImage checkpointImage laneImage page token base bytes
      ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent balance g r ∧
      (ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage page
        hints digest seed hash base rent balance g r →
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧
        inputs.hints = hints ∧
        pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) ∧
        nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
          (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13))) =
          .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) ∧
        pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
          11#usize inputs.hints = .ok (.Ok (some (Plan21 token a hints.vault_authority))) ∧
        pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
            ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (Plan21 token a hints.vault_authority),none),runtime)) ∧
      (∀ (verified : pair_forest.TerminalVerifiedV1)
        (back : Fin 17 → solana_account_info.AccountInfo → Unit) (before : PhysicalAccountState),
        ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage page
          hints digest seed hash base rent balance g r →
        ObsSigned21 token a (bytes 0) hints.vault_authority
          (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
          (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) back →
        ObsWrites21 a verified.next_lane_image
          (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) markerImage →
        pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize
          (some (Plan21 token a hints.vault_authority)) = .ok (.Ok (),runtime) ∧
        pair_forest.write_terminal_accounts_v1 (Entry18 a)
          (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) inputs.lane verified markerImage none = .ok (.Ok ()) ∧
        (let after := TokenPost21 a before
          (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
          (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
         let child := Execution21.call (Plan21 token a hints.vault_authority).instruction (Settlement18 a) [(a 14).key]
           before after true (.atom before after)
         AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 (Plan21 token a hints.vault_authority).instruction (Settlement18 a) child)) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨bytes,zero,returned,witness⟩ := relative_prepare_and_consistent21 pool token loader system nativeLoader raw
    deployment registry authority binding profile release masterBump checkpointBump laneBump hints background g r digest hash base rent runtime balance
    fixed total unique systemKey tokenKey guards handles
  refine ⟨bytes,zero,returned,?_⟩
  intro closedLoad closedMarker nonzero nextZero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,encoded,packed,ascii,consistent,prepared⟩ :=
    witness closedLoad closedMarker nonzero nextZero
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,encoded,packed,ascii,consistent,prepared,?_⟩
  intro verified back before obsPrepare obsSigned obsWrites
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using unique
  have tokenKeyA : (a 15).key = token := by simpa only [a,corrected_key20] using tokenKey
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have c11 : solana_pubkey.Pubkey.new_from_array (bytes 11) = .ok (a 11).key := fixed.2.1.1 _ _ (returned 11)
  have c14 : solana_pubkey.Pubkey.new_from_array (bytes 14) = .ok (a 14).key := fixed.2.1.1 _ _ (returned 14)
  have c13 : solana_pubkey.Pubkey.new_from_array (bytes 13) = .ok (a 13).key := fixed.2.1.1 _ _ (returned 13)
  obtain ⟨obsLayout,obsMarker,obsToken,_,_,_,_⟩ := obsPrepare
  have tokenId := obsToken.2.2.2.2.2.2.2.2.2.2.1
  have settled := settle21 fixed token a hints.vault_authority uniqueA tokenKeyA base _ _
    (bytes 0) (bytes 11) (bytes 14) (bytes 13) back runtime masterBytes c11 c14 c13 tokenId rfl rfl obsSigned
  have loadObs := obsLayout.1
  have pageObs := obsLayout.2.1
  have wrote := writes21 a inputs.lane verified markerImage laneImage (Page20 (bytes 2) inputs.lane) g r
    loadObs.2.2.2.2.2.1 loadObs.2.2.2.2.2.2.1 pageObs.1 pageObs.2.1 obsMarker.2.1 obsMarker.2.2 obsWrites
  exact ⟨settled,wrote,withdrawal_token_frame21 token a hints.vault_authority before _ _⟩

#print axioms relative_prepare_tail21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawLateIndex21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawLateIndex21.lean`. SHA256 `af34a68682917cea9fb58b5fade5daec032d61a7c4208a2fbc5042130bf6562e`. Receipt `BFIX21-late-index-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawLateIndex21.lean:16`: `theorem late_requires_candidate21`.
- `docs/research/future-version/lean/refine/AspisWithdrawLateIndex21.lean:39`: `theorem candidate_two_sites_consistent21`.

```lean
import AspisWithdrawNextBoundary21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- The first C occurrence is already reached by the plain late-statement
encoder used during authenticated-result validation. The next-lane helper
later repeats these same argument values. -/
theorem late_requires_candidate21
    (statement : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
    (output out : Slice U8) (index : statement.live_snapshot.next_pair_index = 1#u64)
    (success : aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1
      statement output = .ok (.Ok (),out)) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 (some 2#u64)
      (some statement.candidate_afterstate.next_pair_index) = .ok true := by
  have add : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  unfold aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 at success
  simp only [index,add,lift,bind_ok,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,core.option.Option.Insts.CoreCmpPartialEqOption] at success
  accepted_steps success
  all_goals
    have comparison : (do
        let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
          (some 2#u64) (some statement.candidate_afterstate.next_pair_index)
        Result.ok (!b)) = .ok false := by assumption
    accepted_steps comparison
    all_goals first | assumption | simp_all [Bool.not_eq_false]

/-- The two C sites require identical results for identical arguments.
This finite check assumes no opaque equality observation and proves no
successful encoder or next-lane call. -/
theorem candidate_two_sites_consistent21 (next : U64) :
    Functional13 [(((some 2#u64 : Option U64),some next),Result.ok true),
      (((some 2#u64 : Option U64),some next),Result.ok true)] := by
  intro x y hx hy _
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx hy
  subst x; subst y; rfl

#print axioms late_requires_candidate21
#print axioms candidate_two_sites_consistent21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawMarkerAddress21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawMarkerAddress21.lean`. SHA256 `d4004d82239e2fcac44b2a3a3afd539004826f86b50df5a010fe427b7185c21a`. Receipt `BFIX21-marker-address-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawMarkerAddress21.lean:14`: `def MarkerHashInput21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerAddress21.lean:21`: `def ObsMarkerAddress21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerAddress21.lean:31`: `theorem marker_address21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerAddress21.lean:50`: `theorem marker_plan21`.

```lean
import AspisWithdrawPreparationFrontier20
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Exact three-part SHA input at this marker-address occurrence. -/
def MarkerHashInput21 (master nullifierBytes : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize
    [Array.to_slice nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN,
      Array.to_slice master,Array.to_slice nullifierBytes])

/-- Primitive observations at the marker-address site. Packing is deliberately
absent here: it is a plain emitted computation in Closed. -/
def ObsMarkerAddress21 (pool master marker : solana_pubkey.Pubkey)
    (masterBytes nullifierBytes digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (text : Str) : Prop :=
  solana_sha256_hasher.hashv (MarkerHashInput21 masterBytes nullifierBytes) = .ok hash ∧
  solana_hash.Hash.to_bytes hash = .ok digest ∧
  core.str.converts.from_utf8 (Array.to_slice seed) = .ok (.Ok text) ∧
  solana_pubkey.Pubkey.create_with_seed master text pool = .ok (.Ok marker)

/-- Composes SHA, the plain packing result, UTF8 and seeded address creation.
No successful Aspis address helper is an observation. -/
theorem marker_address21 (fixed : Fixed10) (pool master marker : solana_pubkey.Pubkey)
    (masterBytes digest seed : Array U8 32#usize) (value : Digest12)
    (hash : solana_hash.Hash) (text : Str)
    (canonical : CanonicalWords11 value)
    (bytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (packed : nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed)
    (obs : ObsMarkerAddress21 pool master marker masterBytes (digestEncoderBytes value) digest seed hash text) :
    nullifier.pool_v1_pair_forest_nullifier_marker_address pool master (digestEncoderBytes value) =
      .ok (.Ok (marker,seed)) := by
  have asref := fixed.2.2.2.2.2.2.2.2.1 master masterBytes bytes
  obtain ⟨sha,hashBytes,utf8,create⟩ := obs
  simp only [MarkerHashInput21] at sha
  simp [nullifier.pool_v1_pair_forest_nullifier_marker_address,decode_encoded2 value canonical,
    nullifier.pool_v1_pair_forest_marker_seed_v1,asref,sha,hashBytes,packed,
    nullifier.pool_v1_pair_forest_marker_seed_str_v1,utf8,create,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- The program-owned branch uses the same zero image for classification
and recheck; no source account is reread with a changed result. -/
theorem marker_plan21 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (value : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (image : Array U8 208#usize) (seed : Array U8 32#usize)
    (g : Guard14) (r : Release14)
    (owner : (a 4).owner = pool) (signer : (a 4).is_signer = false)
    (writable : (a 4).is_writable = true) (executable : (a 4).executable = false)
    (different : (a 4).key ≠ (a 0).key)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok value.pool)
    (encoded : aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker value = .ok (.Ok image))
    (address : nullifier.pool_v1_pair_forest_nullifier_marker_address pool (a 0).key
      (digestEncoderBytes value.nullifier) = .ok (.Ok ((a 4).key,seed)))
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize)))) :
    nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4) value =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,image⟩) := by
  have ctor := fixed.2.1.1 (a 0).key value.pool bytes
  have zero := marker_zero20 fixed pool (a 4) g r owner signer writable executable borrow read
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [nullifier.plan_pair_forest_nullifier_marker_consumption_v1,encoded,ctor,
    aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1.canonical_nullifier_encoding,
    digest_encoder_returns,address,zero,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,eqRow,different,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms marker_address21
#print axioms marker_plan21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawMarkerReady21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawMarkerReady21.lean`. SHA256 `72c365aa5e3f1a682ead31cc3cd230bf92d3653eaa9120b4f5b987d4163b9cd6`. Receipt `BFIX21-marker-ready-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawMarkerReady21.lean:17`: `theorem marker_ready21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerReady21.lean:43`: `theorem prepare_from_plan21`.

```lean
import AspisWithdrawMarkerValue21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The already allocated zero marker rechecks the same account and only
observes its lamports and Rent exemption. No allocation CPI is selected. -/
theorem marker_ready21 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (image : Array U8 208#usize)
    (seed : Array U8 32#usize) (masterSeeds : Slice (Slice U8))
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : U64) (g : Guard14) (r : Release14)
    (owner : (a 4).owner = pool) (signer : (a 4).is_signer = false)
    (writable : (a 4).is_writable = true) (executable : (a 4).executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize))))
    (balance : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 208#usize = .ok true) :
    processor.create_pair_forest_nullifier_marker_if_needed_v1 solana runtime pool (a 0) masterSeeds
      (a 4) (a 5) (a 6) ⟨.PopulateProgramOwnedZeroed,seed,image⟩ rent =
      .ok (.Ok (⟨.PopulateProgramOwnedZeroed,seed,image⟩,none),runtime) := by
  have zero := marker_zero20 fixed pool (a 4) g r owner signer writable executable borrow read
  simp [processor.create_pair_forest_nullifier_marker_if_needed_v1,
    nullifier.PlannedPairForestNullifierMarkerV1.impl.preparation,
    nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
    nullifier.NullifierMarkerPreparationV1.read_discriminant,
    nullifier.recheck_pair_forest_nullifier_marker_v1,zero,
    core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    balance,exempt,aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- Source-order prepare adapter. Its local stage premises are discharged
by the relative joint witness; they are excluded from Closed and Obs. -/
theorem prepare_from_plan21 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : WithdrawalPublic18) (header : history.RootPageHeaderV1)
    (image : Array U8 208#usize) (seed : Array U8 32#usize)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (masterBytes : Array U8 32#usize)
    (request : inputs.request.public = .Withdrawal pub)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (layout : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
      .ok (.Ok (Layout18 header)))
    (payer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (marker : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 masterBytes inputs pub) = .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,image⟩))
    (planned : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints = .ok (.Ok (some plan)))
    (g : Guard14) (r : Release14) (lamports : U64)
    (owner : (a 4).owner = pool) (signer : (a 4).is_signer = false)
    (writable : (a 4).is_writable = true) (executable : (a 4).executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize))))
    (balance : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 208#usize = .ok true) :
    pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,⟨.PopulateProgramOwnedZeroed,seed,image⟩,some plan,none),runtime) := by
  have ready := marker_ready21 fixed pool a image seed
    (MasterSeeds12 inputs.master.identity.asset_mint inputs.master.bump) rent runtime lamports g r
    owner signer writable executable borrow read balance exempt
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  have at5 : Slice.index_usize (Entry18 a) 5#usize = .ok (a 5) := by simp [Entry18,Slice.index_usize]
  have at6 : Slice.index_usize (Entry18 a) 6#usize = .ok (a 6) := by simp [Entry18,Slice.index_usize]
  simp only [MasterSeeds12] at ready
  simp only [MarkerValue20] at marker
  simp [pair_forest.prepare_terminal_marker_v1,at0,layout,Layout18,at4,at5,at6,payer,request,bytes,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    marker,planned,ready,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms marker_ready21
#print axioms prepare_from_plan21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawMarkerValue21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawMarkerValue21.lean`. SHA256 `29d292ab869da6cfc702a1cfa0e4f369023b0f45d85ff17178a36b9df642baaa`. Receipt `BFIX21-marker-value-04`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawMarkerValue21.lean:13`: `def MarkerPlain21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerValue21.lean:18`: `theorem marker_valid21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerValue21.lean:35`: `def ClosedMarker21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerValue21.lean:37`: `def ObsMarker21`.
- `docs/research/future-version/lean/refine/AspisWithdrawMarkerValue21.lean:46`: `theorem marker_relative21`.

```lean
import AspisWithdrawMarkerAddress21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def MarkerPlain21 (master deployment profile release : Array U8 32#usize) :
    aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1 :=
  ⟨.Withdrawal,master,deployment,ZeroDigest11,1#u64,ZeroDigest11,profile,release⟩

/-- Four required bindings and two zero canonical digests; no SHA computation. -/
theorem marker_valid21 (master deployment profile release : Array U8 32#usize)
    (nonzero : ∀ b ∈ [master,deployment,profile,release], NonzeroBytes18 b) :
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker
      (MarkerPlain21 master deployment profile release) = .ok (.Ok ()) := by
  obtain ⟨cap,capOk,capVal⟩ := AspisRefine.PoolHash1.spec_result capacity3
  have capEq : cap = 1048576#u64 := by apply UScalar.eq_of_val_eq; exact capVal
  rw [capEq] at capOk
  have nz (b) (mem : b ∈ [master,deployment,profile,release]) := nonzero b mem
  simp only [aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker,MarkerPlain21,
    nonzero_compare3 master (nz master (by simp)),nonzero_compare3 deployment (nz deployment (by simp)),
    nonzero_compare3 profile (nz profile (by simp)),nonzero_compare3 release (nz release (by simp)),
    capOk,bind_ok,Bool.false_eq_true,ite_false]
  simp [aspis_statement.pool_v1.nullifier_marker.digest_is_canonical,ZeroDigest11,
    aspis_core.field.P,Array.index_usize,Array.repeat,lift,bind_tc_eq]

/-- Marker encoding and seed packing remain precisely named plain targets.
They have no AccountInfo, borrow or runtime input. -/
def ClosedMarker21 : Prop := MarkerEncodingGoal18 ∧ MarkerPackGoal18

def ObsMarker21 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (masterBytes digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (text : Str)
    (g : Guard14) (r : Release14) : Prop :=
  ObsMarkerAddress21 pool (a 0).key (a 4).key masterBytes (digestEncoderBytes ZeroDigest11) digest seed hash text ∧
  solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize)))

/-- Positive composition on the same corrected accounts, including the
actual address planner, classifier and encoded image. -/
theorem marker_relative21 (fixed : Fixed10) (closed : ClosedMarker21)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (master deployment profile release digest : Array U8 32#usize)
    (hash : solana_hash.Hash) (text : Str) (g : Guard14) (r : Release14)
    (unique : Function.Injective (fun i => (raw i).key))
    (nonzero : ∀ b ∈ [master,deployment,profile,release], NonzeroBytes18 b) :
    let a := Accounts20 pool token loader system nativeLoader raw
    ∃ (image : Array U8 208#usize) (seed : Array U8 32#usize),
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
        (MarkerPlain21 master deployment profile release) = .ok (.Ok image) ∧
      nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
      (∀ x ∈ seed.val, x.val < 128) ∧
      (solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master →
        ObsMarker21 pool a master digest seed hash text g r →
        nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
          (MarkerPlain21 master deployment profile release) =
          .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,image⟩)) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨image,encoded⟩ := closed.1 _ (marker_valid21 master deployment profile release nonzero)
  obtain ⟨seed,packed,ascii⟩ := closed.2 digest
  refine ⟨image,seed,encoded,packed,ascii,?_⟩
  intro bytes obs
  have address := marker_address21 fixed pool (a 0).key (a 4).key master digest seed ZeroDigest11 hash text
    zero_canonical11 bytes packed obs.1
  exact marker_plan21 fixed pool a _ image seed g r
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by intro equal; have bad := unique equal; have impossible := congrArg Fin.val bad; norm_num at impossible)
    bytes encoded address obs.2.1 obs.2.2

#print axioms marker_valid21
#print axioms marker_relative21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawNextBoundary21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawNextBoundary21.lean`. SHA256 `8627c74b8b5ad4f375852480c5dbf6f4519ae67ab7c6b82da770baa0ed31ff66`. Receipt `BFIX21-next-boundary-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawNextBoundary21.lean:15`: `def CandidateCAt21`.
- `docs/research/future-version/lean/refine/AspisWithdrawNextBoundary21.lean:21`: `theorem next_requires_candidate21`.
- `docs/research/future-version/lean/refine/AspisWithdrawNextBoundary21.lean:42`: `theorem candidate_instance21`.
- `docs/research/future-version/lean/refine/AspisWithdrawNextBoundary21.lean:51`: `def VerifierContinuationBoundary21`.

```lean
import AspisWithdrawRelativePrepare21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Exact additional row instance reached by the next-lane continuation.
Candidate C remains separate from the adopted rows and from Closed. -/
def CandidateCAt21 (result : TerminalResult18) : Prop :=
  core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
    (some 2#u64) (some result.verified_afterstate.next_pair_index) = .ok true

/-- Success of the actual next-lane helper forces the displayed primitive
Option comparison. No success is inferred from an opaque declaration. -/
theorem next_requires_candidate21 (lane next : Lane12) (result : TerminalResult18)
    (index : lane.tree.next_leaf_index = 1#u64)
    (success : pair_forest.next_pair_forest_lane_v1 lane result = .ok (.Ok next)) :
    CandidateCAt21 result := by
  have add : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  unfold pair_forest.next_pair_forest_lane_v1 at success
  simp only [index,add,lift,bind_ok,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,core.option.Option.Insts.CoreCmpPartialEqOption] at success
  unfold CandidateCAt21
  accepted_steps success
  all_goals
    have comparison : (do
        let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
          (some 2#u64) (some result.verified_afterstate.next_pair_index)
        Result.ok (!b)) = .ok false := by assumption
    accepted_steps comparison
    all_goals first | assumption | simp_all [Bool.not_eq_false]

/-- The adopted-row inventory cannot silently supply C: applying the
separately proposed row gives its exact occurrence, conditional on the
plain expected next index. This theorem does not assert adoption. -/
theorem candidate_instance21 (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (result : TerminalResult18) (index : result.verified_afterstate.next_pair_index = 2#u64) :
    CandidateCAt21 result := by
  unfold CandidateCAt21
  rw [index,row]
  rfl

/-- The exact remaining positive continuation, excluded from Closed and Obs.
It names every source member still needed after the common preparation. -/
def VerifierContinuationBoundary21 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64) : Prop :=
  ∃ (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1),
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
      inputs.request slot = .ok (.Ok dispatch) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () = .ok (.Ok verified,())

#print axioms next_requires_candidate21
#print axioms candidate_instance21
#print axioms VerifierContinuationBoundary21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawObsConsistent21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawObsConsistent21.lean`. SHA256 `e6b712a834fb0c08c4aad5f754dfc5ade6e9c8ecfb37fc1b59a7f03ffd75bc9d`. Receipt `BFIX21-obs-consistent-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawObsConsistent21.lean:13`: `def ExtendedKey21`.
- `docs/research/future-version/lean/refine/AspisWithdrawObsConsistent21.lean:17`: `def ExtendedBytes21`.
- `docs/research/future-version/lean/refine/AspisWithdrawObsConsistent21.lean:24`: `def ObsConsistent21`.
- `docs/research/future-version/lean/refine/AspisWithdrawObsConsistent21.lean:45`: `theorem obs_consistent21`.

```lean
import AspisWithdrawTailConsistency21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ExtendedKey21 (pool registryKey : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (i : Fin 19) : solana_pubkey.Pubkey :=
  if h : i.val < 18 then Key19 pool a ⟨i.val,h⟩ else registryKey

def ExtendedBytes21 (bytes : Fin 18 → Array U8 32#usize) (registryBytes : Array U8 32#usize)
    (i : Fin 19) : Array U8 32#usize :=
  if h : i.val < 18 then bytes ⟨i.val,h⟩ else registryBytes

/-- Complete finite tables for the proposed full observation set. This
asserts functionality and the displayed cross-call laws, not source reachability.
The C comparison's answer is checked as well as repeated-site agreement. -/
def ObsConsistent21 (pool token loader system nativeLoader zero registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (registryBytes : Array U8 32#usize) (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1) (markerImage : Array U8 208#usize) : Prop :=
  ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent
    (lamports (a 4).lamports) g r ∧
  ObsTailConsistent21 pool registryKey a bytes images inputs hints profile release rb eb g r back lamports dispatch verified v d token markerImage ∧
  Functional13 (Assignments14 (List.finRange 19) (ExtendedKey21 pool registryKey a)
    (fun i => Result.ok (ExtendedBytes21 bytes registryBytes i))) ∧
  Functional13 (Assignments14 (List.finRange 19) (ExtendedBytes21 bytes registryBytes)
    (fun i => Result.ok (ExtendedKey21 pool registryKey a i)) ++ [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 (List.finRange 19) (ExtendedKey21 pool registryKey a)
    (fun i => Result.ok (Array.to_slice (ExtendedBytes21 bytes registryBytes i)))) ∧
  (∀ i, ExtendedBytes21 bytes registryBytes i = ZeroKeyBytes20 → ExtendedKey21 pool registryKey a i = zero) ∧
  (decide ((images 14).val = []) = true) ∧
  (decide ((some 2#u64 : Option U64) = some verified.authenticated.value.verified_afterstate.next_pair_index) = true)

theorem obs_consistent21 (fixed : Fixed10)
    (pool token loader system nativeLoader zero registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (registryBytes : Array U8 32#usize) (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash) (rent : solana_rent.Rent)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1) (markerImage : Array U8 208#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (registryReturned : solana_pubkey.Pubkey.to_bytes registryKey = .ok registryBytes)
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0)
    (emptyAuthority : (images 14).val = [])
    (nextIndex : verified.authenticated.value.verified_afterstate.next_pair_index = 2#u64) :
    ObsConsistent21 pool token loader system nativeLoader zero registryKey a bytes registryBytes images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified v d markerImage := by
  have allReturned : ∀ i, solana_pubkey.Pubkey.to_bytes (ExtendedKey21 pool registryKey a i) =
      .ok (ExtendedBytes21 bytes registryBytes i) := by
    intro i
    unfold ExtendedKey21 ExtendedBytes21
    split
    · exact returned _
    · exact registryReturned
  obtain ⟨zero',ctor,zeroReturned⟩ := fixed.2.1.2 ZeroKeyBytes20
  have same : zero' = zero := Result.ok_injective (ctor.symm.trans zeroCtor)
  subst zero'
  have byteSame : ∀ i j, ExtendedKey21 pool registryKey a i = ExtendedKey21 pool registryKey a j →
      ExtendedBytes21 bytes registryBytes i = ExtendedBytes21 bytes registryBytes j := by
    intro i j equal
    exact Result.ok_injective ((allReturned i).symm.trans (equal ▸ allReturned j))
  have keySame : ∀ i j, ExtendedBytes21 bytes registryBytes i = ExtendedBytes21 bytes registryBytes j →
      ExtendedKey21 pool registryKey a i = ExtendedKey21 pool registryKey a j := by
    intro i j equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact allReturned j)
  have zeroSame : ∀ i, ExtendedBytes21 bytes registryBytes i = ZeroKeyBytes20 →
      ExtendedKey21 pool registryKey a i = zero := by
    intro i equal
    exact key_bytes_injective14 fixed.2.1 _ _ _ (allReturned i) (by rw [equal]; exact zeroReturned)
  refine ⟨prefix_consistent21 fixed pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent
      (lamports (a 4).lamports) g r unique guards handles returned zeroCtor master mint checkpoint lane,
    tail_consistent21 pool registryKey a bytes images inputs hints profile release rb eb g r back lamports dispatch verified v d token markerImage
      unique guards handles,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),
    zeroSame,by simp [emptyAuthority],by simp [nextIndex]⟩
  intro x y hx hy equal
  simp only [List.mem_append,List.mem_singleton] at hx hy
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg Result.ok (keySame i j equal)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact congrArg Result.ok (zeroSame i equal)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg Result.ok (zeroSame j equal.symm).symm
  · rfl

#print axioms obs_consistent21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawPrefixConsistency21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean`. SHA256 `050b7d6e8f36a861c711b9c614dabad5df28b18b42e2516b09180c04fd3df92e`. Receipt `BFIX21-prefix-consistency-03`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean:14`: `def PrefixImages21`.
- `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean:25`: `def PrefixReadSites21`.
- `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean:27`: `def PrefixCreateSeeds21`.
- `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean:33`: `def PrefixCreateRole21`.
- `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean:35`: `theorem prefix_create_injective21`.
- `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean:49`: `def ObsPrefixConsistent21`.
- `docs/research/future-version/lean/refine/AspisWithdrawPrefixConsistency21.lean:86`: `theorem prefix_consistent21`.

```lean
import AspisWithdrawTokenPlan21
import AspisWithdrawMarkerReady21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def PrefixImages21 (background : Fin 17 → Slice U8) (m : Array U8 384#usize)
    (c : Array U8 192#usize) (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 18 → Array U8 32#usize) (i : Fin 17) : Slice U8 :=
  if i = 4 then Array.to_slice (zeroBytes3 208#usize)
  else if i = 11 then Array.to_slice MintImage14
  else if i = 12 then (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8).copied_data.deref
  else if i = 13 then (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 0#u8).copied_data.deref
  else if i = 14 then Slice.from [] (by simp)
  else LayoutImages20 background m c l p i

def PrefixReadSites21 : List (Fin 17) := [0,1,2,2,3,4,11,12,13,4]

def PrefixCreateSeeds21 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (i : Fin 6) : Slice (Slice U8) :=
  if h : i.val < 4 then LayoutCreateSeeds20 inputs (bytes 2) hints.current_page ⟨i.val,h⟩
  else if i = 4 then VaultSeeds18 (bytes 0) hints.vault_token_account
  else AuthoritySeeds18 (bytes 0) hints.vault_authority

def PrefixCreateRole21 (i : Fin 6) : Fin 17 := if i.val < 4 then ⟨i.val,by omega⟩ else if i = 4 then 12 else 14

theorem prefix_create_injective21 (inputs : pair_forest.TerminalInputsV1)
    (bytes : Fin 18 → Array U8 32#usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) :
    Function.Injective (PrefixCreateSeeds21 inputs bytes hints) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [PrefixCreateSeeds21,LayoutCreateSeeds20,LoadCreateSeeds19,
    MasterSeeds12,CheckpointSeeds19,LaneSeeds13,PageSeeds20,VaultSeeds18,AuthoritySeeds18,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice,Array.make_val] at heads

/-- Finite load/layout/marker/Token-plan check. The UTF8 result is literally
the same byte slice; the FIND's implied CREATE is the authority entry. -/
def ObsPrefixConsistent21 (pool token loader system nativeLoader zero : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (rent : solana_rent.Rent) (lamports : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  ObsLayoutConsistent20 pool a bytes zero images inputs hints.current_page g r ∧
  Functional13 (Assignments14 PrefixReadSites21 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 PrefixReadSites21 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 PrefixReadSites21 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 (List.finRange 18) (Key19 pool a) (fun i => Result.ok (bytes i))) ∧
  Functional13 (Assignments14 (List.finRange 18) bytes (fun i => Result.ok (Key19 pool a i)) ++
    [(ZeroKeyBytes20,Result.ok zero)]) ∧
  Functional13 (Assignments14 [0,0,2,0,0] (Key19 pool a) (fun i => Result.ok (Array.to_slice (bytes i)))) ∧
  Functional13 (Assignments14 ([0,1,2,2,3,4,5] : List (Fin 6))
    (fun i => (PrefixCreateSeeds21 inputs bytes hints i,pool))
    (fun i => Result.ok (core.result.Result.Ok (a (PrefixCreateRole21 i)).key :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  Functional13 [((VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0),pool),
    Result.ok ((a 14).key,hints.vault_authority))] ∧
  (PrefixCreateSeeds21 inputs bytes hints 5).val =
    (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)).val ++
      [Array.to_slice (Array.make 1#usize [hints.vault_authority])] ∧
  PrefixCreateRole21 5 = 14 ∧
  Functional13 [(MarkerHashInput21 (bytes 0) (digestEncoderBytes ZeroDigest11),Result.ok hash)] ∧
  Functional13 [(hash,Result.ok digest)] ∧
  Functional13 [(Array.to_slice seed,Result.ok (core.result.Result.Ok (Array.to_slice seed : Str) :
    core.result.Result Str core.str.error.Utf8Error))] ∧
  Functional13 [(((a 0).key,(Array.to_slice seed : Str),pool),
    Result.ok (core.result.Result.Ok (a 4).key : core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))] ∧
  Functional13 [((rent,lamports,208#usize),Result.ok true)] ∧
  Functional13 [(a 14,Result.ok true)] ∧ Functional13 [(a 4,Result.ok lamports)] ∧
  Functional13 [((),Result.ok token)] ∧ Functional13 [((),Result.ok loader)] ∧
  Functional13 [((),Result.ok system),((),Result.ok system)] ∧ Functional13 [((),Result.ok nativeLoader)]

theorem prefix_consistent21 (fixed : Fixed10)
    (pool token loader system nativeLoader zero : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (rent : solana_rent.Rent) (lamports : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data))
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i))
    (zeroCtor : solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero)
    (master : inputs.master.identity.pool = bytes 0) (mint : inputs.master.identity.asset_mint = bytes 11)
    (checkpoint : inputs.checkpoint.master = bytes 0) (lane : inputs.lane.master = bytes 0) :
    ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent lamports g r := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  have old := layout_observations_consistent20 pool a bytes zero images inputs hints.current_page g r
    fixed.2.1 returned zeroCtor unique guards handles master mint checkpoint lane
  have byteSame : ∀ i j, Key19 pool a i = Key19 pool a j → bytes i = bytes j := by
    intro i j equal
    exact Result.ok_injective ((returned i).symm.trans (equal ▸ returned j))
  have keySame : ∀ i j, bytes i = bytes j → Key19 pool a i = Key19 pool a j := old.2.2.2.2.2.2.2.1
  have zeroSame : ∀ i, bytes i = ZeroKeyBytes20 → Key19 pool a i = zero := old.2.2.2.2.2.2.2.2.1
  refine ⟨old,assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg Result.ok (byteSame i j h)),?_,
    assignments_of_implication14 _ _ _ (fun i j h => congrArg (fun b => Result.ok (Array.to_slice b)) (byteSame i j h)),
    assignments_functional14 _ _ _ ?_,functional_singleton14 _ _,?_,rfl,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,?_,functional_singleton14 _ _⟩
  · intro x y hx hy equal
    simp only [List.mem_append,List.mem_singleton] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact congrArg Result.ok (keySame i j equal)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact congrArg Result.ok (zeroSame i equal)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact congrArg Result.ok (zeroSame j equal.symm).symm
    · rfl
  · intro i j equal
    exact prefix_create_injective21 inputs bytes hints (congrArg Prod.fst equal)
  · simp [PrefixCreateSeeds21,AuthoritySeeds18,VaultSeeds14,Array.to_slice,Array.make_val]
  · intro x y hx hy _
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,or_self] at hx hy
    subst x; subst y; rfl

#print axioms prefix_create_injective21
#print axioms prefix_consistent21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawRegistry21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean`. SHA256 `25620f55d606c80a3264bc2d478d8c12471668c0da0475212785be05120b7c4e`. Receipt `BFIX21-registry-04`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:13`: `abbrev RegistryValue21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:14`: `abbrev EntryValue21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:16`: `def Registry21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:18`: `def RegistryEntry21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:23`: `def RegistryImagesGoal21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:33`: `def RegistrySeeds21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:35`: `def EntrySeeds21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:39`: `def AuthSelection21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRegistry21.lean:45`: `theorem registry_auth21`.

```lean
import AspisWithdrawRelativePrepare21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

abbrev RegistryValue21 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryV1
abbrev EntryValue21 := aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV1

def Registry21 (master authority binding : Array U8 32#usize) (bump : U8) : RegistryValue21 :=
  ⟨0#u8,bump,master,authority,binding,0#u64,0#u64⟩
def RegistryEntry21 (master verifier profile release binding : Array U8 32#usize) (bump : U8) : EntryValue21 :=
  ⟨.Active,1#u8,bump,master,verifier,profile,release,0#u64,core.num.U64.MAX,binding⟩

/-- Plain byte-codec target, explicitly under the adopted byte-comparison
row. It has no AccountInfo, borrow, runtime or helper-success input. -/
def RegistryImagesGoal21 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (master verifier authority binding profile release : Array U8 32#usize) (rb eb : U8),
    (∀ b ∈ [master,verifier,authority,binding,profile,release], NonzeroBytes18 b) →
    ∃ (ri : Array U8 128#usize) (ei : Array U8 192#usize),
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
        .ok (.Ok (Registry21 master authority binding rb)) ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
        .ok (.Ok (RegistryEntry21 master verifier profile release binding eb))

def RegistrySeeds21 (master : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 2#usize [AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,Array.to_slice master])
def EntrySeeds21 (master profile release : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,
    Array.to_slice master,Array.to_slice profile,Array.to_slice release])

def AuthSelection21 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (master verifier profile release : Array U8 32#usize) (slot : U64) : AspisX2.registry.AuthenticatedVerifierSelectionV1 :=
  ⟨policy,master,verifier,profile,release,1#u8,0#u64,none,slot⟩

/-- Registry authentication from two decoded plain images and primitive
reads/derivations. No successful registry helper is an observation. -/
theorem registry_auth21 (fixed : Fixed10)
    (a : Fin 17 → solana_account_info.AccountInfo) (registryKey : solana_pubkey.Pubkey)
    (master verifier registryBytes authority binding profile release : Array U8 32#usize)
    (rb eb : U8) (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (slot : U64) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (nonzero : ∀ b ∈ [registryBytes,authority,binding], NonzeroBytes18 b)
    (readonly : (a 7).owner = registryKey ∧ (a 8).owner = registryKey ∧
      (a 7).is_signer = false ∧ (a 8).is_signer = false ∧
      (a 7).is_writable = false ∧ (a 8).is_writable = false ∧
      (a 7).executable = false ∧ (a 8).executable = false)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (registryCtor : solana_pubkey.Pubkey.new_from_array registryBytes = .ok registryKey)
    (decodedR : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (Registry21 master authority binding rb)))
    (decodedE : aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 master verifier profile release binding eb)))
    (br : solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7))
    (rr : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) = .ok (Array.to_slice ri))
    (be : solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8))
    (re : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice ei))
    (findR : solana_pubkey.Pubkey.find_program_address (RegistrySeeds21 master) registryKey = .ok ((a 7).key,rb))
    (findE : solana_pubkey.Pubkey.find_program_address (EntrySeeds21 master profile release) registryKey = .ok ((a 8).key,eb)) :
    AspisX2.registry.authenticate_verifier_selection_v1 (a 0).key (policy3 registryBytes authority binding)
      (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelection21 (policy3 registryBytes authority binding) master verifier profile release slot)) := by
  have policy := policy_valid3 registryBytes authority binding
    (nonzero _ (by simp)) (nonzero _ (by simp)) (nonzero _ (by simp))
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  have addressR : AspisX2.registry.pool_v1_verifier_registry_address registryKey (a 0).key = .ok ((a 7).key,rb) := by
    simpa only [AspisX2.registry.pool_v1_verifier_registry_address,asref,RegistrySeeds21,lift,bind_ok] using findR
  have addressE : AspisX2.registry.pool_v1_verifier_entry_address registryKey (a 0).key profile release = .ok ((a 8).key,eb) := by
    simpa only [AspisX2.registry.pool_v1_verifier_entry_address,asref,EntrySeeds21,lift,bind_ok] using findE
  obtain ⟨o7,o8,s7,s8,w7,w8,e7,e8⟩ := readonly
  have and0 (x : U8) : (0#u8 &&& x) = 0#u8 := by apply UScalar.eq_of_val_eq; simp
  have immutableFlag : aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
    rfl
  have pausedFlag : aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
    rfl
  unfold AspisX2.registry.authenticate_verifier_selection_v1
  rw [policy]
  simp [policy3,immutableFlag,pausedFlag,policy_deployment_flag3,policy_registry_flag3,and0,
    Registry18,Slice.len,Slice.index_usize,registryCtor,AspisX2.registry.require_readonly_registry_account,
    o7,o8,s7,s8,w7,w8,e7,e8,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    core.cmp.PartialEq.ne.trait_default,eqRow,addressR,addressE,br,rr,be,re,decodedR,decodedE,
    Registry21,RegistryEntry21,masterBytes,core.array.equality.PartialEqArray.ne,byte_array_eq3,
    aspis_statement.pool_v1.verifier_registry.VerifierRegistryV1.is_immutable,
    aspis_statement.pool_v1.verifier_registry.VerifierRegistryV1.is_paused,
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_NO_RETIREMENT_SLOT,
    aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.Insts.CoreCmpPartialEqVerifierEntryStatusV1.eq,
    aspis_statement.pool_v1.verifier_registry.VerifierEntryStatusV1.read_discriminant,
    AuthSelection21,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,lift,bind_tc_eq]

#print axioms RegistryImagesGoal21
#print axioms registry_auth21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawRelativePrepare21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawRelativePrepare21.lean`. SHA256 `b462d511425a077775c4678031accc560711008817f13c5962783d7a1900e6d2`. Receipt `BFIX21-relative-prepare-03`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawRelativePrepare21.lean:16`: `def ObsPrepare21`.
- `docs/research/future-version/lean/refine/AspisWithdrawRelativePrepare21.lean:34`: `theorem relative_prepare_and_consistent21`.

```lean
import AspisWithdrawPrefixConsistency21
import AspisWithdrawWrites21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def ObsPrepare21 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (digest seed : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (balance : U64)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  ObsLayout20 pool a bytes inputs m c l p hints.current_page g r ∧
  ObsMarker21 pool a (bytes 0) digest seed hash (Array.to_slice seed) (g 4) (r 4) ∧
  ObsTokenPlan21 pool token loader system a bytes hints base g r ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  solana_account_info.AccountInfo.impl.lamports (a 4) = .ok balance ∧
  solana_rent.Rent.is_exempt rent balance 208#usize = .ok true

/-- Extends the unchanged round-20 joint witness through actual marker
consumption and preparation. Its consistency check is independent of Obs. -/
theorem relative_prepare_and_consistent21
    (pool token loader system nativeLoader : solana_pubkey.Pubkey) (raw : Fin 17 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 17 → Slice U8) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (digest : Array U8 32#usize) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1) (balance : U64)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    let a := Accounts20 pool token loader system nativeLoader raw
    ∃ (bytes : Fin 18 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
      (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
      ∀ (closedLoad : ClosedLoad19) (closedMarker : ClosedMarker21),
      (∀ b ∈ [bytes 17,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release],
        NonzeroBytes18 b) → hints.next_page = 0#u8 →
      ∃ (wire : Slice U8) (requestImage : Array U8 320#usize) (masterImage : Array U8 384#usize)
        (checkpointImage : Array U8 192#usize) (laneImage : Array U8 768#usize)
        (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize),
      inputs.request = ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
      inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
      inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
      inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
      wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok checkpointImage) ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
        (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
      nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
      (∀ x ∈ seed.val, x.val < 128) ∧
      let page := Page20 (bytes 2) inputs.lane
      let images := PrefixImages21 background masterImage checkpointImage laneImage page token base bytes
      ObsPrefixConsistent21 pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent balance g r ∧
      (ObsPrepare21 pool token loader system nativeLoader a bytes inputs masterImage checkpointImage laneImage page
        hints digest seed hash base rent balance g r →
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs) ∧
        inputs.hints = hints ∧
        pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.hints =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩)) ∧
        nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
          (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13))) =
          .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) ∧
        pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
          11#usize inputs.hints = .ok (.Ok (some (Plan21 token a hints.vault_authority))) ∧
        pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
          .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,
            ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩,some (Plan21 token a hints.vault_authority),none),runtime)) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  obtain ⟨bytes,oldZero,returned,witness⟩ := relative_layout_and_consistent20 pool token loader system nativeLoader raw
    deployment registry authority binding profile release masterBump checkpointBump laneBump hints background g r
    fixed total unique guards handles
  obtain ⟨zero,zeroCtor,_⟩ := fixed.2.1.2 ZeroKeyBytes20
  refine ⟨bytes,zero,returned,?_⟩
  intro closedLoad closedMarker nonzero nextZero
  obtain ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,requestEq,masterEq,checkpointEq,
    laneMaster,indexOne,wireBytes,checkpointEncoded,_,_,layoutWitness⟩ := witness closedLoad nonzero nextZero
  have nz : ∀ b ∈ [bytes 0,deployment,profile,release], NonzeroBytes18 b := by
    intro b hb
    apply nonzero b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
    tauto
  obtain ⟨markerImage,encoded⟩ := closedMarker.1 _ (marker_valid21 (bytes 0) deployment profile release nz)
  obtain ⟨seed,packed,ascii⟩ := closedMarker.2 digest
  let page := Page20 (bytes 2) inputs.lane
  let images := PrefixImages21 background masterImage checkpointImage laneImage page token base bytes
  have master : inputs.master.identity.pool = bytes 0 := by rw [masterEq]; rfl
  have mint : inputs.master.identity.asset_mint = bytes 11 := by rw [masterEq]; rfl
  have checkpoint : inputs.checkpoint.master = bytes 0 := by rw [checkpointEq]; rfl
  have uniqueA : Function.Injective (fun i => (a i).key) := by simpa only [a,corrected_key20] using unique
  have handlesA : Function.Injective (fun i => (a i).data) := by simpa only [a,corrected_data20] using handles
  refine ⟨wire,requestImage,masterImage,checkpointImage,laneImage,inputs,markerImage,seed,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,encoded,packed,ascii,
    prefix_consistent21 fixed pool token loader system nativeLoader zero a bytes images inputs hints digest seed hash rent balance g r
      uniqueA guards handlesA returned zeroCtor master mint checkpoint laneMaster,?_⟩
  intro obs
  obtain ⟨layoutObs,markerObs,tokenObs,systemId,nativeId,lamports,exempt⟩ := obs
  obtain ⟨loaded,pageOk,layoutOk,_⟩ := layoutWitness layoutObs
  have hintsEq := (load_fields20 pool a wire (Array.to_slice requestImage) hints inputs
    (split_wire20 closedLoad.2.1 requestImage hints wire wireBytes) loaded).1
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have address := marker_address21 fixed pool (a 0).key (a 4).key (bytes 0) digest seed ZeroDigest11 hash
    (Array.to_slice seed) zero_canonical11 masterBytes packed markerObs.1
  have markerPlain := marker_plan21 fixed pool a _ markerImage seed (g 4) (r 4)
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by intro equal; have bad := congrArg Fin.val (uniqueA equal); norm_num at bad)
    masterBytes encoded address markerObs.2.1 markerObs.2.2
  have markerValue : MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13)) =
      MarkerPlain21 (bytes 0) deployment profile release := by
    simp [MarkerValue20,MarkerPlain21,masterEq,checkpointEq,requestEq,CheckpointValue19,WithdrawalValue19,MasterValue12]
  have markerOk : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 (bytes 0) inputs (WithdrawalValue19 (bytes 0) deployment (bytes 13))) =
      .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩) := by rw [markerValue]; exact markerPlain
  have planned := token_plan21 fixed pool token loader system nativeLoader raw bytes deployment registry authority binding profile release
    masterBump hints base g r unique tokenKey returned tokenObs
  have planned' : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints = .ok (.Ok (some (Plan21 token a hints.vault_authority))) := by
    rw [hintsEq,masterEq,requestEq]; exact planned
  have payer := payer_corrected20 fixed pool token loader system nativeLoader raw systemKey systemId nativeId
  have prepared := prepare_from_plan21 fixed pool a inputs _ _ markerImage seed _ rent runtime (bytes 0)
    (by rw [requestEq]) masterBytes layoutOk payer markerOk planned' (g 4) (r 4) balance
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    (by simp [a,Accounts20,Accounts19]) (by simp [a,Accounts20,Accounts19])
    markerObs.2.1 markerObs.2.2 lamports exempt
  exact ⟨loaded,hintsEq,layoutOk,markerOk,planned',prepared⟩

#print axioms relative_prepare_and_consistent21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawReturnAllocation21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawReturnAllocation21.lean`. SHA256 `50ff53f613ebfa047f36f63855990fa7bff8939c244315245c0a92f25b05390c`. Receipt `BFIX21-return-allocation-03`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawReturnAllocation21.lean:15`: `def VerifiedImage21`.
- `docs/research/future-version/lean/refine/AspisWithdrawReturnAllocation21.lean:21`: `def ObsReturnAllocation21`.
- `docs/research/future-version/lean/refine/AspisWithdrawReturnAllocation21.lean:29`: `theorem return_allocation_consistent21`.

```lean
import AspisWithdrawObsConsistent21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- The authenticated buffer and the handler's encoded result use one
chosen byte image. This defines values, not their decoder success. -/
def VerifiedImage21 (result : TerminalResult18) (nextLane : Array U8 768#usize)
    (resultBytes : Array U8 792#usize) : pair_forest.TerminalVerifiedV1 :=
  ⟨⟨result,Array.to_slice resultBytes⟩,nextLane,resultBytes⟩

/-- The verifier-return adapter's boxed-slice observation, which is separate
from invoke_for_return_data. Its supplied success is not a proved allocation. -/
def ObsReturnAllocation21 (result : TerminalResult18) (nextLane : Array U8 768#usize)
    (resultBytes : Array U8 792#usize) : Prop :=
  alloc.vec.Vec.into_boxed_slice alloc.alloc.Global
    (⟨Array.to_slice resultBytes⟩ : alloc.vec.Vec U8) =
    .ok (VerifiedImage21 result nextLane resultBytes).authenticated.exact_bytes

/-- Independent allocation-site functionality and the same-byte row law.
Neither the opaque allocation call nor a verifier-success equation is assumed. -/
theorem return_allocation_consistent21 (result : TerminalResult18) (nextLane : Array U8 768#usize)
    (resultBytes : Array U8 792#usize) :
    Functional13 [((⟨Array.to_slice resultBytes⟩ : alloc.vec.Vec U8),
      Result.ok (VerifiedImage21 result nextLane resultBytes).authenticated.exact_bytes)] ∧
    (VerifiedImage21 result nextLane resultBytes).authenticated.exact_bytes =
      (⟨Array.to_slice resultBytes⟩ : alloc.vec.Vec U8).deref := by
  exact ⟨functional_singleton14 _ _,by apply Slice.ext; simp [VerifiedImage21,alloc.vec.Vec.deref,alloc.vec.Vec.val,Array.to_slice]⟩

#print axioms return_allocation_consistent21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawSettle21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawSettle21.lean`. SHA256 `8e1e56a0a07cb51d98c81ab50ec5c8dc96eceebddcb404516b8503d8e11189c9`. Receipt `BFIX21-settle-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawSettle21.lean:17`: `theorem withdrawal_delta21`.
- `docs/research/future-version/lean/refine/AspisWithdrawSettle21.lean:39`: `def ObsSigned21`.
- `docs/research/future-version/lean/refine/AspisWithdrawSettle21.lean:47`: `theorem withdrawal_infos21`.
- `docs/research/future-version/lean/refine/AspisWithdrawSettle21.lean:61`: `theorem settle21`.

```lean
import AspisWithdrawTokenBase21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Validation parses the returned copies; it does not borrow either
source account again after the signed Token CPI. -/
theorem withdrawal_delta21 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (base : account_write.AccountCopyV1) (mint authority destination : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok (a 14).key)
    (destinationCtor : solana_pubkey.Pubkey.new_from_array destination = .ok (a 13).key)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.validate_exact_withdrawal_delta_v1 (Token18 a) (Plan21 token a bump)
      (TokenImage10 base token (Head14 mint authority) 0#u8).copied_data.deref
      (TokenImage10 base token (Head14 mint destination) 1#u8).copied_data.deref = .ok (.Ok ()) := by
  have vp := token_parses14 base token (a 11).key (a 14).key mint authority 0#u8 mintCtor authorityCtor
  have dp := token_parses14 base token (a 11).key (a 13).key mint destination 1#u8 mintCtor destinationCtor
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have d0 : core.num.U64.from_le_bytes (AmountArray10 0#u8) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 1#u8) = 1#u64 := by rfl
  simp [vault.validate_exact_withdrawal_delta_v1,exact_five21 a unique fixed.1,
    Array.index_usize,Array.make_val,Plan21,tokenKey,tokenId,eqRow,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,vp,dp,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,d0,d1]

def ObsSigned21 (token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (master : Array U8 32#usize) (bump : U8) (v d : account_write.AccountCopyV1)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit) : Prop :=
  (∀ i ∈ ([12,11,13,14,15] : List (Fin 17)),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)) ∧
  account_write.invoke_signed_copy_two_v1 (Plan21 token a bump).instruction (Settlement18 a)
    (SignedSeeds18 master bump) 0#usize 2#usize = .ok (.Ok (v,d))

theorem withdrawal_infos21 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (clones : ∀ i ∈ ([12,11,13,14,15] : List (Fin 17)),
      solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)) :
    ∃ release, vault.exact_withdrawal_transfer_account_infos_v1 (Token18 a) =
      .ok (.Ok (Array.make 5#usize [a 12,a 11,a 13,a 14,a 15]),release) := by
  unfold vault.exact_withdrawal_transfer_account_infos_v1
  rw [exact_five21 a unique fixed.1]
  simp [Token18,Slice.index_usize,clones 12 (by simp),clones 11 (by simp),clones 13 (by simp),
    clones 14 (by simp),clones 15 (by simp),lift,bind_tc_eq]

/-- Signed settlement at the same five-info order and exact authority seed.
Copy metadata is retained; its two byte projections feed the proven delta. -/
theorem settle21 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (base v d : account_write.AccountCopyV1) (master mint authority destination : Array U8 32#usize)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok (a 14).key)
    (destinationCtor : solana_pubkey.Pubkey.new_from_array destination = .ok (a 13).key)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (vbytes : v.copied_data.deref = (TokenImage10 base token (Head14 mint authority) 0#u8).copied_data.deref)
    (dbytes : d.copied_data.deref = (TokenImage10 base token (Head14 mint destination) 1#u8).copied_data.deref)
    (obs : ObsSigned21 token a master bump v d back) :
    pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize
      (some (Plan21 token a bump)) = .ok (.Ok (),runtime) := by
  obtain ⟨release,infos⟩ := withdrawal_infos21 fixed a unique back obs.1
  have delta := withdrawal_delta21 fixed token a bump unique tokenKey base mint authority destination
    mintCtor authorityCtor destinationCtor tokenId
  rw [← vbytes,← dbytes] at delta
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have ss : Array.to_slice (Array.make 5#usize [a 12,a 11,a 13,a 14,a 15]) = Settlement18 a := by
    apply Slice.ext; rfl
  have signed : Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
      [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice master,Array.to_slice (Array.make 1#usize [bump])])]) =
      SignedSeeds18 master bump := by apply Slice.ext; rfl
  simp only [pair_forest.settle_terminal_withdrawal_v1,end16,lift,bind_ok,token_suffix21,infos,
    Plan21,asref,ss,signed,processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1]
  have copy := obs.2
  simp only [Plan21] at copy delta
  simp only [uncurry_apply_pair,ss,copy,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,delta]

#print axioms withdrawal_delta21
#print axioms withdrawal_infos21
#print axioms settle21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawTailConsistency21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean`. SHA256 `57ef9f91a91b8fd3a6bd39956ccf312695299bcc1110784e721d6d6f1c8cec71`. Receipt `BFIX21-tail-consistency-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:15`: `def FullReadSites21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:16`: `def FullCloneSites21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:18`: `def FullCreateSeeds21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:27`: `def FullCreateRole21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:30`: `def FullFindSeeds21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:34`: `def FullFindRole21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:36`: `def FullFindBump21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:39`: `theorem full_create_injective21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:53`: `theorem full_find_injective21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:65`: `def ObsTailConsistent21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTailConsistency21.lean:113`: `theorem tail_consistent21`.

```lean
import AspisWithdrawRegistry21
import AspisWithdrawNextBoundary21
import AspisWithdrawVerifierPrechecks21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def FullReadSites21 : List (Fin 17) := [0,1,2,2,3,4,11,12,13,4,7,8,2,3,4]
def FullCloneSites21 : List (Fin 17) := [10,0,1,2,7,8,16,9,12,11,13,14,15]

def FullCreateSeeds21 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize)
    (rb eb : U8) (i : Fin 8) : Slice (Slice U8) :=
  if h : i.val < 6 then PrefixCreateSeeds21 inputs bytes hints ⟨i.val,h⟩
  else if i = 6 then Array.to_slice (Array.make 3#usize [AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,
    Array.to_slice (bytes 0),Array.to_slice (Array.make 1#usize [rb])])
  else Array.to_slice (Array.make 5#usize [AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,
    Array.to_slice (bytes 0),Array.to_slice profile,Array.to_slice release,Array.to_slice (Array.make 1#usize [eb])])

def FullCreateRole21 (i : Fin 8) : Fin 17 :=
  if h : i.val < 6 then PrefixCreateRole21 ⟨i.val,h⟩ else if i = 6 then 7 else 8

def FullFindSeeds21 (bytes : Fin 18 → Array U8 32#usize) (profile release : Array U8 32#usize) (i : Fin 3) : Slice (Slice U8) :=
  if i = 0 then VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)
  else if i = 1 then RegistrySeeds21 (bytes 0) else EntrySeeds21 (bytes 0) profile release

def FullFindRole21 (i : Fin 3) : Fin 17 := if i = 0 then 14 else if i = 1 then 7 else 8

def FullFindBump21 (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (rb eb : U8) (i : Fin 3) : U8 :=
  if i = 0 then hints.vault_authority else if i = 1 then rb else eb

theorem full_create_injective21 (inputs : pair_forest.TerminalInputsV1) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8) :
    Function.Injective (FullCreateSeeds21 inputs bytes hints profile release rb eb) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [FullCreateSeeds21,PrefixCreateSeeds21,LayoutCreateSeeds20,LoadCreateSeeds19,
    MasterSeeds12,CheckpointSeeds19,LaneSeeds13,PageSeeds20,VaultSeeds18,AuthoritySeeds18,
    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
    vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,vault.POOL_V1_VAULT_AUTHORITY_SEED,
    AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,
    Array.to_slice,Array.make_val] at heads

theorem full_find_injective21 (bytes : Fin 18 → Array U8 32#usize) (profile release : Array U8 32#usize) :
    Function.Injective (FullFindSeeds21 bytes profile release) := by
  intro i j equal
  have heads := congrArg (fun s : Slice (Slice U8) => s.val.head?.map (fun t => t.val)) equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | simp [FullFindSeeds21,VaultSeeds14,RegistrySeeds21,EntrySeeds21,
    vault.POOL_V1_VAULT_AUTHORITY_SEED,AspisX2.registry.POOL_V1_VERIFIER_REGISTRY_SEED,
    AspisX2.registry.POOL_V1_VERIFIER_ENTRY_SEED,Array.to_slice,Array.make_val] at heads

/-- Supplement to the common preparation table: every later borrow, clone,
FIND/CREATE pair, signed copy, verifier return, write, metadata and final
return-data observation. C is a proposed comparison, not an adopted row. -/
def ObsTailConsistent21 (pool registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (markerImage : Array U8 208#usize) : Prop :=
  Functional13 (Assignments14 FullReadSites21 a (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 FullReadSites21 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 FullReadSites21 (fun i => (a i).data) images) ∧
  (∀ i, Cells18 a images (a i).data = images i) ∧
  Functional13 (Assignments14 FullCloneSites21 a (fun i => Result.ok (a i,back i))) ∧
  (∀ i ∈ FullCloneSites21, (a i,back i).1 = a i) ∧
  Functional13 (Assignments14 (List.finRange 8)
    (fun i => (FullCreateSeeds21 inputs bytes hints profile release rb eb i,if i.val < 6 then pool else registryKey))
    (fun i => Result.ok (core.result.Result.Ok (a (FullCreateRole21 i)).key :
      core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError))) ∧
  Functional13 (Assignments14 (List.finRange 3)
    (fun i => (FullFindSeeds21 bytes profile release i,if i = 0 then pool else registryKey))
    (fun i => Result.ok ((a (FullFindRole21 i)).key,FullFindBump21 hints rb eb i))) ∧
  (∀ i : Fin 3,
    (FullCreateSeeds21 inputs bytes hints profile release rb eb ⟨i.val+5,by omega⟩).val =
      (FullFindSeeds21 bytes profile release i).val ++
        [Array.to_slice (Array.make 1#usize [FullFindBump21 hints rb eb i])] ∧
    FullCreateRole21 ⟨i.val+5,by omega⟩ = FullFindRole21 i) ∧
  Functional13 [(((Plan21 token a hints.vault_authority).instruction,Settlement18 a,
      SignedSeeds18 (bytes 0) hints.vault_authority,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (v,d) : core.result.Result
      (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 [((VerifierInstruction18 a dispatch,VerifierInfos18 a),
    Result.ok (core.result.Result.Ok (some ((a 9).key,(⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8))) :
      core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 (List.finRange 4)
    (fun i : Fin 4 => if i = 0 then (a 2,0#usize,768#usize,Array.to_slice verified.next_lane_image)
      else if i = 1 then (a 3,128#usize,160#usize,Array.to_slice (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root))
      else if i = 2 then (a 3,56#usize,58#usize,Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add 2#u16 1#u16)))
      else (a 4,0#usize,208#usize,Array.to_slice markerImage))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 (List.finRange 17) a (fun i => Result.ok (lamports (a i).lamports))) ∧
  Functional13 [(Array.to_slice verified.result_bytes,Result.ok ())] ∧
  Functional13 [((),Result.ok 1#usize)] ∧ Functional13 [((),Result.ok 1#usize)] ∧
  Functional13 [(((some 2#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true),
    (((some 2#u64 : Option U64),some verified.authenticated.value.verified_afterstate.next_pair_index),Result.ok true)]

theorem tail_consistent21 (pool registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (images : Fin 17 → Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (profile release : Array U8 32#usize) (rb eb : U8)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (lamports : PoolCellLamports) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (verified : pair_forest.TerminalVerifiedV1) (v d : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (markerImage : Array U8 208#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (a i).data)) :
    ObsTailConsistent21 pool registryKey a bytes images inputs hints profile release rb eb g r back lamports dispatch verified v d token markerImage := by
  have infos : Function.Injective a := fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  refine ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ handles,cells_at18 a images handles,
    assignments_functional14 _ _ _ infos,fun _ _ => rfl,
    assignments_functional14 _ _ _ ?_,assignments_functional14 _ _ _ ?_,?_,
    functional_singleton14 _ _,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,?_⟩
  · intro i j equal
    exact full_create_injective21 inputs bytes hints profile release rb eb (congrArg Prod.fst equal)
  · intro i j equal
    exact full_find_injective21 bytes profile release (congrArg Prod.fst equal)
  · intro i
    fin_cases i <;> simp [FullCreateSeeds21,FullFindSeeds21,FullCreateRole21,FullFindRole21,FullFindBump21,
      PrefixCreateSeeds21,PrefixCreateRole21,AuthoritySeeds18,VaultSeeds14,RegistrySeeds21,EntrySeeds21,Array.to_slice,Array.make_val]
  · intro x y hx hy _
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx hy
    subst x; subst y; rfl

#print axioms full_create_injective21
#print axioms full_find_injective21
#print axioms tail_consistent21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawTokenBase21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawTokenBase21.lean`. SHA256 `cc4407fa1e68d12a88807f5b35dcf6579cf07eae5685152eb260e316e525907d`. Receipt `BFIX21-token-base-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawTokenBase21.lean:15`: `theorem token_suffix21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTokenBase21.lean:21`: `theorem exact_five21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTokenBase21.lean:29`: `def Plan21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTokenBase21.lean:37`: `theorem checked_plan21`.

```lean
import AspisWithdrawMarkerAddress21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem token_suffix21 (a : Fin 17 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 a) {start := 11#usize, «end» := 16#usize} = .ok (Token18 a) := by
  simp [Entry18,Token18,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    List.ofFn_succ,List.slice,Slice.drop]

theorem exact_five21 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    vault.exact_five_withdrawal_accounts (Token18 a) =
      .ok (.Ok (Array.make 5#usize [a 11,a 12,a 13,a 14,a 15]),fun _ => ()) := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simp [vault.exact_five_withdrawal_accounts,Token18,Slice.len,Slice.index_usize,row,unique.eq_iff,lift,bind_tc_eq]

def Plan21 (token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8) :
    vault.LegacyWithdrawalTransferPlanV1 :=
  { instruction := AspisRefine.BorrowFix2.transferOne2 token (a 12).key (a 11).key (a 13).key (a 14).key
    vault := (a 12).key, mint := (a 11).key, destination := (a 13).key, authority := (a 14).key
    amount := 1#u64, vault_before := 1#u64, vault_after := 0#u64
    destination_before := 0#u64, destination_after := 1#u64, decimals := 0#u8, authority_bump := bump }

/-- The one-unit checked builder with the actual ordered TransferChecked metas. -/
theorem checked_plan21 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.withdrawal_plan_from_checked_values_v1 (a 11).key (a 12).key (a 13).key (a 14).key
      1#u32 1#u64 0#u64 0#u8 bump = .ok (.Ok (Plan21 token a bump)) := by
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  have sub : U64.checked_sub (1#u64) (1#u64) = some (0#u64) := by decide
  have add : U64.checked_add (0#u64) (1#u64) = some (1#u64) := by decide
  have b1 : 1 ≤ Usize.max := by scalar_tac
  have b9 : 9 ≤ Usize.max := by scalar_tac
  have b10 : 10 ≤ Usize.max := by scalar_tac
  simp only [vault.withdrawal_plan_from_checked_values_v1,promote_one10,sub,add,lift,bind_ok,encoded_one10]
  simp [Plan21,vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT,AmountArray10,
    AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.push,
    alloc.vec.Vec.extend_from_slice,alloc.vec.Vec.from,alloc.vec.Vec.from_val,alloc.vec.Vec.val,
    alloc.slice.Slice.into_vec,clone_bytes14,Array.to_slice,Array.make_val,Slice.from_val,
    metaRow.1,metaRow.2,tokenId,b1,b9,b10,U32.max,U32.numBits,lift,bind_tc_eq]

#print axioms token_suffix21
#print axioms exact_five21
#print axioms checked_plan21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawTokenFrame21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawTokenFrame21.lean`. SHA256 `729aee331f6c679c4bcc77550343b5f1ea7bc9cac568db9a3d23f8394064da20`. Receipt `BFIX21-token-frame-02`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawTokenFrame21.lean:16`: `def TokenPost21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTokenFrame21.lean:22`: `theorem withdrawal_token_frame21`.

```lean
import AspisWithdrawWrites21
import contracts.RuntimeCpi_unpassedAccountsAt18
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment

def TokenPost21 (a : Fin 17 → solana_account_info.AccountInfo) (before : PhysicalAccountState)
    (v d : account_write.AccountCopyV1) : PhysicalAccountState := fun key =>
  if key = (a 12).key then v else if key = (a 13).key then d else before key

/-- The actual proposed Token occurrence uses the METAS form of the adopted
unpassed-account clause. This proof is independent of primitive SDK successes. -/
theorem withdrawal_token_frame21 (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8)
    (before : PhysicalAccountState) (v d : account_write.AccountCopyV1) :
    let after := TokenPost21 a before v d
    let child := Execution21.call (Plan21 token a bump).instruction (Settlement18 a) [(a 14).key]
      before after true (.atom before after)
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0
      (Plan21 token a bump).instruction (Settlement18 a) child := by
  dsimp only
  intro reached key unpassed
  have vaultMeta : (⟨(a 12).key,false,true⟩ : solana_instruction.account_meta.AccountMeta) ∈
      (Plan21 token a bump).instruction.accounts.val := by
    simp [Plan21,AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.val,alloc.vec.Vec.from,
      alloc.vec.Vec.from_val,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val]
  have destinationMeta : (⟨(a 13).key,false,true⟩ : solana_instruction.account_meta.AccountMeta) ∈
      (Plan21 token a bump).instruction.accounts.val := by
    simp [Plan21,AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.val,alloc.vec.Vec.from,
      alloc.vec.Vec.from_val,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val]
  have differentV : key ≠ (a 12).key := Ne.symm (unpassed _ vaultMeta)
  have differentD : key ≠ (a 13).key := Ne.symm (unpassed _ destinationMeta)
  change TokenPost21 a before v d key = before key
  simp only [TokenPost21,if_neg differentV,if_neg differentD]

#print axioms withdrawal_token_frame21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawTokenPlan21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawTokenPlan21.lean`. SHA256 `5268e21467c8e567a300fda02d7dc9cc01c019d489f5a10f81d347e1e99a496e`. Receipt `BFIX21-token-plan-08`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawTokenPlan21.lean:13`: `def ObsTokenPlan21`.
- `docs/research/future-version/lean/refine/AspisWithdrawTokenPlan21.lean:35`: `theorem token_plan21`.

```lean
import AspisWithdrawTokenBase21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ObsTokenPlan21 (pool token loader system : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (base : account_write.AccountCopyV1)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 11) = .ok (.Ok (g 11),r 11) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 11) = .ok (Array.to_slice MintImage14) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 12) = .ok (.Ok (g 12),r 12) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 12) =
    .ok (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) (1#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.try_borrow_data (a 13) = .ok (.Ok (g 13),r 13) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 13) =
    .ok (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) (0#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.data_is_empty (a 14) = .ok true ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)) pool = .ok ((a 14).key,hints.vault_authority) ∧
  solana_pubkey.Pubkey.create_program_address (VaultSeeds18 (bytes 0) hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
  solana_sdk_ids.bpf_loader.id = .ok loader ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧ solana_sdk_ids.system_program.id = .ok system

-- Matching the local account abbreviation to its fixed metadata requires
-- transparent elaboration; this changes no reduction or resource limit.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem token_plan21 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (base : account_write.AccountCopyV1) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (unique : Function.Injective (fun i => (raw i).key)) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts20 pool token loader system nativeLoader raw) i) = .ok (bytes i))
    (obs : ObsTokenPlan21 pool token loader system (Accounts20 pool token loader system nativeLoader raw)
      bytes hints base g r) :
    let a := Accounts20 pool token loader system nativeLoader raw
    pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
      (MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump)
      ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ 11#usize hints =
      .ok (.Ok (some (Plan21 token a hints.vault_authority))) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  change pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
    (MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump)
    ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ 11#usize hints =
    .ok (.Ok (some (Plan21 token a hints.vault_authority)))
  have uniqueA : Function.Injective (fun i => (a i).key)  := by simpa only [a,corrected_key20] using unique
  have ctor (i : Fin 17) : solana_pubkey.Pubkey.new_from_array (bytes ⟨i.val,by omega⟩) = .ok (a i).key :=
    fixed.2.1.1 _ _ (by simpa [Key19,a] using returned ⟨i.val,by omega⟩)
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have tbytes : solana_pubkey.Pubkey.to_bytes token = .ok (bytes 15) := by
    have value : solana_pubkey.Pubkey.to_bytes (a 15).key = .ok (bytes 15) := returned 15
    simpa only [a,corrected_key20,tokenKey] using value
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  obtain ⟨bm,rm,bv,rv,bd,rd,empty,authPda,vaultPda,loaderId,tokenId,systemId⟩ := obs
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have sourceParse := token_parses14 base token (a 11).key (a 14).key (bytes 11) (bytes 14) 1#u8 (ctor 11) (ctor 14)
  have destParse := token_parses14 base token (a 11).key (a 13).key (bytes 11) (bytes 13) 0#u8 (ctor 11) (ctor 13)
  have programOk : processor.require_token_program_account (a 15) = .ok (.Ok ()) := by
    simp [processor.require_token_program_account,processor.supported_program_loader,
      a,Accounts20,Accounts19,tokenKey,tokenId,loaderId,eqRow,core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,lift,bind_tc_eq]
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have authorityAddress : vault.pool_v1_vault_authority_address pool (a 0).key =
      .ok ((a 14).key,hints.vault_authority) := by
    simpa only [vault.pool_v1_vault_authority_address,asref,VaultSeeds14,lift,bind_ok] using authPda
  have vaultMatch : AspisX2.registry.stored_bump_address_matches
      (VaultSeeds18 (bytes 0) hints.vault_token_account) pool (a 12).key = .ok true := by
    simp [AspisX2.registry.stored_bump_address_matches,vaultPda,combinator,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,eqRow,a,lift,bind_tc_eq]
  change AspisX2.registry.stored_bump_address_matches
    (Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,
      Array.to_slice (bytes 0),Array.to_slice (Array.make 1#usize [hints.vault_token_account])]))
    pool (a 12).key = .ok true at vaultMatch
  have d0 : core.num.U64.from_le_bytes (AmountArray10 0#u8) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 1#u8) = 1#u64 := by rfl
  have tokenAt : Slice.index_usize (Token18 a) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize]
  have metadata : (a 11).owner = token ∧ (a 12).owner = token ∧ (a 13).owner = token ∧
      (a 11).executable = false ∧ (a 12).executable = false ∧ (a 13).executable = false ∧
      (a 11).is_signer = false ∧ (a 12).is_signer = false ∧ (a 13).is_signer = false ∧
      (a 11).is_writable = false ∧ (a 12).is_writable = true ∧ (a 13).is_writable = true ∧
      (a 14).owner = system ∧ (a 14).is_signer = false ∧ (a 14).is_writable = false ∧ (a 14).executable = false ∧
      (a 15).key = token ∧ (a 15).is_signer = false ∧ (a 15).is_writable = false ∧ (a 15).executable = true := by
    simp [a,Accounts20,Accounts19,tokenKey]
  obtain ⟨o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15⟩ := metadata
  have c11 : solana_pubkey.Pubkey.new_from_array (bytes 11) = .ok (a 11).key := ctor 11
  have c13 : solana_pubkey.Pubkey.new_from_array (bytes 13) = .ok (a 13).key := ctor 13
  have five := exact_five21 a uniqueA fixed.1
  have built := checked_plan21 fixed token a hints.vault_authority tokenId
  dsimp only [a] at *
  simp only [pair_forest.plan_terminal_withdrawal_v1,end16,lift,bind_ok,token_suffix21,
    tokenAt,programOk,WithdrawalValue19,
    c13,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp [-corrected_key20,-corrected_data20,vault.plan_legacy_withdrawal_transfer_from_identity_v1,five,c13,
    Array.index_usize,Array.make_val,MasterValue12,WithdrawalValue19,tokenId,tbytes,c11,
    eqRow,tokenKey,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,vault.require_token_owned_account,bm,rm,bv,rv,bd,rd,mint_parses14,sourceParse,destParse,
    empty,vault.withdrawal_vault_authority_v1,vault.withdrawal_vault_address_ok_v1,asref,authorityAddress,vaultMatch,
    systemId,built,
    o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15,d0,d1,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms token_plan21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawVerifierPrechecks21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawVerifierPrechecks21.lean`. SHA256 `01c913f37b33b95b389031879be817ce8b6bc549a3dd401c2f01c47084f79d6e`. Receipt `BFIX21-verifier-prechecks-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawVerifierPrechecks21.lean:15`: `theorem checkpoint_distinct21`.
- `docs/research/future-version/lean/refine/AspisWithdrawVerifierPrechecks21.lean:24`: `theorem verifier_transport21`.
- `docs/research/future-version/lean/refine/AspisWithdrawVerifierPrechecks21.lean:36`: `theorem verifier_program21`.

```lean
import AspisWithdrawRelativePrepare21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Distinctness of the separate verifier checkpoint from every compared
role, on the common seventeen-key domain. -/
theorem checkpoint_distinct21 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) :
    pair_forest_dispatch.require_checkpoint_distinct (VerifierCheckpoint18 a) (a 0) (a 1) (a 2) (Registry18 a) =
      .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [pair_forest_dispatch.require_checkpoint_distinct,VerifierCheckpoint18,Registry18,Slice.index_usize,
    core.slice.Slice.is_empty,Slice.len,eqRow,unique.eq_iff,lift,bind_tc_eq]

theorem verifier_transport21 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (metadata : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false) :
    pair_forest_dispatch.proof_transport_verifier (a 9) (a 10) (VerifierCheckpoint18 a) = .ok (.Ok (a 9).key) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  obtain ⟨s10,w10,e10,o16,s16,w16,e16⟩ := metadata
  simp [pair_forest_dispatch.proof_transport_verifier,VerifierCheckpoint18,Slice.index_usize,
    core.slice.Slice.is_empty,Slice.len,eqRow,unique.eq_iff,s10,w10,e10,o16,s16,w16,e16,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,lift,bind_tc_eq]

theorem verifier_program21 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (loader : solana_pubkey.Pubkey)
    (metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader) :
    pair_forest_dispatch.require_verifier_program (a 9) (a 9).key = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  obtain ⟨owner,signer,writable,executable⟩ := metadata
  simp [pair_forest_dispatch.require_verifier_program,pair_forest_dispatch.supported_loader,loaderId,
    owner,signer,writable,executable,eqRow,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,lift,bind_tc_eq]

#print axioms checkpoint_distinct21
#print axioms verifier_transport21
#print axioms verifier_program21
end AspisRefine.BorrowFix21
end
```

## AspisWithdrawWrites21.lean

Source: `docs/research/future-version/lean/refine/AspisWithdrawWrites21.lean`. SHA256 `263059e700d635b63d411af7f087136df61a0e21cebe1cf3bbeb25e10eccf31c`. Receipt `BFIX21-writes-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisWithdrawWrites21.lean:13`: `def ObsWrites21`.
- `docs/research/future-version/lean/refine/AspisWithdrawWrites21.lean:23`: `theorem writes21`.

```lean
import AspisWithdrawSettle21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ObsWrites21 (a : Fin 17 → solana_account_info.AccountInfo)
    (nextLane : Array U8 768#usize) (rootBytes : Array U8 32#usize) (marker : Array U8 208#usize) : Prop :=
  account_write.write_account_data_v1 (a 2) 0#usize 768#usize (Array.to_slice nextLane) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) 128#usize 160#usize (Array.to_slice rootBytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) 56#usize 58#usize
    (Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add 2#u16 1#u16))) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 4) 0#usize 208#usize (Array.to_slice marker) = .ok (.Ok ())

/-- All three length reads precede the four writes. They use the same
entry lane/page/zero-marker images used by the preceding source stages. -/
theorem writes21 (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12)
    (verified : pair_forest.TerminalVerifiedV1) (marker : Array U8 208#usize)
    (oldLane : Array U8 768#usize) (oldPage : Array U8 8256#usize)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok (g 2),r 2))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 2) = .ok (Array.to_slice oldLane))
    (pageBorrow : solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok (g 3),r 3))
    (pageRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 3) = .ok (Array.to_slice oldPage))
    (markerBorrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok (g 4),r 4))
    (markerRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 4) = .ok (Array.to_slice (zeroBytes3 208#usize)))
    (obs : ObsWrites21 a verified.next_lane_image
      (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) marker) :
    pair_forest.write_terminal_accounts_v1 (Entry18 a)
      (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) lane verified marker none = .ok (.Ok ()) := by
  have append := page_append_two12 (⟨(a 2).key,0#u64,0#u64,2#u16⟩ : history.RootPageHeaderV1)
    verified.authenticated.value.verified_afterstate.next_root _ rfl (digest_encoder_returns _)
  have laneLen := length_from_borrow12 (a 2) (g 2) (r 2) _ laneBorrow laneRead
  have pageLen := length_from_borrow12 (a 3) (g 3) (r 3) _ pageBorrow pageRead
  have markerLen := length_from_borrow12 (a 4) (g 4) (r 4) _ markerBorrow markerRead
  simp only [array_len12] at laneLen pageLen markerLen
  have subLane : Usize.wrapping_sub 768#usize 0#usize = 768#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 768#usize 0#usize (by decide)
  have subRoot : Usize.wrapping_sub 160#usize 128#usize = 32#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 160#usize 128#usize (by decide)
  have subFilled : Usize.wrapping_sub 58#usize 56#usize = 2#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 58#usize 56#usize (by decide)
  have subMarker : Usize.wrapping_sub 208#usize 0#usize = 208#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 208#usize 0#usize (by decide)
  obtain ⟨wl,wr,wf,wm⟩ := obs
  simp [pair_forest.write_terminal_accounts_v1,Entry18,Slice.index_usize,Layout18,
    pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,pair_forest.terminal_page_write_v1,
    append,PageAppend12,laneLen,pageLen,markerLen,pair_forest.created_or_account_data_len_v1,
    pair_forest.write_range_fits_v1,pair_forest.root_page_write_fits_v1,pair_forest.write_root_page_v1,
    wl,wr,wf,wm,lane_size12,array_len12,
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    subLane,subRoot,subFilled,subMarker,lift,bind_tc_eq]

#print axioms writes21
end AspisRefine.BorrowFix21
end
```
