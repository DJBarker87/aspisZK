# Byte-level Poseidon2-24 refinement for the V2-PIN-5 Pool translation

We proved byte-level width-24 Poseidon2 refinement for the pinned `V2-PIN-5` Pool translation (`AspisV2Pool/Funs.lean` `5b6689ea`, `AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, verifier ELF `72256713`, Pool ELF `48502802`), closing the Pool Poseidon2-24 refinement obligations listed open in [REFEREE-FUNDS13.md](REFEREE-FUNDS13.md) Section 4. Three new Lean modules in [funds11/](funds11/) establish exact correspondence between the translated Pool operations (`compute_deposit_append_w24`, `read_checkpoint_lanes_w24`, and `verify_return_data_w24`) and the mathematical model (`V2Model.modelPoseidon24Ops`, `V2Model.v2FaerieSaltSpec.depositSalt`, and `V2.Refine.OnlineProof.DigestM31Match`), and replace the corresponding assumed fields in `AuthenticatedHistoryW24` (`.deposit` and `.checkpoint` links) inside [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean). All eight `funds11` modules and all five `funds12` modules compiled on `BUILD_HOST` inside capped `6 GiB`/`8 GiB` zero-swap scopes with exit code `0`, zero warnings, zero swaps, and zero `sorry` or non-standard axioms (**measured**).

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging. The missing obligations are listed in Section 5.

Throughout this note, quantities are labelled **proved** (established in Lean 4.36.0-rc2), **measured** (observed from compilation, hashing, or script runs on `BUILD_HOST`), or **estimated**.

## 1. Symbolic width-24 Poseidon2 refinement architecture

Rather than unrolling 30-round terms or applying `decide`/`rfl` to concrete 30-round evaluations, we reuse the symbolic round-indexed refinement strategy from the verifier and client proof tracks across three modules.

1. [funds11/EmptyRoots24.lean](funds11/EmptyRoots24.lean) (**proved**): proves `emptyAt_eq_emptyNode`, `pair_empty_roots_24_eq_emptyAt`, and `pair_empty_roots_24_eq_emptyNode`, showing that every entry `0..20` of pinned `AspisV2Pool.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24` is canonical and matches `V2.Funds.MerkleForest24.emptyNode V2Model.modelPoseidon24Ops.nodeCompress zeroDigest24 level`. Each empty-root compression step decomposes through `V2Model.blockState_eq_poseidonBlockNat` into two-round symbolic checkpoints so that no 30-round kernel reduction occurs.
2. [funds11/Poseidon24Ref.lean](funds11/Poseidon24Ref.lean) (**proved**): proves `blockState_eq_permute24` (exact symbolic equality between `V2.ZK.P15.blockState init abs 11` and the 30-round mathematical permutation `permute24` for all field inputs without unfolding round arithmetic), proves `full_round_24_pool_spec` and `internal_round_24_pool_spec` symbolically in the round index, composes them into `permute24_pool_spec` via `aeneas_loop_spec`, and establishes six unconditional or canonical-input Pool primitive refinements:
   - `merkle_node_compress_24_pool_match` (`0x41531005` domain tweak, matching `modelPoseidon24Ops.nodeCompress`);
   - `pair_leaf_compress_24_pool_match` (Option B3 `0x41531006` tweak and lane-22 occupancy bit `0`/`1`, matching `pairLeafCompress24 modelPoseidon24Ops` for both `false` and `true`);
   - `derive_deposit_salt_24_pool_match` (`0x41530006` domain tag, matching `v2FaerieSaltSpec.depositSalt`);
   - `note_commitment_24_pool_match` (`0x41530003` two-block sponge, matching `modelPoseidon24Ops.noteCommitment`);
   - `pair_forest_global_root_24_pool_match` (8-lane super-tree fold, matching `forestSuperRoot modelPoseidon24Ops.nodeCompress`);
   - `append_one_24_pool_preserves_invariant`, `append_one_24_pool_root_canonical`, and `verifier_afterstate_preserves_invariant` (20-level incremental Merkle frontier invariant `TreeFrontierInv24` over `modelPoseidon24Ops.nodeCompress` using `pair_empty_roots_24_eq_emptyNode`).
3. [funds11/PoolOpsRef.lean](funds11/PoolOpsRef.lean) (**proved**): proves the three headline Pool operation refinements against `AspisV2Pool`:
   - `compute_deposit_append_w24_refines_model` (together with `decode_pair_forest_deposit_w24_bounds` and `load_deposit_inputs_24_asset_can`): proves that every accepted `compute_deposit_append_w24` call derives the canonical salt matching `v2FaerieSaltSpec.depositSalt`, computes the canonical commitment matching `modelPoseidon24Ops.noteCommitment` bound to `(ownerKey, amount, assetId, salt)`, compresses the Option B3 leaf `(commitment, zeroDigest24, false)`, preserves `TreeFrontierInv24` through `append_one_24_pool` with a canonical `next_root` satisfying `DigestM31Match`, increments `next_leaf_index` by `1` below `2^20`, and encodes the exact 928-byte `PairForestLaneState24`.
   - `read_checkpoint_lanes_w24_refines_model` (together with `accountsMatchState24_subslice` and `decode_checkpoint_lane_one_24_extract`): proves that whenever the eight lane accounts in `a[1..9)` satisfy `CheckpointLanesRootMatch24` against `lanes`, `read_checkpoint_lanes_w24` outputs a canonical `global_root` satisfying `DigestM31Match global_root (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes)`.
   - `verify_return_data_w24_refines_model` and `verify_return_data_w24_preserves_frontier`: proves with zero proposed rows (using `AspisV2Pool`'s defined `core.option.Option.Insts.CoreCmpPartialEqOption.eq`) that every accepted `verify_return_data_w24` call decodes `PairForestTerminalResult24` with canonical `next_root`, checks `res.binding_hash = binding_24(...)` against the 316-byte `PaymentPublic24.encode`, enforces the checked increment `nextIdx.val = lane.tree.next_leaf_index.val + 1`, encodes the updated 928-byte `PairForestLaneState24`, and preserves `TreeFrontierInv24` whenever the decoded afterstate matches the verifier's 20-level append chain.

## 2. Before and after in `AuthenticatedHistoryW24`

In [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean), we tightened the `.deposit` and `.checkpoint` links of `AuthenticatedHistoryW24` and extended `As2cExecution24` with the `lanesAt` subslice witness already extracted by `checkpoint_calls_exact`.

### 2.1 `AS2D` deposit link (`As2dDepositLink24`)

Before (`FUNDS13`, commit `f37a62356f9`):

```lean
def As2dDepositLink24 {p : PK} (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) (amt : ℕ)
    (laneId : Fin 8) (owner : Digest24) (val : Fin (2 ^ 30)) : Prop :=
  ∃ exec : As2dExecution24 p cb cl sCur sNext amt,
    exec.dep.lane_id.val = laneId.val ∧
    exec.dep.amount.val = val.val ∧
    V2.Refine.OnlineProof.DigestM31Match exec.dep.owner_key owner ∧
    amt = val.val * spec.unitScale
```

In the old definition, `assetId` and `salt` in `AuthenticatedHistoryW24.deposit` were unbound, `DigestM31Match exec.dep.owner_key owner` was assumed, and `exec.appendOk` (`compute_deposit_append_w24`) was not refined to `modelPoseidon24Ops`.

After (this branch):

```lean
def As2dDepositLink24 {p : PK} (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) (amt : ℕ)
    (laneId : Fin 8) (owner : Digest24) (val : Fin (2 ^ 30))
    (assetId : M24) (salt : Digest24) : Prop :=
  ∃ exec : As2dExecution24 p cb cl sCur sNext amt,
    exec.dep.lane_id.val = laneId.val ∧
    exec.dep.amount.val = val.val ∧
    digest24OfArray exec.dep.owner_key = owner ∧
    (exec.inputs.master.identity.asset_id.val : M24) = assetId ∧
    v2FaerieSaltSpec.depositSalt laneId.val exec.inputs.lane.tree.next_leaf_index.val = salt ∧
    amt = val.val * spec.unitScale
```

We then proved `as2d_deposit_link_refines_model` (**proved**), which derives `DigestM31Match exec.dep.owner_key owner` from `decode_pair_forest_deposit_w24_bounds` and derives the complete Poseidon2-24 salt, commitment, Option B3 pair-leaf, `TreeFrontierInv24`, canonical `next_root`, and 928-byte encoding refinement of `exec.appendOk` from `load_deposit_inputs_24_asset_can` and `compute_deposit_append_w24_refines_model`.

### 2.2 `AS2C` checkpoint link (`As2cCheckpointLink24`)

Before (`FUNDS13`, commit `f37a62356f9`):

```lean
def As2cCheckpointLink24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) (lanes : Fin 8 → List Digest24) : Prop :=
  ∃ exec : As2cExecution24 p cb cl sCur sNext,
    V2.Refine.OnlineProof.DigestM31Match exec.ck.global_root
      (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes)
```

In the old definition, the global-root match `DigestM31Match exec.ck.global_root (forestGlobalRoot ... lanes)` was assumed as a field without executing or refining `read_checkpoint_lanes_w24`.

After (this branch):

```lean
def As2cCheckpointLink24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (sCur sNext : State) (lanes : Fin 8 → List Digest24) : Prop :=
  ∃ exec : As2cExecution24 p cb cl sCur sNext,
    CheckpointLanesRootMatch24 sCur exec.lanesSlice lanes
```

We replaced the assumed global-root field by the theorem `as2c_checkpoint_link_global_root_matches` (**proved**), which combines `accountsMatchState24_subslice exec.entry exec.lanesAt` with `read_checkpoint_lanes_w24_refines_model` to prove `DigestM31Match exec.ck.global_root (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 lanes)`. By induction on `AuthenticatedHistoryW24`, `authenticated_checkpoint_global_roots_match` (**proved**) establishes this match for every checkpoint `ck ∈ cks` recorded in the history.

### 2.3 `ASQ2` return-data verification (`Asq2Execution24`)

On every `Asq2Execution24`, `asq2_execution_verify_return_data_refines_model` (**proved**) applies `verify_return_data_w24_refines_model` directly to `exec.verifyRet`, binding `PairForestTerminalResult24.decode q.ret`, `PaymentPublic24.encode`, `binding_24`, canonical `exec.root`, checked increment `exec.idx.val = exec.lane.tree.next_leaf_index.val + 1`, and the 928-byte `exec.laneBytes` written to `exec.laneAI`.

### 2.4 Downstream non-vacuity and isolation updates

We updated `NativeThreeStepWitness` and `Step12Prefix` in [funds11/NonVacuity.lean](funds11/NonVacuity.lean) and `NativeThreeStepOnWitness` in [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean) to match the tightened `As2dDepositLink24` (`assetId` and `salt` bound) and `As2cCheckpointLink24` (`CheckpointLanesRootMatch24` replacing assumed `DigestM31Match exec.ck.global_root`). We also applied two non-blocking fixes requested in [REFEREE-FUNDS13.md](REFEREE-FUNDS13.md) Section 6: upgrading [funds11/Isolation.lean](funds11/Isolation.lean) to run a transitive BFS exclusion check for both proposed rows (`ProposedAsq2VerifierCpiRow24` and `ProposedNonPoolNoPoolOwnedForgeRow24`) alongside `#print axioms` for all 18 new refinement theorems, and correcting the stale `TwoSliceAgreement` docstring in [funds11/NonVacuity.lean](funds11/NonVacuity.lean).

## 3. Verification receipts (`V2-PIN-5`)

Before building, `bash docs/v2-128/pin_check5.sh .` passed `38/38` checks (**measured**). A comment-stripped lexical scan across all 13 `.lean` files in [funds11/](funds11/) and [funds12/](funds12/) returned `0` hits for `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, and `partial` outside comments and `#print axioms` (**measured**).

Each module compiled sequentially on `BUILD_HOST` as `BUILD_USER` using Lean 4.36.0-rc2 (`lean -j1 -M7000 -DElab.async=false`) in its own `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup scope against read-only verified `V2-PIN-5` caches, after which the scratch workspace on `BUILD_HOST` was removed (**measured**). Full records are committed in [funds11/runs.tsv](funds11/runs.tsv), [funds11/axioms.txt](funds11/axioms.txt), [funds12/runs.tsv](funds12/runs.tsv), and [funds12/axioms.txt](funds12/axioms.txt).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 | Axiom reports |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| `funds11/EmptyRoots24` | 0 | 52.01 | 4,997,980 | 0 | `daae53fa4ec6a9ef0efb06398518ae556fcffbf25e26f22a3e899d1fd25fa84c` | 3 |
| `funds11/Poseidon24Ref` | 0 | 36.14 | 5,796,012 | 0 | `4eea9be2f16b9e24381fb46b9a167f8f615855691f577345f1e30e41395344fc` | 10 |
| `funds11/RuntimeLinks` | 0 | 24.40 | 2,877,568 | 0 | `7288f002021957a064d7bb72de41d75f96d3cd5a3142d3aa267547e3f2bc4bcf` | 22 |
| `funds11/PoolOpsRef` | 0 | 4.60 | 4,764,164 | 0 | `4df2c684fc6e5482933c666451c21aace1b8a67b9f191c3b36ebfde83eedef3b` | 13 |
| `funds11/OrderedHistory` | 0 | 34.83 | 5,296,648 | 0 | `ebef6f52f8a40d6e370777d187cce9e42e4fa1dba63dee49c2b728416b97e717` | 31 |
| `funds11/ComposedSoundness` | 0 | 2.55 | 4,962,192 | 0 | `16d198672f883efde1f47d49e1ec609ceb14df39c77e34ddc427ad91234b3aeb` | 7 |
| `funds11/NonVacuity` | 0 | 98.32 | 5,181,064 | 0 | `e397772428fcd10df9fa7284533433fe91aa53b206abb651c9866b71f8383aaf` | 15 |
| `funds11/Isolation` | 0 | 7.18 | 4,939,732 | 0 | `403814bc7d2ee18d2ca9f5d823ddc12590384c8668a4cb48305738179791c102` | 34 |
| `funds12/CpiContext` | 0 | 14.67 | 4,980,608 | 0 | `4105077983de51c4be0469ec34706d77b9044df2f679aff8689b39862f9b60b0` | 15 |
| `funds12/VariableRedirect` | 0 | 6.90 | 5,042,396 | 0 | `37ea9db3bdbce5b85e73aba1d0e4e23b592f69d2e600763f59ccc8feac9edfe5` | 10 |
| `funds12/ComposedSoundness` | 0 | 2.00 | 4,936,128 | 0 | `21acbbef988df51fee990ef1c9c22edf0f707b671e9461da5c0964f87031efde` | 4 |
| `funds12/Isolation` | 0 | 7.29 | 4,951,524 | 0 | `a42b25ffa6a7f33b6c4a811ae3ab9d3368c828331dd4bdebded52e12e1f7ebf5` | 21 |
| `funds12/Step3Discharge` | 0 | 7.95 | 5,088,284 | 0 | `004df69f8ff3c12fc092fb1352613f38e4859253708b5e51c27388bc2bf8f726` | 6 |

## 4. `#print axioms` audit summary

All pure Poseidon2-24 and canonicality theorems (`EmptyRoots24.pair_empty_roots_24_eq_emptyNode`, `Poseidon24Ref.blockState_eq_permute24`, `Poseidon24Ref.permute24_pool_spec`, `Poseidon24Ref.merkle_node_compress_24_pool_match`, `Poseidon24Ref.pair_leaf_compress_24_pool_match`, `Poseidon24Ref.derive_deposit_salt_24_pool_match`, `Poseidon24Ref.note_commitment_24_pool_match`, `Poseidon24Ref.pair_forest_global_root_24_pool_match`, `Poseidon24Ref.append_one_24_pool_preserves_invariant`, `Poseidon24Ref.append_one_24_pool_root_canonical`, `Poseidon24Ref.verifier_afterstate_preserves_invariant`, `digest24_canonical_eq_true_of_canonical`, `decode_digest24_canonical_canonical`, `decode_pair_forest_deposit_w24_bounds`, `decode_pool_identity_v1_asset_can`, `decode_pool_v1_pair_forest_master_v1_asset_can`, `incrementalMerkleTree24_decode_root_canonical`, `pairForestTerminalResult24_decode_root_canonical`) depend solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (**measured**).

The Pool operation refinement theorems add only the Aeneas-generated Solana SDK external declarations invoked directly by each translated Pool function (**measured**):

- `compute_deposit_append_w24_refines_model`: 5 axioms (3 standard plus `solana_pubkey.Pubkey` and `AspisV2Pool.solana_pubkey.Pubkey.to_bytes`).
- `verify_return_data_w24_refines_model` and `verify_return_data_w24_preserves_frontier`: 8 axioms (3 standard plus `solana_hash.Hash`, `solana_pubkey.Pubkey`, `AspisV2Pool.solana_sha256_hasher.hashv`, `AspisV2Pool.solana_hash.Hash.to_bytes`, and `AspisV2Pool.solana_pubkey.Pubkey.to_bytes`).
- `as2d_deposit_link_refines_model`: 13 axioms (3 standard plus 10 `AspisV2Pool` account-borrow and PDA externals).
- `read_checkpoint_lanes_w24_refines_model` and `as2c_checkpoint_link_global_root_matches`: 14 axioms (3 standard plus 11 `AspisV2Pool` account-borrow, `data_len`, and PDA externals).
- All composed soundness and non-vacuity theorems (`funds11` and `funds12`): unchanged 84-axiom footprint (3 standard plus 81 pinned Solana SDK / Rust stdlib externals), zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero proposed rows in transitive closures verified by both [funds11/Isolation.lean](funds11/Isolation.lean) and [funds12/Isolation.lean](funds12/Isolation.lean) (**measured**).

## 5. Remaining obligations

The following obligations remain open outside this Pool Poseidon2-24 refinement pass before the overall Aspis V2 objective is established:

1. Discharging `E.Coupling` from the compiled Rust prover translation `AspisV2Prover/Funs.lean` (`6dd16b61`).
2. Discharging the ten cross-crate equalities in `JointExternalAgreement24`.
3. Proving correspondence between the compiled SBF ELFs (`72256713`, `48502802`) and their Aeneas translations (`323ccaad`, `5b6689ea`).
4. Replacing `Classical.choose` in `wireOffer` (`funds12/VariableRedirect.lean`) with a constructive parser inside `meter` or metering its exact cost.
5. Cross-transaction account-storage persistence linking `As2dExecution24.laneWrite` and `As2cExecution24.ckWrite` across arbitrary interleaved non-Pool transactions (which depends on deciding whether to adopt `ProposedNonPoolNoPoolOwnedForgeRow24`), together with SPL `PoolSpendScaleMatch` derivation and deciding whether to adopt `ProposedAsq2VerifierCpiRow24`.
6. Supplying a worst-case analytical compute-unit bound alongside the measured LiteSVM single-transaction figures.
