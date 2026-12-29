# V2-PIN-8 prover arithmetic refinement (`nkwallet/arith`)

We proved arithmetic refinement for the split-nullifier-key V2-PIN-8 prover translation `AspisV2ProverPin8` (raw Lean digest `4c82b27d4839475d8a8e041fbf8692b73ac4158e65922317a32e75b611956565`) across 26 Lean 4 modules compiled singly with zero `sorry` and zero axioms outside the 86-name baseline in `docs/v2-128/auditfix/axioms-pin6.tsv`. Under the split-key geometry of `V2Model.NK` (`215` active rows, `809` inactive rows, `D` balancing row `960` at coefficient index `15`, `139` copy links, `8,246` relation-free base draws, and the `27`-byte domain tag `v2-f5h-a2t-gaff-b21-q21-nk1`), the headline theorem `V2.NKWallet.Arith.attempt_nk_open_refines_wire` gives that for any random oracle `H : MultiRho3.Hash`, the hash-abstracted attempt function `_root_.OpenHash.AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt (host H) (fast H)` either aborts with `Err Rejected` or `Err Transcript` or outputs the exact `65,372`-byte wire proof characterised by `AttemptWireOk`. We discharged all 13 value-only Rust standard-library contracts unconditionally through `ArithStdLib.lean`, and kept heap allocation success and `SharedLoPoints.new` construction inside the explicit named premise `HonestDeviceAllocationsNK` with no allocation axioms. In `OrderedBound15NK` and `ClientTenBound15NK`, we proved conditional campaign composition over the shared `MaskInterfaceNK` and `JoinInterfaceNK` records, giving the split-key privacy bound `D_NK n r + 1 / 2^211 <= 620901 / 10^45 + 1 / 2^211` once instantiated with the parallel `mask` and `join` lanes.

## Scope of the PIN-7 to PIN-8 translation delta

The types module `AspisV2ProverPin8/Types.lean` is byte-identical to the V2-PIN-7 prover translation `AspisV2Prover/Types.lean`, and over 1,280 definitions in `AspisV2ProverPin8/Funs.lean` are semantically unchanged. Only 12 definitions change between PIN-7 (`16506334`) and PIN-8 (`4c82b27d`), together with two added Poseidon schedule constants (`AUTH_DOMAIN`, `OWNER_TWEAK`) and one removed spend constant (`DOMAIN_OWNER_KEY`). Logical rows `0` and `59` become active in `ACTIVE_ROW_MASKS_24`, reducing the inactive row count from `811` to `809` and shifting the first inactive balancing row selected by `derive_balanced_d_loop` from `0` to `960` (bit-reversed index `15`). The copy-constraint table gains link `138` (bringing the count from `138` to `139`), `Selectors24.active` and the tag arrays reflect the `215` active rows and `278` tag entries, `add_schedule_lanes_24` switches blocks `0`, `3`, `25`, and `26` to split-key authentication and nullifier-key lanes, `DOMAIN_TAG` changes its final three bytes to `nk1`, `ranks_joint_g` enforces `na = 215#i32`, and the point-weight inactive masks drop rows `0` and `59`.

Because we proved every unchanged helper equal to its PIN-7 counterpart bottom-up in `ProverLeafNK.lean`, we transported unchanged sub-calls by exact equality throughout the stack and re-proved only the arithmetic and transcript stages affected by the 12 modified definitions.

## Proof architecture across the 26 modules

We organised the stack into six layers that compile independently inside a `6 GiB` high / `8 GiB` max / zero-swap cgroup.

### Unchanged leaves and shared lane interfaces

In `ProverLeafNK.lean`, we proved `AspisV2ProverPin8.<f> = AspisV2Prover.<f>` across all unchanged dependencies reachable from the prover attempt, certificate builder, replay reader, public-bytes encoder, and `SharedLoPoints.new`. In `ArithInterfaceNK.lean`, we declared the two interface structures `MaskInterfaceNK` and `JoinInterfaceNK` (together with `HonestDeviceAllocationsProverNK`) shared with the `mask` and `join` lanes documented in `docs/v2-128/nkwallet/INTERFACE.md`.

### Balanced helper polynomials and hiding noise

In `ArithBalancedNK.lean`, we defined the physical-row inactivity predicate `inactivePhysNK` for PIN-8, proved `inactiveBoolNK_iff_mask_nk` against `V2Model.NK.Rank.inactiveBoolNK`, proved `derive_balanced_d_loop_eq_960` confirming that the balancing loop selects logical row `960` at coefficient index `15`, refined `inactive_sum_f` over the `809` inactive rows, and proved exact refinement for `derive_balanced_d` and `derive_balanced_h_padding` (`derive_balanced_d_exact_nk` and `derive_balanced_h_padding_exact_nk`). In `ArithNoiseNK.lean`, we defined `cleanRowsNK` and `freeMapNK`, keeping all `8,246` `isFreeCell` draws fixed while balancing physical row `1023` over the `809` inactive rows, and proved `apply_hiding_noise_24_nk_refines`. In `ArithModelBalanceNK.lean`, we proved `hiding_noise_matches_model_nk`, aligning the trace noise distribution with the mathematical hiding model.

### Split-key selectors, terminal evaluation, copy helper, and point weights

In `SelectorsActiveProverNK.lean`, we refined `AspisV2ProverPin8`'s `Selectors24.active` to `V2.Sound.IOP.Payment.NKCopy.activeAtNK`. In `ProverBlocksNK.lean`, we refined `add_schedule_lanes_24` and `semantic_packed_24` onto `V2Model.NK.AirNK`, covering the split-key authentication and nullifier-key schedule blocks. In `ProverCopyNK.lean`, we refined `evaluate_pair_with_selectors_24` across all `139` copy links and proved `terminal_f5w24_nk_refines` matching `V2.Sound.IOP.Payment.NKCopy.atPointNK` and `activeAtNK`. In `CopyHelperProverNK.lean`, we refined `build_copy_helper_f5w24` under the `139`-link table, and in `PointWeightsProverNK.lean` we refined `PointWeightsF5W24.raw`, `dual_raw_g`, and `inactive_sum_g` over the `809` inactive rows.

### Rank guards and algebraic gates

In `HidingRankProverNK.lean`, we refined `AspisV2ProverPin8.f5w24_rank.ranks_joint_g` (`na = 215#i32`, `ns = 280#i32`) and `hiding_rank_f5` to the split-key joint matrix rank predicate (`ranks_joint_g_nk_refines`, `hiding_rank_f5_nk_refines`). In `RankGuardsProverNK.lean`, we refined `trace_guard_w24` via the `freeMapNK` decomposition (`trace_rank_decomposition_nk`, `trace_guard_w24_nk_refines`). In `ArithGatesNK.lean`, we proved equivalence between the Rust rank guards and the mathematical predicates `V2Model.NK.Rank.fourNK` and `rank12NK` (`rank12NK_iff_freeColTraceRankNK`, `trace_guard_iff_rank12_nk`, `hiding_rank_iff_joint_nk`).

### Stage checkpoints, sumcheck, opening, attempt, and verifier replay

In `ArithPublicBytesNK.lean`, we transported `PairForestTerminalStatement24.encode_public_bytes` decoding (`payment_public24_valid_of_encode_public_bytes_nk`, `public_bytes_decode_nk`). In `CheckpointsNK.lean`, we defined the five monadic attempt checkpoints `beforeHelpersNK`, `beforeSumNK`, `beforeOpeningNK`, `beforeCertNK`, and `beforeReplayNK`, and in `ArithGateSplitNK.lean` we proved the exact bind-decomposition identities `attemptNK_eq_bind_beforeHelpersNK` and `commitHelpersNK_eq_bind_beforeOpeningNK`.

In the six driver modules, we refined the translated execution pipeline directly under `V2.ProverRefine4.OraclePair` (`DigestSpec` and `FastOracle`, without restricting the oracle to `sha256Real`) using `pin8DomainTagBytes`:

1. In `SumcheckDriverProverNK.lean`, we proved `prove_sumcheck_f5_nk_refines` under `TerminalF5W24SpecNK`.
2. In `CommitHelpersProverNK.lean`, we defined `semInitStateNK` and `realTraceNK`, and proved `commit_helpers_nk_refines_to_prove_opening` through base-trace and helper commitments.
3. In `CertProverNK.lean`, we proved `build_certificate_and_hints_f5_nk_refines` and `append_paths_nk_refines` for the Merkle certificate and authentication paths. Splitting certificate refinement out of `OpeningProverNK.lean`, together with proving loop-body equalities before unfolding `Aeneas.Std.WP.loop`, eliminated the term-expansion bottleneck that exceeded the `8 GiB` scope in an earlier combined proof attempt.
4. In `OpeningProverNK.lean`, we defined `ReplayAtNK` and proved `prove_opening_nk_refines` through sumcheck, out-of-domain openings, folding, queries, and verifier replay.
5. In `AttemptProverNK.lean`, we proved `prove_f5w24_attempt_nk_refines_to_commit_helpers` and the full single-attempt wire theorem `prove_f5w24_attempt_nk_refines_wire`.
6. In `ReplayProverNK.lean`, we proved `read_state_f5_with_slices_nk_refines` and `from_proof_nk_refines` for the verifier-side proof reader under `pin8DomainTagBytes`.

### Hash abstraction, decision coupling, and campaign bounds

In `ArithGeneraliseNK.lean`, we ran `V2.NKWallet.Arith.abstractHashNK` over the complete attempt, commit, opening, checkpoint, and replay theorems, abstracting both `aspis_prover.host_hashv` and `speed_kernels.sha256_fast.sha256` into explicit parameters and discharging `_root_.OpenHash.V2.ProverRefine4.OraclePair` for any `H : MultiRho3.Hash` via `openOraclePairNK`. In `ArithDecisionNK.lean`, we defined `openPinnedNK` and `HonestDeviceAllocationsNK`, discharged all 13 value-only Rust standard-library contracts via `ArithStdLib.lean` in `openPinnedAt11_of_alloc_nk`, proved `shared_lo_points_inv_of_new_nk`, `trace24WF_and_rawRows_of_client_nk`, and `terminal_f5w24_nk_spec_of_ok`, and proved the headline single-attempt theorem `attempt_nk_open_refines_wire` without importing the superseded PIN-7 `ArithDecision` module.

In `OrderedBound15NK.lean`, we proved `ordered_aligned_real_wallet_nk` and `ordered_discrepancy_eq_zero_nk` under `R3.FieldOrder.layout`, and in `ClientTenBound15NK.lean` we proved `clientTenNK`, bounding the adaptive campaign distance against the ideal split-key simulator by `D_NK nMax r + 1 / 2^211 <= 620901 / 10^45 + 1 / 2^211` for any instantiation of `MaskInterfaceNK` and `JoinInterfaceNK`.

## What remains outside this lane

Discharging the retained `WalletCodeNK.matching` (`KeyTapeMatchingNK`) and `WalletCodeNK.drive_close_tape` fields in `docs/v2-128/nkrefine/WalletCodeNK.lean` requires instantiating the two interface structures declared in `ArithInterfaceNK.lean`:

1. The `mask` lane (`docs/v2-128/nkwallet/mask/`) supplies `MaskInterfaceNK`, porting the balanced-masking probability model (`B12` / `Model12` / `Compare15`) onto the `809`-inactive-row, `2,362`-spare-column, `D`-row-`960`, `139`-link, `pin8DomainTagBytes` geometry with bound `V2Model.NK.Privacy.D_NK n r <= 620901 / 10^45` and producing `KeyTapeMatchingNK`.
2. The `join` lane (`docs/v2-128/nkwallet/join/`) supplies `JoinInterfaceNK`, porting `join10` and `proof..proof9` onto `AspisV2ProverPin8` and `AspisV2ClientPin8`, connecting `AttemptProverNK` and `ArithDecisionNK.attempt_nk_open_refines_wire` into `arithmeticNK`, `stagesNK`, `campaignNK`, and the client driver bridge to `WalletCodeNK`.

## Measured build evidence and axiom audit

All 26 Lean modules under `docs/v2-128/nkwallet/arith/` were compiled individually on `BUILD_HOST` using `lake env lean -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, reusing the read-only PIN-7 object caches through `LEAN_PATH` and writing fresh `.olean` outputs to a private scratch directory. Exact per-module exit codes, wall times, peak RSS measurements, swap counts, SHA-256 source digests, and `#print axioms` lists are recorded in `docs/v2-128/nkwallet/arith/runs.tsv`.

Across all 26 measured runs, every module exited with status `0` and `0` swaps, cumulative wall time was `489.35 s`, and peak RSS reached `6,896,792 KiB` (`6.58 GiB`, in `HidingRankProverNK`). Across every `#print axioms` output in all 26 logs, `20` distinct axiom names appear, all strictly within the `86`-name baseline in `docs/v2-128/auditfix/axioms-pin6.tsv`. In the hash-abstracted headlines of `ArithGeneraliseNK` and `ArithDecisionNK`, `19` baseline names appear (three Lean core axioms and 16 Rust external type, allocator, and comparison declarations from the PIN-6 baseline), with `aspis_prover.host_hashv`, `speed_kernels.sha256_fast.sha256`, `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` absent.

We committed the generator scripts alongside the Lean modules (`gen_prover_leaf.py`, `gen_hiding_rank_nk.py`, `gen_rank_guards_nk.py`, `gen_checkpoints_nk.py`, `gen_sumcheck_driver_nk.py`, `gen_commit_helpers_nk.py`, `gen_cert_and_opening_nk.py`, `gen_attempt_prover_nk.py`) so that every generated file can be reproduced deterministically from the pinned repository sources.
