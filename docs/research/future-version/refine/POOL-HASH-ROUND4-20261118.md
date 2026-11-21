Consumer: the thirteen `Closed22c` computation hypotheses of BORROW-FIX's relative **withdrawal** witness `relative_whole_and_consistent22c` (`AspisWithdrawCoherentWitness22.lean:25`). The exact bundle is `ClosedLoad19 ∧ ClosedMarker21 ∧ RegistryImagesGoal21 ∧ ClosedValues22c ∧ WithdrawalWireTagGoal22`.

| Unchanged target | Status | Theorem |
|---|---|---|
| `WithdrawalRequestBoundedGoal18` | proved under adopted `poolSliceArrayNe` | [`withdrawal_request4`](../lean/refine/AspisPoolHashWithdrawalRequest4.lean#L35) |
| `HintSplitGoal18` | proved | [`hint_split4`](../lean/refine/AspisPoolHashHint4.lean#L9) |
| `CheckpointCodecGoal18` | proved under adopted `poolSliceArrayNe` | [`checkpoint_codec4`](../lean/refine/AspisPoolHashCheckpointCodec4.lean#L33) |
| `InvariantFrontierGoal19` | proved | [`invariant_frontier4`](../lean/refine/AspisPoolHashInvariantFrontier4.lean#L65) |
| `MarkerEncodingGoal18` | proved | [`marker_encoding4`](../lean/refine/AspisPoolHashMarkerEncoding4.lean#L8) |
| `MarkerPackGoal18` | proved | [`marker_pack4`](../lean/refine/AspisPoolHashMarkerPack4.lean#L31) |
| `RegistryImagesGoal21` | FALSE under adopted `poolSliceArrayNe` | [`registry_images_false4`](../lean/refine/AspisPoolHashRegistryFinding4.lean#L56) |
| `WithdrawalResultValidationGoal22` | proved under adopted `poolOptionU64Eq18` | [`withdrawal_result_validation4`](../lean/refine/AspisPoolHashWithdrawalValues4.lean#L28) |
| `NextLaneRowGoal18` | proved under adopted `poolOptionU64Eq18` | [`next_lane4`](../lean/refine/AspisPoolHashNextLane4.lean#L59) |
| `AuthenticatedLanePositiveGoal22` | proved | [`authenticated_lane4`](../lean/refine/AspisPoolHashAuthenticatedLane4.lean#L20) |
| `ResultEncodingGoal18` | proved | [`result_encoding4`](../lean/refine/AspisPoolHashResultEncoding4.lean#L36) |
| `TerminalResultCodecGoal18` | proved under adopted `poolSliceArrayNe` | [`terminal_result_codec4`](../lean/refine/AspisPoolHashTerminalCodec4.lean#L8) |
| `WithdrawalWireTagGoal22` | proved | [`withdrawal_wire_tag4`](../lean/refine/AspisPoolHashWireTag4.lean#L9) |

Twelve unchanged propositions are proved: seven without a behaviour-row hypothesis and five under their own named adopted row. One proposition is false under its adopted row. No target is left unclassified. `proved_targets_withdraw4` supplies the twelve proved propositions. `closed_targets_withdraw4_impossible` proves that the unchanged whole bundle cannot be supplied under `poolSliceArrayNe`.

## Registry obstruction and exact corrected domain

`Registry21 master authority binding bump` sets `minimum_activation_delay_slots := 0`. `registry_zero_delay_rejects4` compiles the exact emitted validator result `InvalidActivationDelay` for every nonzero master/authority/binding and every bump. The concrete counterexample used by `registry_images_false4` supplies `OneBytes18` to all six byte bindings and zero bumps; all stated nonzero premises hold. `registry_decode_valid4` proves that every successful registry decoder result passed that same validator. Consequently there is no 128-byte image of the demanded registry value; the entry image cannot repair this clause.

The pinned Rust fails there too. At pin `25693841f3e`, `crates/aspis-statement/src/pool_v1/verifier_registry.rs`, `validate_verifier_registry_v1` rejects `minimum_activation_delay_slots == 0` with `InvalidActivationDelay`; `decode_verifier_registry_v1` calls that validator. This is a false witness computation target, not a claim that the program rejects every withdrawal.

The corrected value is explicitly named `RegistryDelay4`; the original target and value are retained. `registry_images_largest_domain4` proves the exact two-image domain, retaining `RegistryEntry21` unchanged: for all stated nonzero byte bindings, bumps and `delay : U64`, both demanded images exist **if and only if** `delay ≠ 0`. `registry_delay_decode4` also gives the exact zero-delay rejection on the constructed image. These statements do not add a computation-success hypothesis or a new trust row.

The precise unmet consumer hypothesis is `Closed22c.2.2.1 : RegistryImagesGoal21`. Work continued after its refutation. All twelve other targets compiled. `closed_targets_withdraw4` is unavailable because this one unchanged hypothesis contradicts its adopted row; the compiled obstruction theorem records that fact.

## Statements, hypotheses and scope

[Exact consumer definitions and domains](POOL-HASH-ROUND4-20261118-evidence/TARGETS.md) reproduce all thirteen propositions, their plain value constructors, and the Closed conjunctions. [Full theorem statements and source locations](POOL-HASH-ROUND4-20261118-evidence/STATEMENTS.md) cover every new theorem, with module SHA256 values. The source-to-consumer connection is direct type assignment to the unchanged named propositions; no quantifier, carrier, output or caller domain was weakened in the twelve discharges.

All results here are local source-helper computation/refinement facts about the pinned emitted Pool code. They establish success, byte-image inverses, ranges, or the exact stated comparison/validation results. They are not model security theorems, a complete Layer 1 withdrawal theorem, or a deployed-execution existence result. The generic helpers expose their subcall/domain premises in their full statements; those premises are derived in the final target proofs.

The only behaviour hypotheses used by the target discharges are `AspisContracts.CoreArraySliceOps.poolSliceArrayNe` and `AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18`, exactly where the consumer proposition names them. The latter is adopted by owner decision 19 November item 14. Items 12 (key bytes), 13 (account separation) and 15 (u32 reverse bits) are adopted but introduce no premise into these plain computation proofs. The field-word iterator adoption of 18 November item 11 and the accepted hash/permutation work remain reused predecessor evidence.

The corrected registry theorem retains the original nonzero-byte premises and adds an explicit delay parameter with its necessary-and-sufficient nonzero domain. Its full iff statement is in STATEMENTS.md. The whole-bundle obstruction takes the adopted byte-comparison row explicitly. No new axiom, behaviour row, SDK observation, platform-width assumption or hidden successful-handler premise is introduced.

Out of scope: the environment part of the deposit witness (BORROW-FIX lane); the three SDK-bearing parser targets; identification of the emitted hash with mathematical Poseidon2; collision resistance; and the later, separate known-answer comparison. The withdrawal environment, Layer 1 Statement22 proof and deployed runtime join are also outside these computation discharges.

## Proof shape and reused evidence

The invariant frontier reader, authenticated shape scan and writers use bounded symbolic one-step lemmas and decreasing invariants. The authenticated shape scan is equated to the round-3 scan. Marker packing proves each masked byte is below 128 and preserves that invariant through its three bounded loops. The checkpoint writer/reader joins eight symbolic U64 byte blocks. Result-codec transport reuses the accepted verifier-to-Pool image theorem after proving reverse success transport; it does not identify hashes or invoke a verifier-reason assumption.

The 21-digest empty table is not evaluated here. Its construction/chain proof and canonicality are reused from round 3 (`fixed_table_constructed3`, `fixed_pair_empty_chain3`, `empty_roots_success`); the new proofs use named table-return and lookup facts. No tree-level loop, whole codec or table computation is discharged by a decision procedure. The remaining literal decisions are small scalar domains and tags.

Accepted predecessor receipts are reused: [round 1](POOL-HASH-ROUND1-20261118-evidence/COMPILES.json), [round 2](POOL-HASH-ROUND2-20261118-evidence/COMPILES.json), [round 3](POOL-HASH-ROUND3-20261118-evidence/COMPILES.json), and the [BORROW-FIX round-22 consumer](BORROW-FIX-ROUND22-20261118-evidence/COMPILES.json). The lead reviews of POOL-HASH rounds 1–3 and BORROW-FIX round 12 were read with the unchanged sixteen-goal inventory and its dependency census.

## Validation

Merged `origin/future-version` first, reaching `256e241037070baa14d28dee8b605eb20c89530b`; the subsequent required merge of `origin/aspis/borrow-fix-20261118` was already contained. Both completed without conflicts. Compilation source revision is that merged base plus the per-module source hashes. The other lane's worktree was not used or modified.

X21 pin `25693841f3e`. Installed Pool Funs SHA256 `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`; Types SHA256 `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`, rechecked before use. The lane's own X21 overlay precedes the read-only BORROW-FIX overlay and reference roots. The copied runner/reference setup uses this lane directory. [Ordered relative LEAN_PATH](POOL-HASH-ROUND4-20261118-evidence/LEAN-PATH.txt), SHA256 `879dbbb09edf93b022701af5636d5da09834f5e615116731f9b7267efd9c40c0`.

Forty-six new modules have source-hash-matching exit-0 receipts, including each target individually, the twelve-target bundle/obstruction, and the final audit. [COMPILES.json](POOL-HASH-ROUND4-20261118-evidence/COMPILES.json) records all 96 attempts. Every compile used the capped slot: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one lane job at a time; Lean used one worker and a 7000 MiB limit. Peak RSS across attempts was 4805084 KiB (about 4.58 GiB), swap zero. No resource limit was raised and no memory-killed job occurred.

`PHASH4-registryimage-01` and `-02` hit the ordinary heartbeat limit during an attempted definitional equality in a constructor tactic. The replacement uses explicit conjunction holes before the named symbolic projections (`-03`, exit 0). Other failed attempts were focused elaboration/glue corrections, retained with their source hashes. The first hint attempt encountered missing reference links; the environment was corrected before retrying. Two connection failures occurred before compile launch. `PHASH4-authlane-04` was a redundant compile caused by misreading receipt order; `-03` is the first matching successful receipt. No unchanged regression was otherwise replayed.

The final [axioms audit](POOL-HASH-ROUND4-20261118-evidence/AXIOMS.md), `PHASH4-withdrawaudit-02`, exits 0 and prints all 88 new theorem closures. Only `propext`, `Classical.choice`, `Quot.sound` and the two mapped pinned external declarations occur. The earlier audit attempt included one predecessor theorem under the wrong namespace; its corrected declaration list is compiled in the final audit. Raw logs remain under this lane's receipts directory on the build host.

Mac free space was above 5 GiB before both merges and each commit.

## Handoff

Established: the twelve unchanged positive computation targets, the unchanged registry target's refutation under its row, the exact corrected two-image domain, and the whole Closed-bundle obstruction. Retained assumptions: only the consumer's named adopted rows and stated plain input domains. Validation ran on every new module and the final axioms audit; accepted predecessor objects and receipts were reused.

Remaining blocker: BORROW-FIX's `Registry21` value has zero activation delay. Next deliverable: a new BORROW-FIX witness using a positive delay, applying `registry_images_largest_domain4` and the twelve discharged targets. No whole withdrawal or security suspension is lifted here.

landing check exits 0.

Status: target not yet established.
