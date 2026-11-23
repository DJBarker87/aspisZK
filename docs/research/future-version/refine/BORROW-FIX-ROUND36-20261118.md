# Round 36 -- the V2 withdrawal: master codec, two-loader tuple builder, V2 observations and dispatch

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND36-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND36-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND36-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND36-20261118-evidence/AXIOMS.md).

Consumer: Layer 2, through `withdraw_layer2_with_debit25` (over `Statement25`); this round continues the V2 branch of round 35. Items 1 to 3 of the brief are proved; item 4, `withdraw_v2_witness35`, is not built. No suspension is lifted. Row E (`poolThenSomeUsize24`) stays a named premise of `Statement25` and is not used here.

## Item 1: the master codec for the V2 policy (AspisV2Master36.lean)

* `policyV2Bytes36` (line 20) is the 104-byte policy image with flags 3 and an all-zero authority. `policy_v2_encode36` (25) and `policy_v2_decode36` (71): the emitted `encode_verifier_policy_v1` and `decode_verifier_policy_v1` map `PolicyV2_35 registry binding` to that image and back.
* `masterValueV2_36` (88) and `MasterValueV2_36` (96): the master with all lanes initialised, no checkpoint, and the V2 policy; the second has the argument shape of `MasterValue12` without the authority.
* `master_v2_valid36` (100), `master_v2_encode36` (117), `master_v2_decode36` (163): the emitted master validator, encoder and decoder. The master image is `masterBytes3` of the round 3 codec with the policy component replaced; the header, identity, sequence and zero-scan lemmas of round 3 are reused unchanged, since they are generic in the policy bytes.
* `master_codec_v2_36` (200): `∃ bytes, encode_pool_v1_pair_forest_master_v1 (MasterValueV2_36 ...) = ok (Ok bytes) ∧ decode_pool_v1_pair_forest_master_v1 (to_slice bytes) = ok (Ok (MasterValueV2_36 ...))`, the V2 analogue of `MasterCodecGoal12`, under `poolSliceArrayNe`, nonzero bindings and a canonical asset id.

This is a source-helper theorem about the emitted codec. It does not touch the withdrawal load, plan, settlement or write stages.

## Item 2: the two-loader tuple builder (AspisV2Accounts36.lean)

`AccountsTwoLoader36` (line 18) is `Accounts22` (which is `Accounts19` with the round 20 and round 22 owner corrections) with exactly one change: account 9, the selected verifier program, has owner `upgradeable`; account 15, the Token program, keeps owner `loader`. `two_loader_key36` and `two_loader_data36` (simp lemmas): keys and opaque data handles are those of `raw`. `two_loader_verifier36` (36): account 9 has the upgradeable loader as owner, is executable, not signer, not writable. `two_loader_token36` (43): account 15 has owner `loader`. `two_loader_other36` (50) and `two_loader_nine36` (57): every other account equals its `Accounts22` value, and account 9 differs only in the owner. `two_loader_metadata36` (64): the transport, registry and entry account metadata used by the dispatch and authentication theorems.

## Item 3: V2-typed images and observations, and the dispatch theorem (AspisV2Dispatch36.lean)

* `FullImagesV2_36` (26): the cell images with the 256-byte registry image at account 7 and the 320-byte entry image at account 8.
* `ObsRegistryV2_36` (30): the observation-class premises of `registry_auth_v2_35`, each at the tuple's own arguments. `obs_registry_auth_v2_36` (58) shows they feed `registry_auth_v2_35` unchanged.
* `authenticate_v1_v2_36` (90): for the V2 policy the entry point `authenticate_verifier_selection_v1` equals `authenticate_verifier_selection_v2`.
* `matches_owner_v2_36` (103): `matches_verifier_owner` of `AuthSelectionV2_35 ...` returns `true` for an owner whose bytes are the selection's loader; `matches_v2_36` (115): `matches` returns `true` on the selection's own bindings.
* `verifier_program_v2_36` (125): the emitted `require_verifier_program` accepts account 9 when its owner is the upgradeable loader.
* `dispatch_v2_36` (138): the emitted `plan_pair_forest_terminal_dispatch_v1` returns `Ok (Dispatch22 a image)` for the V2 policy, given the V2 authentication result. Account 9 passes `matches_verifier_owner` with owner the upgradeable loader, the owner check of finding 1 of round 35.

Observation: no distinctness of the two loader ids is needed. The emitted `supported_loader` returns true when the owner equals either id, so the dispatch proof does not use the legacy id beyond its constant value.

## Item 4: not built

`withdraw_v2_witness35` is not built. What remains, from reading the round 22 to 25 chain:

1. The prefix, preparation and token-plan stages (`relative_load19`, `relative_layout_and_consistent20`, `relative_prepare_and_consistent21`, `token_plan21`, `payer_corrected20`, `relative_prefix22`) are stated over the builder `Accounts22` and its `Accounts19`/`Accounts20` layers. Their statements and observation tables mention the tuple `a`, so they do not transfer to `AccountsTwoLoader36` by a congruence; they have to be cloned over the two-loader builder. The proofs unfold the builder, and the only account whose owner differs is 9.
2. The consistency tables are not generic in the registry observations. `ObsTailConsistent21` (AspisWithdrawTailConsistency21.lean:65) fixes the `create_program_address` table at eight V1 seed lists and the `find_program_address` table at three, with the injectivity lemmas `full_create_injective21` and `full_find_injective21`. The V2 branch observes four different `create_program_address` values (registry address, entry address, two programdata addresses) on the registry program and the upgradeable loader. A V2 table has to add these four entries to the `create_program_address` table and prove that no entry collides with an existing one; that needs distinctness of the registry program key and the loader key from the pool key and from each other, which the V1 chain does not carry. These are new deployment conditions to be stated and satisfied by the witness.
3. `Completed22`, `complete_observed25`, `relative_coherent25` and `relative_whole_and_consistent25` take the V1 value of the registry (`ri : Array U8 128`, `ei : Array U8 192`, `RegistryEntry21`, a nonzero authority) and `MasterValue12`; they have to be cloned with `MasterValueV2_36`, `ObsV2` (this round's `ObsRegistryV2_36` in place of `ObsRegistry22`), `FullImagesV2_36`, `dispatch_v2_36` and `obs_registry_auth_v2_36`. `withdraw_layer1_25` itself covers both branches and is not changed.

No unsatisfiability was found; none of the premises of this round contradicts another.

## Validation

Source revision of every compile: `81681ed67f8`, with the per-module hashes in COMPILES.json. Environment: X21, pin 25693841f3e, the lane overlay first and the read-only overlays after it (ordered list in LEAN-PATH.txt). Three new modules have exit-0 receipts: `BFIX36-AspisV2Master36-03`, `BFIX36-AspisV2Accounts36-01`, `BFIX36-AspisV2Dispatch36-04`. Each compile used the capped slot: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and a 7000 MiB limit. Peak RSS across the cited attempts 4,811,020 KiB; swap 0; wall time at most 6 s. Failed attempts, not cited: `AspisV2Master36-01` and `-02` (missing namespace opening, the `spec_result` helper), `AspisV2Dispatch36-01` to `-03` (missing namespace openings, the flag test, and a simp that unfolded the selection before the owner fact applied; replaced by `matches_v2_36`). Reused unchanged: all earlier BORROW-FIX and POOL-HASH object files. No package-wide build, concrete tree or hash normalisation, or adversarial or runtime suite was run. No raised limit.

## Handoff

Established: the master codec for the V2 policy (`master_codec_v2_36`); the two-loader tuple builder with account 9 under the upgradeable loader and account 15 under the legacy loader; V2 images and observations, `authenticate_v1_v2_36`, `matches_owner_v2_36`, `verifier_program_v2_36` and the dispatch theorem `dispatch_v2_36`. Retained: row E as a named premise of `Statement25`; `Option.as_ref` as an observation at the tuple's own arguments. Not established: `withdraw_v2_witness35`. Remaining blocker: the three clones of Item 4 above, chiefly the V2 consistency table with its new distinctness conditions. Next deliverable: the V2 `ObsTailConsistent` and `obs_consistent` over `ObsRegistryV2_36`, then the cloned prefix chain over `AccountsTwoLoader36`, then `Completed`, `coherent` and `joint` theorems.

landing check exits 0.

Status: target not yet established.
