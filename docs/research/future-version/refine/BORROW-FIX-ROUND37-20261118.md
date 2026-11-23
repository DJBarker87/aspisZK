# Round 37 -- the V2 withdrawal joint witness: prefix chain, consistency tables, completion

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND37-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND37-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND37-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND37-20261118-evidence/AXIOMS.md).

Consumer: Layer 2, through `withdraw_layer2_with_debit25` (over `Statement25`). Items 1, 2 and 3 of the brief are proved: the prefix chain over `AccountsTwoLoader36`, the V2 consistency tables, and `withdraw_v2_witness35`. No suspension is lifted. Row E (`poolThenSomeUsize24`) stays a named premise of `Statement25`; here it is a premise of the witness and is used only to apply `withdraw_layer1_25`.

## Item 1: the prefix chain over the two-loader tuple

* `request_accounts37` (AspisV2Load37.lean:26) and `load_relative37` (72): `request_accounts19` and `load_relative22` with the master `MasterValueV2_36` (codec `master_codec_v2_36`) in place of `MasterValue12`, and no registry authority. Statement shape as before: over `Accounts19`; the two-loader tuple agrees with it on accounts 0, 1, 2, the only accounts the emitted load reads (`load_local20`, round 20).
* `token_plan37` (AspisV2Prefix37.lean:28): `token_plan21` over `AccountsTwoLoader36`, conclusion on the V2 master.
* `relative_prefix37` (115): `relative_prefix22` over `AccountsTwoLoader36`: the plain image precursors (V2 master image, request, checkpoint, lane, marker), and, from `ObsPrepare21` on the two-loader tuple, the successful load, the hints and the emitted `prepare_terminal_marker_v1`.
* Reused unchanged, since none of them reads account 9's owner: `load_local20`, `load_fields20`, `split_wire20`, `page_boundary20`, `layout_from_page20`, `marker_address21`, `marker_plan21`, `prepare_from_plan21`, `payer_corrected20` (accounts 5 and 6 are their `Accounts20` values), and the closed groups of round 25. `relative_load19`, `relative_layout_and_consistent20`, `relative_prepare_and_consistent21` and `token_plan21` were not cloned as such: the consistency tables of the prefix (`prefix_consistent21`) are generic in the tuple and are used as they are.

## Item 2: the V2 consistency tables

* `ObsTailConsistentV2_37` (AspisV2Consistency37.lean:93) and `tail_consistent_v2_37` (147): the `create_program_address` table has ten entries (six pool-program entries of the prefix, the V2 registry and entry derivations on the registry program, the two programdata derivations on the upgradeable loader); the `find_program_address` table is the single vault-authority entry; singleton tables for the two `Option.as_ref` observations of the V2 authentication and for the upgradeable loader id.
* `v2_create_seeds37` (66): the ten seed lists are pairwise distinct except the two programdata lists; `pd_seeds_equal37` (54): two programdata seed lists agree only with equal program bytes and equal bumps.
* `ObsConsistentV2_37` and `obs_consistent_v2_37` (AspisV2ObsConsistent37.lean:19, 45): `ObsConsistent21` with that tail and key/byte tables extended by the registry key, the upgradeable loader key and the two programdata keys.
* Key-distinctness conditions needed: none. Each is justified as follows. Entries 0 to 7 differ by their first seed constant or by their length, so no key comparison enters. The two programdata seed lists (length 2) can be equal only when the registry program bytes equal the verifier program bytes and the two stored bumps agree; in that case the two observed outputs must agree. The table theorem takes `hpd : registryBytes = bytes 9 → pdR = pdE` for this (determinism of a derivation: same seeds and same program, same output); it is not a distinctness assumption, and the witness satisfies it by its choice of programdata addresses. A distinctness hypothesis on the registry program, the Pool or the loaders would have been a convenience: none was needed, and the keys appear in the key/byte tables only through the proved injectivity of `to_bytes`.

## Item 3: completion and the joint witness

* `verifier_invoke_v2_37` (AspisV2Complete37.lean:67): `verifier_invoke22` with the upgradeable loader and `verifier_program_v2_36`.
* `ObsV2_37` (134), `VerifierConclusionV2_37` (25), `CompletedV2_37` (42): the V2 analogues of `Obs22`, `VerifierConclusion22`, `Completed22`, with `ObsRegistryV2_36`, `EntryValueV2_25`, the 320-byte entry image and `decode_verifier_registry_entry_v2`.
* `complete_observed_v2_37` (164): the round 22/25 execution tail over `AccountsTwoLoader36` and the V2 authentication: `obs_registry_auth_v2_36`, then `dispatch_v2_36`, `verifier_invoke_v2_37`, and the unchanged verify, settle, write, handler and antecedent stages.
* `CompletedV2Whole37` (AspisV2Witness37.lean:31), `relative_coherent_v2_37` (50) and `withdraw_v2_witness35` (180): `withdraw_v2_witness35` states, for the tuple `AccountsTwoLoader36` with the V2 master, registry and entry images: the key and byte tables, the decoded V2 images, `ObsConsistentV2_37` and `AllocationConsistent22` (proved before any observation is assumed), and, under the S2 borrow and clone rows and `ObsV2_37`, the completed execution together with `Layer1Conclusion25` obtained from `withdraw_layer1_25 thenRow`, and the checkpoint address.
* Hypotheses and their classes: PREMISES.md. Summary: adopted rows (`Fixed10`, `total`, candidate C as owner-adopted); deployment facts (`pool`, the legacy Token program and the verifier program differ; account keys distinct); tuple construction; domain conditions (nonzero keys including the upgradeable loader id, `delay ≠ 0`, `activation ≤ slot`, `hints.next_page = 0`); observation-model parameters (distinct guards and data handles); the named premise `thenRow` (row E); and, in the final implication, the S2 trusted SDK rows and the finite observations `ObsV2_37`. No distinctness of the registry program, the legacy loader, the upgradeable loader or the verifier key is assumed.
* Witness-chosen placeholder values: the two programdata addresses and the two hash fields (the registry program bytes and the verifier program bytes) and the two programdata keys. They are outputs of observed derivations chosen to satisfy the premises; they are not claims about the real derivation.

What is not established: the verifier's own acceptance; other execution kinds; satisfiability of `ObsV2_37` by an actual run (only its finite tables are shown consistent, as in the V1 chain); row E; the withdrawal VAULT-CONS lift (needs row E).

## Validation

Source revision of every compile: `c5a9abf77c9`, with the per-module hashes in COMPILES.json. Environment: X21, pin 25693841f3e, the lane overlay first and the read-only overlays after it (ordered list in LEAN-PATH.txt). Six new modules with exit-0 receipts: `BFIX37-AspisV2Load37-01`, `BFIX37-AspisV2Prefix37-01`, `BFIX37-AspisV2Consistency37-02`, `BFIX37-AspisV2ObsConsistent37-01`, `BFIX37-AspisV2Complete37-02`, `BFIX37-AspisV2Witness37-01`. Each compile used the capped slot: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and a 7000 MiB limit. Peak RSS across the cited attempts 5,578,852 KiB; swap 0; wall time at most 8 s. Failed attempts, not cited: `AspisV2Consistency37-01` (a simp on a slice equality left a dependent-elimination failure, and the byte argument of `key_bytes_injective14` was the wrong programdata address; replaced by the `Slice.eq_iff` route and `pdR`), `AspisV2Complete37-01` (default heartbeat limit reached by three `tauto` membership proofs of 3 to 4 s each, and a leftover `MasterValue12` in one simp list; replaced by `nz_subset37` and `MasterValueV2_36`, no raised limit). Ten diagnostic compiles of scratch modules (not committed; one used a raised heartbeat limit and a profiler to locate the `tauto` cost) are not cited. Reused unchanged: all earlier BORROW-FIX, POOL-HASH and round 35 and 36 object files. No package-wide build, concrete tree or hash normalisation, or adversarial or runtime suite was run. No raised limit in any committed file.

## Handoff

Established: `load_relative37`, `relative_prefix37` (item 1); `ObsTailConsistentV2_37` with `tail_consistent_v2_37` and `obs_consistent_v2_37` (item 2); `complete_observed_v2_37` and `withdraw_v2_witness35` (item 3). Retained: row E as a named premise; `Option.as_ref` as an observation at the tuple's own arguments. Added: the V2 hypotheses of PREMISES.md (`hdelay`, `hslot`, the loader-id nonzero fact). Remaining blocker: none for the V2 witness itself; the open items are those of the "not established" list above. Next deliverable: the owner's answer on row E, then the withdrawal VAULT-CONS lift.

landing check exits 0.

Status: target not yet established.
