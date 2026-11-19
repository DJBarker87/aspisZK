Consumer: Layer 2, through `deposit_layer2_plug11`; the withdrawal consumer is `withdraw_layer2_with_debit18`.
not decided — `VerifierContinuationBoundary21` remains unproved on the common tuple, at `plan_pair_forest_terminal_dispatch_v1` followed by `verify_terminal_v1`. No `HandlerSuccess` or whole `WithdrawAntecedent18` is established.

# Round 21

The exact open statement is in `lean/refine/AspisWithdrawNextBoundary21.lean:51`: existence of a dispatch and verified result for those two actual emitted calls, using the SAME `Accounts20`, loaded inputs, retained checkpoint and SamePage layout. It is an open target, not a hypothesis of the new joint witness, and is excluded from Closed and Obs. The next-lane and late statement paths also require the still-unadopted candidate C at the two exact sites below. There is no compiled equal-arguments/different-results conflict, so no UNSATISFIABLE result is claimed.

## Common tuple and stage results

`relative_prepare_and_consistent21`, strengthened by `relative_prepare_tail21`, reuses `relative_layout_and_consistent20` unchanged. One `Accounts20` tuple retains all 17 supplied keys and data handles. The key representations are selected before Closed and Obs. The same request, master, checkpoint and lane are retained, including the checkpoint's master/deployment/sequence/anchor bindings and stored-bump CREATE returning account 1. The 8256-byte page has that lane's root; the stored page hint returns account 3; `next_page = 0` selects the actual SamePage guard.

The common images have real widths: request 320 bytes plus four hint bytes on the wire, master 384, checkpoint 192, lane 768, page 8256, marker 208, mint 82 and each Token image 165. Role 14's image is empty. Other roles retain background images. The local registry/entry targets use 128/192 bytes; the local return-buffer construction uses 792. Those local verifier-related images are not yet joined to the common execution.

| Stage | Compiled result and exact extent |
|---|---|
| marker address and consumption | `marker_address21`, `marker_relative21`: canonical zero nullifier, actual SHA input slices, hashv/to_bytes, packed ASCII seed, UTF8 of that SAME seed, create_with_seed to key 4, encoded marker and program-owned zeroed classifier |
| Token plan | `token_suffix21`, `checked_plan21`, `token_plan21`: the SAME roles 11–15, mint/owner/amount data, authority FIND with matching hint, stored vault CREATE, emitted checked instruction |
| preparation | `marker_ready21`, `relative_prepare_and_consistent21`: same marker borrow/image, rent exemption and balance, corrected payer/System precheck, actual complete `prepare_terminal_marker_v1` success; no allocation CPI in this branch |
| registry and verifier prechecks | `registry_auth21`, `checkpoint_distinct21`, `verifier_transport21`, `verifier_program21`: local implications from displayed images, bindings, metadata and primitive calls; not composed into dispatch on the common tuple |
| verifier continuation | `VerifierContinuationBoundary21` OPEN; neither verifier CPI authentication/result decoding nor next-lane image/return bytes are constructed for the common request |
| signed Token settlement | `withdrawal_infos21`, `withdrawal_delta21`, `settle21`: complete clone returns in order 12,11,13,14,15; actual signed two-copy call, vault 1→0 and destination 0→1, same mint/authority and emitted delta check |
| four writes | `writes21`: lane [0,768), page root [128,160), page length [56,58) from 2 to 3, marker [0,208); same entry reads and arbitrary supplied verified value |
| METAS frame | `withdrawal_token_frame21`: constructed signed Token child occurrence changes only vault/destination; every key absent from instruction metas is unchanged, using the adopted `unpassedAccountsAt18` form |
| final return | local `VerifiedImage21` and `return_allocation_consistent21` check identical allocation/return bytes; successful allocation, return decoding and handler return remain unjoined |

The final `relative_prepare_tail21` joins the positive preparation with settlement, four writes and the METAS Token frame on ONE tuple. Its tail quantifies over a supplied `verified`; it does not assert that `verify_terminal_v1` returned that value. The signed-copy and write successes are primitive conditional observations. This is a relative partial source-helper witness, not handler success, a whole antecedent, a root physical-trace admission, or a Layer 1/Layer 2 security theorem.

The deposit-side `WritePhysicalAdmission16` and complete deposit joint satisfier were already established by round 18's `write_physical_admission17m` and `relative_whole_and_consistent17m`. Their accepted receipts `BFIX18-metas-admission-03` (source `6b1cb5c64bf003cb224369012707b2562aedf08a80a2109e99a6b25e18b4d6d8`) and `BFIX18-deposit-joint-06` (`316a0acd2cf995e54ccaf2378b6b2121544a0f4984402e5198a54ed5f9c65b2b`) are reused unchanged in [round-18 COMPILES.json](BORROW-FIX-ROUND18-20261118-evidence/COMPILES.json). This round's withdrawal child frame does not supply the missing complete withdrawal trace.

## Closed computations and premises

| Named target | Opaque declarations reached | Use |
|---|---|---|
| `WithdrawalRequestBoundedGoal18` | Slice-array ne under explicit adopted `poolSliceArrayNe` | inherited `ClosedLoad19`, corrected bounded request domain |
| `HintSplitGoal18` | none | inherited 320-plus-four-byte split |
| `CheckpointCodecGoal18` | Slice-array ne under `poolSliceArrayNe` | inherited checkpoint image |
| `InvariantFrontierGoal19` | none | inherited fixed empty-table invariant-frontier computation |
| `MarkerEncodingGoal18` | none | first member of `ClosedMarker21`, encoding a marker proved valid by `marker_valid21` |
| `MarkerPackGoal18` | none | second member of `ClosedMarker21`, plain seed packing and ASCII bound |
| `RegistryImagesGoal21` | Slice-array ne under explicit `poolSliceArrayNe` | NEW plain 128/192-byte decoder target, local only; not assumed by the final joint theorem |

These targets name plain computations, not successful Aspis account/runtime helpers. The inherited master/digest/page codecs and root operations reuse POOL-HASH's `master_codec3`, `digest_encoding_success`, `page_image_decodes3`, `root_append_bytes_success` and `root_location_success`, together with the accepted corrected request/entry-lane results in [POOL-HASH round 3](POOL-HASH-ROUND3-20261118.md). Reused computations are not recompiled. The marker validity proof uses symbolic nonzero comparisons and the proved capacity bound; no concrete SHA/tree evaluation is attempted.

Every final joint premise is explicit: unchanged `Fixed10` adopted contracts; candidate A `PubkeyBytesTotality14` for selecting returned representations; injective supplied keys; injective guard and data-handle families in candidate-B shape; raw role 6 key equals the System constant and raw role 15 key equals Token; the displayed twelve nonzero bindings; `hints.next_page = 0`; the six named Closed targets; and conditional primitive ObsPrepare/ObsSigned/ObsWrites. Other arguments are plain bytes, bumps, handles, release/back functions, runtime, rent, balance and background images. Candidate A and B remain unadopted, as in the accepted prefix. No PlatformWord64 premise is needed. No successful verifier, handler, physical admission or registry helper is inserted into the final antecedent.

Each local helper's additional decoder-success, readonly metadata, literal index or returned-constructor premise appears in full in [STATEMENTS.md](BORROW-FIX-ROUND21-20261118-evidence/STATEMENTS.md). Such local implications do not close those premises in the common execution. All 32 new theorem statements, source locations and proofs are reproduced there; two further printed outputs audit the named open target definitions.

## Finite primitive observations and consistency

The exact equations are `ObsPrepare21`, `ObsSigned21` and `ObsWrites21`; their literal arguments/results are included in STATEMENTS.md. No successful source helper is an SDK observation. Each reached primitive is one row instance at a displayed site:

| Site family | Finite arguments/results | Row |
|---|---|---|
| load/layout | unchanged `ObsLayout20`, including repeated lane borrow, four stored-bump CREATEs and checkpoint/page bindings | S2TrustedSdkBorrow, SdkTypeModels, SdkAddressDerivation; one then_some under CoreOptionResultCombinators |
| marker SHA | `MarkerHashInput21`: marker domain, bytes0, canonical zero nullifier bytes → hash; that hash → digest | RuntimeSha256Value; SdkTypeModels |
| marker string/address | seed slice → UTF8 Ok SAME slice; master key/seed/Pool → key4 | TrustedStd; SdkAddressDerivation |
| marker read/recheck | role4 → same guard/release; guard → same zero208, repeated; lamports4 → balance; rent/balance/208 → exempt true | S2TrustedSdkBorrow; RuntimeRent |
| Token images | roles11,12,13 → guards/releases and mint82/token165/token165; role14 empty true | S2TrustedSdkBorrow |
| Token address/constants | authority seeds/Pool FIND → key14/hint; vault stored-bump seeds/Pool CREATE → key12; loader,Token,System,native IDs → supplied keys | SdkAddressDerivation; SdkConstant |
| signed Token child | clones at roles12,11,13,14,15 → complete account/back tuples; Plan21 instruction/Settlement18/SignedSeeds18/index0/index2 → the two displayed post-copies | S2TrustedSdkBorrow; RuntimeCpi plus S2TrustedSdkBorrow |
| terminal writes | four exact account/start/end/slice triples above → Ok unit | AccountWriteBoundary |

The broader planned continuation table also explicitly lists registry reads7/8, registry/entry FIND/CREATE, verifier clones10,0,1,2,7,8,16,9, one verifier instruction/infos return-data boundary, one boxed-slice allocation, all account metadata projections, set_return_data and two stack-height observations. These are table schemas, not a proved reachable observation set. The registry reads use the SAME per-role images as other reads. The verifier return/program and byte agreement are checked parametrically; no authenticated successful result is selected here. `ObsReturnAllocation21` is separate from the invoke-return boundary; successful allocation is not inferred from singleton functionality.

`prefix_consistent21` and the final prepare witness independently prove the exact reached-prefix tables consistent without assuming Obs. Repeated borrows/dereferences use the same complete tuples and images, cell assignments agree, aliases in key-to-byte tables agree, inverse constructors including zero agree, and CREATE/FIND share appended bump and returned key. The literal domain-seed heads distinguish all relevant PDA families. ASCII UTF8 returns identical bytes.

`obs_consistent21` proves `ObsConsistent21` for the explicitly listed prefix/tail tables, extended to all 19 selected key representations including the registry program. It assumes returned key bytes, zero construction, four plain input bindings, distinct keys/handles/guards, authority image empty, and verified next index 2. Equal arguments require equal results, including repeated lane/marker reads, the full clone tuples, all eight CREATE assignments, three FIND assignments, signed and verifier calls, four writes, metadata and final-return singleton tables. FIND/CREATE bump alignment, key-byte inverse/zero compatibility, authority emptiness and the plain Option answer are checked. `return_allocation_consistent21` adds allocation-site functionality and same-byte preservation for `VerifiedImage21`.

These are independent finite consistency results, analogous to round 14, with their premises exposed. They do not prove existence of all opaque successes, a completed full-handler observation set, or reachability of the proposed verifier/tail observations. The latter still depends on the unconstructed continuation. The two stack-height singleton tables refer to distinct primitive declarations; they are not pooled as one function.

## Exact remaining continuation and candidate row

The first missing lemma must extend the SAME prepared `inputs` through `VerifierContinuationBoundary21`: join registry/entry images and their readonly metadata (roles7/8), proof and verifier-checkpoint ownership/flags (roles10/16), program loader metadata (role9), actual dispatch construction, verifier CPI/return program and exact bytes, result decoder/authentication, and the next-lane/result encodings. `registry_auth21` and the verifier prechecks establish local implications only; their metadata and byte witnesses have not been installed together on `Accounts20`. No successful dispatch/verify call may be relabelled as an SDK observation to bridge this gap.

After a result is supplied, the actual source contains two identical opaque Option-U64 equality arguments: `(some 2, some result.verified_afterstate.next_pair_index)`. `next_requires_candidate21` proves success of `next_pair_forest_lane_v1` from entry index1 requires `CandidateCAt21`. `late_requires_candidate21` proves the same necessity at the late statement encoder with snapshot index1. `candidate_two_sites_consistent21` proves their required true answers agree; `candidate_instance21` derives the exact occurrence only CONDITIONALLY on the separately proposed row C and next index2. None adopts C.

Candidate C, resubmitted to the lead in plain wording: **Comparing two optional whole numbers for equality never fails and gives the right answer.** This is beyond the adopted rows and candidate A/B. It remains unadopted. The two sites are a necessity finding, not a counterexample or a conflict, and not evidence that the full handler is impossible under the intended row. No new candidate beyond C is used. The continuation, return allocation and final return must then be joined to `handler_from_stages18` and the remaining members of `WithdrawAntecedent18`; those final constructions are not present.

## Validation and resources

Merged origin/future-version first (`513c590837b`), then current unrelated lead updates (`7315cd22e51`). Installed X21 pin `25693841f3e`; checked Pool Funs SHA256 `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The runner and reference links are reused; lane overlay first, then the read-only overlays and installed X21 roots. The ordered [LEAN-PATH.txt](BORROW-FIX-ROUND21-20261118-evidence/LEAN-PATH.txt) has SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`.

[COMPILES.json](BORROW-FIX-ROUND21-20261118-evidence/COMPILES.json) publishes all 43 short attempt receipts. All 18 final sources have exact-hash clean exit-zero evidence; all 32 new theorems have printed axioms. [AXIOMS.md](BORROW-FIX-ROUND21-20261118-evidence/AXIOMS.md) maps each printed external individually. Final closures contain only permitted logic and installed emitted external declarations. Unsuccessful elaborations are historical attempts, not proof evidence.

| Final source | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisWithdrawJointTail21.lean | BFIX21-joint-tail-02 | 0 | 0:01.89 | 4808192 |
| AspisWithdrawLateIndex21.lean | BFIX21-late-index-01 | 0 | 0:09.57 | 4772184 |
| AspisWithdrawMarkerAddress21.lean | BFIX21-marker-address-01 | 0 | 0:01.62 | 4751124 |
| AspisWithdrawMarkerReady21.lean | BFIX21-marker-ready-02 | 0 | 0:02.13 | 4754608 |
| AspisWithdrawMarkerValue21.lean | BFIX21-marker-value-04 | 0 | 0:01.72 | 4755776 |
| AspisWithdrawNextBoundary21.lean | BFIX21-next-boundary-02 | 0 | 0:01.61 | 4752996 |
| AspisWithdrawObsConsistent21.lean | BFIX21-obs-consistent-01 | 0 | 0:01.62 | 4758540 |
| AspisWithdrawPrefixConsistency21.lean | BFIX21-prefix-consistency-03 | 0 | 0:03.73 | 4798232 |
| AspisWithdrawRegistry21.lean | BFIX21-registry-04 | 0 | 0:02.45 | 4784172 |
| AspisWithdrawRelativePrepare21.lean | BFIX21-relative-prepare-03 | 0 | 0:05.06 | 4820280 |
| AspisWithdrawReturnAllocation21.lean | BFIX21-return-allocation-03 | 0 | 0:01.54 | 4749924 |
| AspisWithdrawSettle21.lean | BFIX21-settle-02 | 0 | 0:01.93 | 4757716 |
| AspisWithdrawTailConsistency21.lean | BFIX21-tail-consistency-01 | 0 | 0:06.21 | 4830020 |
| AspisWithdrawTokenBase21.lean | BFIX21-token-base-02 | 0 | 0:01.95 | 4762340 |
| AspisWithdrawTokenFrame21.lean | BFIX21-token-frame-02 | 0 | 0:01.58 | 4748528 |
| AspisWithdrawTokenPlan21.lean | BFIX21-token-plan-08 | 0 | 0:02.51 | 4782728 |
| AspisWithdrawVerifierPrechecks21.lean | BFIX21-verifier-prechecks-01 | 0 | 0:01.68 | 4751756 |
| AspisWithdrawWrites21.lean | BFIX21-writes-01 | 0 | 0:02.81 | 4769496 |

Every launch checked HOLD absent, used a fresh attempt name and one capped scope at a time: MemoryHigh six GiB, MemoryMax eight GiB, MemorySwapMax zero. Every receipt reports zero swap. Raw logs remain on the build host under the lane's `receipts/BFIX21-.../`. No unchanged successful compile was rerun. Failed local elaborations were followed by source changes; one missing predecessor was compiled before its dependent retry. An early source inspection used an older local emission copy; it was corrected against the hash-verified X21 source, and the final Token authority proof uses X21 FIND plus hint matching. All actual compile paths use X21.

The only new elaboration options are two declaration-scoped transparency settings on `token_plan21`, with the source reason that matching the fixed metadata abbreviation requires transparent elaboration. No raised resource limit is added. Symbolic byte/seed/finite-index proofs precede compositions; no broad reduction of a large recurrence or SHA is used.

Read the governing instructions, all requested lead reviews, round10–14 records/sources, POOL-HASH reviews/round3 and round12 EXTERNAL-SITES. Reused the accepted round18 deposit evidence, round19 load, round20 layout and POOL-HASH results. No package/full-manifest replay, cold build, Rust/SBF/Aeneas build, runtime regression, transaction or wallet/key operation ran. Lane footprint was 87,544 KiB before final evidence collection. Mac free space was checked before every merge and commit and remained above 160 GiB. Proof and evidence files are additions; the requested Round21 append is the earlier-record change.

Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted. Lead review of a COMPLETE Layer 1 theorem plus its joint satisfier is still required.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND21-20261118-evidence/LANDING.json).
