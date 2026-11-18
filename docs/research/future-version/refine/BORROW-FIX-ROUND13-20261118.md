Consumer: Layer 2, through `deposit_layer2_plug11`.
not decided
Sub-result 2, `select_deposit_page_mode_v1` (ExistingSamePage), stops at `history.validate_root_page_bytes` on the candidate 8256-byte page. The exact missing lemma is `PageImageDecodesGoal13`, in `AspisDepositPageFrontier13.lean:29`. It is declared and audited, not proved or assumed.

# Round 13 — relative load and finite observation checks

18 November 2026. Status: target not yet established.

The first required sub-result now compiles: `load_relative13` proves actual emitted `load_deposit_inputs_v1` success from the named round-12 computation targets and seven primitive master/lane SDK observations. `load_and_writes_relative13` additionally proves the independent write stage for the SAME returned inputs, lane image and append result, using round 12's write lemma and five separately listed page/read/write observations. The candidate filled-two header has not been selected by a completed execution.

This is a partial relative witness. The five sub-results have not been completed in order. `HandlerSuccess10`, the whole antecedent jointly with round 10, and `ObsConsistent13` over a final whole-handler Obs remain unproved. No Layer 1 clause, deployed execution or Layer 2 premise is established. No suspension is lifted.

## Exact results and their limits

All full theorem statements and both observation predicates are in [STATEMENTS.md](BORROW-FIX-ROUND13-20261118-evidence/STATEMENTS.md). Every theorem's literal axiom output, exact source hash and compile revision is in [COMPILES.json](BORROW-FIX-ROUND13-20261118-evidence/COMPILES.json). Source lines below name the final committed sources.

| Theorem | Source file:line | Establishes | Does not establish |
|---|---|---|---|
| `decoded_lane_bump13` | AspisDepositLoadEnvironment13.lean:30 | A successful lane decoder reads its returned bump from byte 72 of that same image | no borrow or decoder success |
| `lane_boundary13` | AspisDepositLoadEnvironment13.lean:44 | The positive stored-bump SDK-to-deposit-lane boundary, reusing one lane guard/image at both borrows | no SDK existence or whole load |
| `request_wire13` | AspisDepositLoadEnvironment13.lean:94 | The canonical zero-owner/zero-salt one-unit request encodes to unchanged `OneData10` | no hash/tree evaluation |
| `initialized13` | AspisDepositLoadEnvironment13.lean:110 | Every computed lane below eight is enabled by mask 255 | no independently selected lane numeral |
| `load_relative13` | AspisDepositLoadRelative13.lean:28 | The first emitted handler sub-result, for the supplied metadata-normalized tuple, relative to the listed Closed targets and `ObsLoad13` | no selected page, plan, settlement, carried-cell interpretation or handler success |
| `functional_pair13` | AspisDepositObservationCheck13.lean:16 | Exact two-assignment functionality criterion | no external equation |
| `load_create_arguments_distinct13` | AspisDepositObservationCheck13.lean:31 | Master/lane CREATE argument tuples differ, because seed-list lengths are three/four | no PDA totality or hash claim |
| `load_assignments_iff13` | AspisDepositObservationCheck13.lean:61 | All seven load assignments, including duplicate lane sites, are functionally compatible iff supplied master/lane Ref guards differ | not consistency of a final handler Obs; not an existence theorem for guards |
| `aliased_load_assignments_fail13` | AspisDepositObservationCheck13.lean:103 | The supplied-guard alias instance fails that finite check, for all images of these widths | not universal handler UNSATISFIABILITY |
| `load_cell_assignments_iff13` | AspisDepositObservationCheck13.lean:117 | Compatibility with the own-carried-cell row requires and suffices for distinct master/lane data handles at these unequal widths | no unannounced handle-separation hypothesis |
| `repeated_lane_assignment13` | AspisDepositObservationCheck13.lean:133 | Both occurrences specify the identical full borrow result, including backwards function | no fresh guard for the repeated read |
| `word_zip_self13` | AspisDepositPageFrontier13.lean:44 | Symbolic self-comparison of root words | no numeric digest reduction |
| `select_from_page13` | AspisDepositPageFrontier13.lean:57 | Selection adapter from a page decoder and retained-root precursor plus primitive page SDK observations and the named location target | the precursor equations are local premises, not members of Closed or Obs; selection for the common witness remains open |
| `load_and_writes_relative13` | AspisDepositLoadWrite13.lean:25 | Load and independent writes on one tuple and the same emitted inputs; root bytes come from the encoder target's existential | no successful page selection, Token call or whole antecedent |

The return premises are explicitly named `sliceComparisonTotality13`, `pubkeyEqTotality13`, `isOkAndTotality13`, `optionResultTotality13` and `asRefTotality13`, each of the existing row-predicate type. They expose return content already present in `Fixed10`; they do not add a new equation to any adopted row. The load proof constructs its helper-row conjunction from these named premises. The finite checks and the plain image/canonicality inputs are unchanged.

The inherited master proof is `terminal_master_from_image12`. The inherited write proof is `write_existing_two12`. They are applied, not recompiled unchanged. No alternate successful Aspis helper is inserted into either observation predicate.

`Accounts13` preserves every supplied key, lamport/data handle and rent epoch, normalizing the selected branch's owner and boolean metadata. Master is nonsigning/read-only, lane/page are nonsigning/writable, mint is nonsigning/read-only, source/vault are nonsigning/writable, depositor is signing/read-only, and Token program is executable/read-only. The depositor's supplied owner is retained. These are explicit terms, not assumed helper outcomes. Load itself requires neither key uniqueness nor a Token-id observation; those round-10 conditions still have to be joined later.

## Closed inputs and defined witness terms

`load_relative13` takes these named targets, unchanged:

- `RequestCodecGoal12`, with separately named `sliceComparisonTotality13`;
- `MasterCodecGoal12`, with that same separately named row;
- `NoteCommitmentGoal12`, with the separately named, now adopted `chunksTotality13`;
- `DepositLaneGoal12`;
- `SingleOutputGoal12`;
- `EntryLaneCodecGoal12`, with `sliceComparisonTotality13`;
- `PrepareAppendGoal12`.

`load_and_writes_relative13` additionally takes `DigestEncodingGoal12`. `select_from_page13` takes `RootLocationGoal12`. None of these targets is proved by this round. The other round-12 targets are not needed in the completed load proof. `PermutationGoal12` is not evaluated or reproved; its upstream role is inside the expressly retained computation goals.

The plain input bindings are seven nonzero 32-byte arrays, asset id one, master/lane bumps, canonical zero owner/salt digests and amount one. The existential master image is the master encoder result. The commitment is the note target's result. Its lane is the routing target's result, bounded by eight. The entry lane is the entry-codec target's first-append result, with counter one. The leaf/digest are returned by the single-output target. The second append and next-lane bytes are returned by the prepare target. Determinism identifies the two appearances of the empty-root table; the first append's frontier shape feeds the second. No hash-dependent bytes or lane id are chosen independently.

The master boundary uses the master decoder result from that same codec existential. The lane bump lemma extracts byte 72 from the lane decoder result, avoiding an extra encoding-layout hypothesis. The initialized-mask check splits only the eight bounded lane values. The capacity shift and the token-free load arithmetic are width-generic; no `PlatformWord64` premise is added. The request encoder proof uses the existing bounded eight-word encoder theorem and a small fixed byte normalization.

## Explicit observations and their quoted rows

`ObsLoad13` contains exactly these seven equations. The lane borrow/read equation is reused at both stored-bump and full-decoder sites.

| Observation | External and argument tuple | Required result | Adopted row quoted |
|---|---|---|---|
| `borrowM` | `AccountInfo.try_borrow_data (a 0)` | supplied master guard and backwards function | S2TrustedSdkBorrow: “data-borrow and RefCell guard semantics” (D:479) |
| `readM` | `Ref.deref gM` | the 384-byte master encoder result's slice | same row; successful read is of its own carried cell |
| `keyBytes` | `Pubkey.to_bytes (a 0).key` | the master identity's pool bytes | SdkTypeModels: “Pubkey (as Array U8 32), Hash, PubkeyError and ProgramError, with their clone/eq/as_ref/create_program_address/new_from_array/to_bytes methods, are faithful models of the pinned crates” (D:578) |
| `pdaM` | `Pubkey.create_program_address (MasterSeeds12 mint masterBump) pool` | master key | SdkAddressDerivation: “find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses” (R:69) |
| `borrowL` | `AccountInfo.try_borrow_data (a 1)` | supplied lane guard and backwards function | S2TrustedSdkBorrow, D:479 above |
| `readL` | `Ref.deref gL` | the SAME 768-byte entry-lane encoder result's slice | same row |
| `pdaL` | `Pubkey.create_program_address (LaneSeeds13 poolBytes computedLane laneBump) pool` | lane key | SdkAddressDerivation, R:69 above |

`ObsWrite13` has five additional equations: page borrow `(a 2)` returning `gP,rP`; `Ref.deref gP` returning the supplied 8256-byte page image; and three `write_account_data_v1` successes at `(a 1,0,768,next_lane_image)`, `(a 2,128,160,rootBytes)` and `(a 2,56,58,filledBytes)`. Each is one instance at one site. The filled bytes are the emitted U16 encoder term, and rootBytes is the canonical encoder target's actual output. AccountWriteBoundary says “after the call, the account's data equals the old data with the stated bytes at the stated offset ... every other field of that account and every other account are unchanged; a failed borrow is an error return with nothing changed” (R:9,54). The local source result proves sequencing; it does not assume a physical frame clause.

The selection adapter separately names page borrow/read, one lane-key `to_bytes`, and one `find_program_address` at `[ROOT_PAGE_SEED,laneBytes,le64(0)]`. Their rows are the same three quotations above. It derives `as_ref` from the inherited byte row. Its `decode` and `retained` arguments are explicitly local pure precursors, not proposed SDK observations and not accepted assumptions for the requested final theorem.

## Totality table for the lead

Here PROJECTION means a successful-call implication. TOTALITY means an equation/existential asserting a return. A member of an adopted class is described by the actual predicate used, rather than the class's name. Owner decision item 11, merged during this round, adopts the M31 Chunks totality proposition. Its scope expressly excludes totality for the other standard-library rows. For the remaining rows the table credits their successful projections, and names each stronger return premise separately; it does not infer adoption of return totality from an inherited predicate's equations.

| Row-relative Closed target | Row/predicate supplied to it | ADOPTED form | Does this round need totality? / separately named premise |
|---|---|---|---|
| `HashFieldsGoal12` | CoreSliceIteratorModel, M31 Chunks | M31 PROJECTION plus TOTALITY, adopted by owner item 11 | Not used directly. Its round-12 target takes the now-adopted M31 row. |
| `NoteCommitmentGoal12` | `poolChunksM31_12` | M31 PROJECTION plus TOTALITY, adopted by owner item 11 | Yes: explicit `chunksTotality13`, separate from the target and `Fixed10` |
| `LaneEncodingGoal12` | CoreArraySliceOps `poolSliceArrayNe` | PROJECTION credited; inherited predicate also has return equations | Target unused in this proof |
| `MasterCodecGoal12` | same | PROJECTION credited; return totality separate | Yes: `sliceComparisonTotality13` |
| `EntryLaneCodecGoal12` | same | PROJECTION credited; return totality separate | Yes: `sliceComparisonTotality13` |
| `RequestCodecGoal12` | same | PROJECTION credited; return totality separate | Yes: `sliceComparisonTotality13` |

| Row used by observations or inherited `Fixed10` | ADOPTED predicate form | Needs a return here? / exact source of it |
|---|---|---|
| S2TrustedSdkBorrow, `try_borrow_data` and Ref dereference | PROJECTION, including `PoolBorrowCarried`'s own-cell relation | Yes: `ObsLoad13.borrowM/readM/borrowL/readL`; `ObsWrite13` page borrow/read; selection adapter's named `borrow/read` |
| SdkTypeModels, key bytes | Successful inverse PROJECTION; inherited predicate additionally includes constructor/bytes existence for byte arrays, which this proof does not use for return success | Yes: `ObsLoad13.keyBytes`; selection `keyBytes`. The constructor-existence member stays in the unchanged `Fixed10` premise but is not used to obtain any call here. |
| SdkTypeModels, `poolPubkeyEq` | Successful value PROJECTION credited; return equation taken separately | Yes: `pubkeyEqTotality13`, at owner/PDA checks; not asserted newly adopted |
| SdkTypeModels, `poolAsRef10` | Successful byte PROJECTION credited; conditional return implication taken separately | Yes: `asRefTotality13`, applied to the exact keyBytes observation; no new adoption claimed |
| SdkAddressDerivation, CREATE | row describes derivation; `poolFind10` itself is a find-success-to-create projection, with no find totality | Yes at two exact CREATE sites: `ObsLoad13.pdaM/pdaL`; no global PDA totality premise |
| SdkAddressDerivation, FIND | same PROJECTION boundary | Yes only in the local selection adapter: separately named `find`; no global totality added |
| CoreArraySliceOps, slice/array eq/ne | Successful comparison PROJECTION credited; inherited predicates additionally assert return equations | Yes: separately named `sliceComparisonTotality13` (Ne); Eq remains an unused member of `fixed` |
| CoreOptionResultCombinators, `poolIsOkAnd` | Successful combinator PROJECTION credited | `isOkAndTotality13` supplies the return equation; the equality closure uses `pubkeyEqTotality13` |
| CoreOptionResultCombinators, `poolDeposit10` | Successful combinator PROJECTION credited; existing predicate also asserts return equations | Yes: separately named `optionResultTotality13`; actual leaf-digest success comes from the named single-output target |
| CoreOptionResultCombinators, `poolResultOk` | Inherited return equation; no totality adoption credited here | Retained unused member of `fixed`; no new observation |
| CoreSliceIteratorModel, U8 `poolChunks10` | PROJECTION only | Retained unused member of `fixed`; no U8 chunks success assumed |
| CoreSliceIteratorModel, M31 `poolChunksM31_12` | PROJECTION plus TOTALITY, adopted by owner item 11 | Yes: separately named `chunksTotality13` above |
| SdkInstructionBuilders, `poolAccountMeta` | Inherited constructor equations; no additional adoption credited | Retained unused member of `fixed`; no plan/builder success claimed |
| AccountWriteBoundary | successful write/effect PROJECTION | Yes: `ObsWrite13`'s three separate successes; no general write totality |

The three SDK-bearing parser goals excluded in round 12 remain excluded. Neither `MintParserRowGoal12`, `TokenParserRowGoal12` nor `PageCodecRowGoal12` is inserted into Closed. `PageImageDecodesGoal13` is likewise an open proof goal, not an added row or totality hypothesis. The round-10 runtime stack, copy, clone and metadata observations remain work to join in the final execution; they are not claimed newly discharged here.

## Finite functionality and the alias counterexample

`LoadAssignmentsConsistent13` lists argument tuples and results for every external explicitly appearing in `ObsLoad13`. The borrow and dereference lists repeat the lane assignment to represent its two source sites. The byte-conversion list is singleton. The CREATE list contains the two full `(seedSlice,program)` tuples. The predicate `Functional13` never mentions the actual external function or Obs.

`load_assignments_iff13` proves the exact criterion under round 10's key uniqueness: the two account-info arguments differ; the CREATE tuples differ by their seed-list lengths; repeated lane results coincide including backwards functions; the only remaining same-function alias possibility is `gM = gL`. The required slices then differ in length, 384 versus 768. Thus compatibility holds iff `gM ≠ gL`. The proof uses neither Obs nor any SDK success equation.

`aliased_load_assignments_fail13` compiles the supplied alias case. This refutes an unrestricted compatibility assertion for arbitrary supplied guards. The corrected prefix form is the exact equivalence above; it is not silently replaced with a new handle-separation premise. `load_cell_assignments_iff13` checks the cross-call own-cell requirement analogously: assigning these images to one data handle conflicts, and different data handles suffice for these two assignments. A distinct account key alone proves neither equality nor inequality of arbitrary supplied opaque handles.

This is not the brief's UNSATISFIABLE answer. That answer requires a conflict for every tuple of the witness shape, or a contradiction with an adopted row in every such execution. These theorems reject an aliased supplied choice only. They do not prove that no compatible choice exists, and do not prove a concrete interpretation of all supplied handles exists. Nor does the conditional load proof itself certify the observation assumptions. No change to a per-occurrence handler statement is justified by this prefix alias test.

The broader row check is incomplete: no final whole-handler Obs has been assembled, so no final `ObsConsistent13` is claimed. In particular the final set must check page/mint/source/vault guard and cell aliases, key-byte injectivity, and all PDA FIND/CREATE relations jointly. Proving `Obs →` its own functionality would not answer that question; this round does not use that argument.

The alias counterexample did not stop the independent work. The page-selection adapter and common-input load/write theorem were completed afterwards. They retain the limits stated above.

## First open sub-result and continuation

`PageImageDecodesGoal13` states the exact missing page lemma for an explicit image: 64-byte filled-two header, two 32-byte canonical encoder outputs, and 8128 zero bytes. Under the explicit comparison/combinator/key rows and ONE constructor observation for the lane bytes, it asks for the actual validator result and retained slot-one root. No account, borrow, runtime or physical clause appears in that goal. It is SDK-bearing through Pubkey construction, so taking it as an additional Closed hypothesis would exceed the permitted inventory. It must be proved from those observations/rows. The source loop checks exactly two retained roots; the zero suffix should be handled symbolically, not by expanding its thousands of bytes.

`select_from_page13` demonstrates that once those local equations are proved, the supplied page borrow, lane bytes, PDA find and named location target give the actual ExistingSamePage selection. This adapter does not discharge its own decoder precursors.

| Requested result in order | Common-execution status |
|---|---|
| load | Proved relative to named targets and `ObsLoad13` |
| ExistingSamePage selection | Open at the validator site and exact lemma above |
| plan | Not proved for the common execution |
| settlement | Not proved for the common execution |
| writes | Proved jointly with load for the candidate filled-two header; selected-header identification remains open |
| `HandlerSuccess10` | Not proved |
| whole antecedent with every round-10 hypothesis | Not proved |
| `ObsConsistent13` over final Obs | Not proved; prefix functionality and own-cell criteria compiled independently |

The next deliverable starts by proving `PageImageDecodesGoal13`, then applies the selection adapter to the load-returned lane and continues through plan and settlement. The final observation check must cover the completed set and its adopted cross-call laws. It must account for handle compatibility explicitly rather than claiming consistency for arbitrary aliases.

## Validation and reuse

Read in full: repository AGENTS.md, round-10/11/12 records and Lean files, the round-12 external-site table, and the lead's round-12 review. Merged `origin/future-version` first, fast-forward from `6bc27da1e26` to `073b1d958f3`. The X21 pin remains `25693841f3e`. Installed Pool Funs/Types hashes were rechecked: `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.

Then merged owner decision `45997b85e59`, which adopts field-word Chunks totality only, and read its complete decision record. The other return premises remain separately named rather than credited as adopted totality.

Reused the lane runner and reference links. The ordered relative [LEAN-PATH.txt](BORROW-FIX-ROUND13-20261118-evidence/LEAN-PATH.txt), SHA256 `26f0d6f2022baef1619f0c09da222aacf8c1e73b2b7d0fa125a113e07b22dd1b`, starts with the lane overlay, then read-only state-rekey/rekey/vault/vcons/sraw overlays and the X21 joint roots. No retired lane overlay is used. The lane footprint is 20 MiB.

| Final module | Attempt | Exit | Wall | Peak RSS KiB |
|---|---|---:|---:|---:|
| AspisDepositLoadEnvironment13.lean | BFIX13-load-boundary-06 | 0 | 0:02.58 | 4642812 |
| AspisDepositLoadRelative13.lean | BFIX13-load-07 | 0 | 0:02.43 | 4627216 |
| AspisDepositObservationCheck13.lean | BFIX13-observations-04 | 0 | 0:01.71 | 4613492 |
| AspisDepositPageFrontier13.lean | BFIX13-page-frontier-04 | 0 | 0:01.86 | 4614588 |
| AspisDepositLoadWrite13.lean | BFIX13-load-write-02 | 0 | 0:01.51 | 4603268 |

Every swap value is zero. Each launch checked HOLD absent and ran alone through the existing capped runner: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Twenty-three focused attempts are recorded; each rerun followed a source change. Earlier failures were local elaboration/rewrite errors. A recursive capacity simplification was replaced with focused scalar rewrites without raising any limit. The final sources have clean individual receipts and printed axiom outputs. No reboot-interrupted job was classified as a failed proof.

Raw logs remain under the lane's `receipts/<attempt>/` on the build host. [AXIOMS.md](BORROW-FIX-ROUND13-20261118-evidence/AXIOMS.md) maps every external in the final closures to its row. The finite assignment checks use only logical axioms and emitted type carriers, with no opaque external function. Final source/helper theorems contain only the permitted logical axioms and emitted external declarations. Conservative branch/contract dependencies are not claimed reached.

No unchanged compile, package replay, full regression, arithmetic gate or hash/tree evaluation ran. The round-10 except-handler evidence, round-11 consumer plug, and round-12 master/write proofs are reused with their original limits. Mac free space was checked before every commit and merge, remaining above 160 GiB. New proof/evidence files are additions; the requested Round 13 append is the only earlier-record change. No key, balance or authority was created, destroyed or changed.

Out of scope: proving the Closed targets (POOL-HASH lane); proving any Layer 1 clause; other execution kinds; re-establishments. The relative result does not reinstate any suspended result.

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND13-20261118-evidence/LANDING.json).
