# Round 11 — non-Pool custody configuration and separate FREEZE statement

This is the **Round 11 append by continuation** to [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md), following rounds 4–10's new-files-only convention. The lead's round-10 FINDING is retained. This is the lead-authorized **explicit split of round 9's claim, not a narrowing**: custody fields exclude byte 108, while FREEZE accounts for that byte separately. The old `configurationBytes`, round-9 interface countermodel, and round-10 freeze counterexample remain unchanged.

**Established conditionally on the adopted row projections and their observation/source linkage:** non-Pool roots preserve the custody projection; a changed endpoint state byte has a Token FreezeAccount/ThawAccount occurrence authorized by the matching mint's freeze authority; an initial None freeze authority stays None and the state byte is unchanged. This includes attempted nested Pool invocations. The pinned processor rejects CPI before dispatch; the compiled source gate proves its primitive CPI/WRITE log is empty, ruling out an origin for PDA signer privilege inside a non-Pool root. AS8I/AS8C/AS8D endpoint equalities are not used.

Merged `origin/future-version` first, fast-forward `774d3328460` → `8573cbfdf48`. Sources and records added only. No prior proof, model, Rust, emission, SDK library, key or wallet was modified or deleted. No deployment observation or transaction was performed. These are conditional refinement/projection results, not a measured deployed-validator execution or composed security theorem.

## Exact split and deployment check

`custodyConfigurationBytes`, [Bytes11:30](../lean/refine/AspisVaultCustodyBytes11.lean#L30), is program owner plus data `[0,64) ++ [72,108) ++ [109,165)` on a standard legacy account. It retains mint, token authority, delegate tag/key, is_native tag/reserve, delegated_amount, and close_authority tag/key. It excludes amount `[64,72)` and state byte 108. Optional payload bytes as well as tags remain visible. This is a new observational projection, not a modification of the protocol model.

The full non-Pool-root result is `nonPool_root_split11`, [NonPool11:47](../lean/refine/AspisVaultNonPool11.lean#L47). It proves final custody equals initial custody, keeps the vault live (Initialized or Frozen), and proves state equality **or an actual freeze/thaw observation in the same root**. The separate `FreezeInstruction11` definition requires Token program identity, matching vault mint, opcode 10/11, the exact Initialized↔Frozen transition, and mint freeze-authority validation. No owner/delegate PDA signature is required for freezing.

`nonPool_root_initial_none11`, [FreezeAuthority11:51](../lean/refine/AspisVaultFreezeAuthority11.lean#L51), proves custody equality and state equality from **initial** freeze authority None plus the actual threaded mint history. It derives None at every occurrence; that is not a new all-prefix hypothesis. For an existing initialized legacy mint, SetAuthority(FreezeAccount) cannot re-enable None. This is separately projected from full adopted SPL semantics and combined with the None case of freeze/thaw.

**Deployment-check line:** Record each pool mint's freeze authority and authority type. Record None explicitly. For a non-None authority, name the controlling party (including any multisig policy) as an **AVAILABILITY trust in that party**. Link the observed mint and deployed Tokenkeg image/decoder to the adopted semantics at release. This round records this check; the deployment observation itself is out of scope.

“Signed by the mint's freeze authority” means legacy Token's exact authority-validation rule, including multisig. A Token-owned initialized multisig authority account need not itself have `is_signer=true`; distinct configured member signers must meet its threshold. `FreezeAuthorization11` includes that branch. The adopted row's non-multisig condition concerns the **vault's token owner**, not the mint's freeze authority. No ordinary-key restriction is added for the latter. With None, `process_toggle_freeze_account` returns `MintCannotFreeze` before packing either state transition.

References/hashes: [ROUND11-SOURCES](VAULT-CONFIG-ROUND11-SOURCES.json), rechecking the exact round-10 Token reference revision. [Freeze/thaw](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L713), [authority validation](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L989), [disabling freeze authority](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L493), and [packing](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/interface/src/state.rs#L151) document the adopted semantics, not a measured deployed image. Pool pin `25693841f3e`, `vault.rs:155–173`, still accepts and discards a well-formed Some freeze authority.

## Nested Pool calls: source gate, not a new root restriction

The intermediate Split11 module keeps the Pool-ancestor case explicit; it does not infer ancestry absence from a non-Pool top-level program. `root_inequality_not_ancestry11` retains `[root,Pool]` as an interface witness to that failed inference. The final NonPool11 module then resolves the case with the **actual pinned source gate**:

- `processor.rs:1098` calls `require_transaction_level_invocation_v1(runtime_stack_height_v1())` before instruction parsing/dispatch.
- `processor.rs:1243–1264` binds the deployed target to `get_stack_height`; the translator's host-test fallback is not the deployed syscall semantics.
- `nested_no_calls11` unfolds the emitted gate and computed `processTrace5`. For any observed height unequal to transaction level, every returned result (including error) has an empty primitive log. It assumes neither successful Pool execution nor empty-log behavior. Return-data clearing is retained; no whole-account or fee/nonce rollback equation is asserted.
- `RUNTIME_CUSTODY21.nonPoolOrigins11` projects the complete faithful trace and signer-origin clauses at the pinned Pool source occurrence: any PDA signer below a non-Pool root must have an originating nested Pool `invoke_signed`, hence a nonempty computed primitive log. The projection forgets which signed entry it is, but retains source program/accounts/data, computed result/log and stack observations. These are operational occurrence identities, not a custody/state equality or a premise asserting the source gate rejects.
- `RuntimeStackHeight.nested11` supplies the existing RuntimeStackHeight/SdkConstant boundary observations at that origin. `nested_no_calls11` contradicts the nonempty source log. Thus `nonPool_signer_absent11` excludes signer privilege even with attempted nested Pool invocations. Inherited/forwarded privilege is included; it would still require an origin.

The source instrumentation connection is the unchanged `processTrace5_simulation` and accepted round-9 source-log environment. The actual origin's identity with this pinned processor, complete trace, decoder/mint observations, and deployed stack-height syscall remain the adopted runtime/source observation linkage. No substitute safe endpoint, source-preservation predicate, or AS8 handler equality is assumed. The origin contract is a fidelity projection of the already adopted complete/faithful trace, not a new adoption of custody preservation.

## Contracts and every retained hypothesis

[ROUND11-STATEMENTS](VAULT-CONFIG-ROUND11-STATEMENTS.md) contains all numbered final sources and full statements, including every definition hidden in a hypothesis, followed by the final check/axiom output. Contract definitions are inside `namespace AspisX2`; keyed `contracts/` facades import top-level modules because X21 resolves an earlier `contracts` directory before the lane directory. This follows round 8's packaging workaround and leaves both read-only re-key overlays first.

The unchanged imported round-10 module quotes the entire operative SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21 paragraphs verbatim. The new Prop-valued projections are:

- `SPL_LEGACY_EXEC21.custodySplit11`: on the named initial clean, ordinary-authority, live vault domain, Token either packs only amount/state (and state is unchanged or a validated freeze/thaw), or validates the vault owner's PDA signer for a custody-changing operation. Arbitrary owner/data effects are deliberately allowed in the signer branch. Packing leaves amount unconstrained; conservation is not asserted.
- `RUNTIME_CUSTODY21.custodySplit11`: foreign writers preserve a live Token-owned vault's owner/data; any canonical PDA signer has a Pool ancestor. No top-level program inequality is used as a signer exclusion.
- `RUNTIME_CUSTODY21.nonPoolOrigins11` and `RuntimeStackHeight.nested11`: the source/observation projection described above. The exact trust-map rows are RuntimeStackHeight (Pool row 66, runtime wrapper / stack-height wrapper) and SdkConstant (Pool row 30, TRANSACTION_LEVEL_STACK_HEIGHT), plus the adopted RUNTIME-CUSTODY21 complete-trace/origin clauses. Neither new definition is an axiom. No new numerical stack height or platform-width assumption is added.
- `SPL_LEGACY_EXEC21.freezeAuthorityNone11`: actual matching mint post-authority interpretation on the same events preserves None. This is the existing-mint state-transition projection; `MintHistory11` threads those observations and `mint_none_persists11` derives persistence. The real mint/decoder linkage is retained, not assumed measured here.

Named domain and structural preconditions are explicit:

- `Initial11` (Bytes11:80): Token program owner/constant, successful emitted parser result, matching mint, token authority=pda, and `Clean` (delegate absent, delegated amount zero, close authority absent, non-native). These are the round-1 checked-copy/existing initial facts. Copy/borrow-to-physical-state correspondence remains an application input.
- `Canonical11` (Bytes11:88): successful actual `pool_v1_vault_authority_address` equation. This is the canonical-PDA precondition of the runtime row, with the existing authenticated-address/seed/history obligations retained.
- `Live11` (Bytes11:91): Initialized or Frozen at the input. Initial Initialized is the named initial domain; Frozen is included thereafter, not excluded to get the invariant.
- `ordinaryVaultAuthority=true`: the decoded non-multisig/non-system/incinerator vault-token-owner observation, exactly the adopted SPL row's domain. Canonical/history linkage of this observation remains required. This does not restrict the mint freeze authority to ordinary keys.
- `root ≠ pool`: exactly the requested non-Pool top-level-root condition. The final root theorems have **no Pool-ancestor exclusion**.
- `Thread11`: exact selected-vault-copy endpoint threading across the observed effective events, with the prefix `entry` custody equality as the induction invariant. Live and custody are derived at each successor. `member` identifies an event from this same trace. `Step11` and `PoolOrigin11` contain only observation data, no proof fields or preservation conclusions.
- The events/interpretations are the complete faithful effective vault/mint observations for this root, after the adopted failure/rollback rules. Occurrence metadata, selected-copy threading and matching-mint history must come from that trace. Arbitrary synthetic lists are not asserted to be validator executions. Transient rollback writes are not reclassified as Token instructions; the FREEZE root theorem concerns effective endpoint state changes and a successful freeze/thaw occurrence. No failed physical-post=transaction-before assertion is introduced.
- `nonPool_root_none11` takes None at each occurrence as an intermediate case. The final `nonPool_root_initial_none11` instead uses `MintHistory11 ... none`, the **initial** None observation, and the SPL mint post-function projection to derive the all-occurrence property. The initial deployment observation remains unperformed.

All symbolic parameters are universally quantified. The intermediate no-ancestor implication remains in Split11 as an audited stepping stone, not a restriction on the final root theorem.

## Theorems and scope

All full statements appear in ROUND11-STATEMENTS. File abbreviations below are the new `AspisVault<name>.lean` files. Byte lemmas are local symbolic results; the gate is an emitted-source helper; root results are conditional runtime/source-projection refinements. None establishes conservation, deployed artifact linkage, or the release security target.

| Theorem / file:line | Exact result and hypotheses |
|---|---|
| `packed_custody11`, CustodyBytes11:43 | Symbolic head/amount/delegate lengths 64/8/36 and a raw packing equation give `(programOwner,head ++ delegate ++ tail)` for custody. |
| `packed_state11`, CustodyBytes11:52 | Same representation/length hypotheses locate the supplied state at byte 108. |
| `packed_effect_custody11`, CustodyBytes11:71 | Same program owner plus raw amount/state packing with other fields retained gives custody equality. Hypothesis: named `PackedEffect11`, including tail length 56. |
| `occurrence_split11`, CustodySplit11:9 | Both row projections, Initial11, Canonical11, ordinary/live predecessor, membership and predecessor custody equality give the custody/FREEZE split **if no Pool ancestor**. Intermediate only. |
| `freeze_none11`, CustodySplit11:33 | Authority None excludes `FreezeInstruction11`; only hypothesis is that authority observation. |
| `occurrence_or_pool_ancestor11`, CustodySplit11:41 | Same named domain/row/entry hypotheses give Pool-ancestor OR custody/FREEZE split; no ancestry-exclusion premise. |
| `thread_custody11`, CustodySplit11:67 | Both rows, Initial11, Canonical11, ordinary observations, Thread11, predecessor custody equality and live input give final custody equality under the explicit no-ancestor implication. Intermediate only. |
| `occurrence_none11`, CustodySplit11:116 | Same occurrence domain/row hypotheses plus None give state equality in the no-ancestor branch. Intermediate only. |
| `root_inequality_not_ancestry11`, CustodySplit11:134 | `[root,Pool]` starts with root and contains Pool. Hypothesis: distinct supplied keys (unused by construction). Interface witness, not an execution counterexample. |
| `freeze_preserves_custody11`, CustodySplit11:143 | Same-owner raw copies differing only at state 1→2 preserve NEW custody and differ in OLD configurationBytes. Hypotheses: head/amount/delegate lengths 64/8/36, same owner and the two raw equations. Retains round-10 counterexample. |
| `nested_no_calls11`, NestedGate11:13 | Any returned emitted processor trace at observed unequal stack/top heights has empty primitive log. Hypotheses: actual wrapper/constant equations, height inequality and returned source computation; answer/log arbitrary, no success premise. |
| `nonPool_signer_absent11`, NonPool11:12 | Canonical PDA, root≠Pool and the adopted faithful origin/stack projection imply no selected event has that PDA signer. No configuration hypothesis. |
| `nonPool_occurrence_split11`, NonPool11:23 | Both custody rows plus origin projection, named initial/canonical/live/ordinary/entry domain and root≠Pool give custody equality and state equality-or-authorized-freeze/thaw for the selected member. No ancestry exclusion. |
| `nonPool_root_split11`, NonPool11:47 | Same rows/domain plus ordinary observations, Thread11, entry equality and live input give final custody=initial, live output, and state equality OR a freeze/thaw member in this root. No assumption of the requested output equalities. |
| `nonPool_root_none11`, NonPool11:96 | Same root hypotheses plus None at every member give custody and state equality. Intermediate None formulation. |
| `mint_none_persists11`, FreezeAuthority11:31 | The adopted SPL None post-function projection plus actual `MintHistory11 ... none` imply None for every occurrence. No assumed all-prefix None. |
| `nonPool_root_initial_none11`, FreezeAuthority11:51 | Full non-Pool root domain/row/threading hypotheses plus actual initial-None mint history and the SPL mint post-function projection give custody equality and state equality. |

No axiom is added, no concrete large recurrence/numeral is reduced, and no PlatformWord64 premise or native decision procedure is used.

## Validation and receipts

[ROUND11-COMPILES](VAULT-CONFIG-ROUND11-COMPILES.json) retains **every attempt**, exact source revision/hash, command/expanded LEAN_PATH, exit, wall time, peak RSS, swap, admission, caps and full audit output. [ROUND11-AXIOMS](VAULT-CONFIG-ROUND11-AXIOMS.json) maps all **72 final emitted externals** to its pinned declaration and trust row; the larger source-gate/root statements expose the dispatcher's external constants even though the gate proof stops before dispatch. All final dependencies are the three accepted logical axioms and pinned emitted externals. No unmapped external, forbidden final axiom, behavioral axiom, or elaboration placeholder is accepted.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| VAULT-CONFIG-r11-split-01 | 1 | 0:01.88 | 4672056 | 0 |
| VAULT-CONFIG-r11-bytes-01 | 0 | 0:01.89 | 4685600 | 0 |
| VAULT-CONFIG-r11-spl-01 | 0 | 0:01.69 | 4665932 | 0 |
| VAULT-CONFIG-r11-runtime-01 | 0 | 0:01.82 | 4663424 | 0 |
| VAULT-CONFIG-r11-split-02 | 1 | 0:00.07 | 202644 | 0 |
| VAULT-CONFIG-r11-projections-01 | 0 | 0:01.72 | 4664672 | 0 |
| VAULT-CONFIG-r11-bytes-02 | 0 | 0:01.84 | 4685992 | 0 |
| VAULT-CONFIG-r11-projections-02 | 0 | 0:01.71 | 4664388 | 0 |
| VAULT-CONFIG-r11-split-03 | 0 | 0:01.79 | 4679288 | 0 |
| VAULT-CONFIG-r11-spl-facade-01 | 0 | 0:01.69 | 4660628 | 0 |
| VAULT-CONFIG-r11-runtime-facade-01 | 0 | 0:01.62 | 4660368 | 0 |
| VAULT-CONFIG-r11-gate-01 | 0 | 0:01.18 | 2751448 | 0 |
| VAULT-CONFIG-r11-origin-01 | 0 | 0:01.81 | 4685356 | 0 |
| VAULT-CONFIG-r11-nonpool-01 | 0 | 0:01.74 | 4686112 | 0 |
| VAULT-CONFIG-r11-freeze-authority-01 | 0 | 0:01.74 | 4682780 | 0 |
| VAULT-CONFIG-r11-origin-facade-01 | 0 | 0:01.66 | 4668632 | 0 |
| VAULT-CONFIG-r11-stack-facade-01 | 0 | 0:01.64 | 4668908 | 0 |
| VAULT-CONFIG-r11-freeze-facade-01 | 0 | 0:01.70 | 4669580 | 0 |

The first attempt had grouped structure-field binder elaboration errors; source was changed. The second split attempt exposed X21's earlier `contracts` directory shadowing; keyed facades and top-level projection modules fixed it. Later successful sources expose Token-program and ordinary-authority guards. Every final file has an exit-0 entry for its exact committed hash. No unchanged full regression ran.

Every launch checked HOLD immediately beforehand, ran serially in its own FV_CAP_G=8 `fv_slot.sh` scope, and used `lean -j1 -M7000 -DElab.async=false`. MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, no OOM events. Exact path: `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`. The first two overlays were read-only. The fresh X21 lane overlay (retaining this lane's accepted X21 objects) precedes joint/out. No retired lane/X20 Pool object or copied object tree was used. `x20/aeneas-objs` is the Aeneas-library root in the sealed X21 environment, not a retired Pool overlay.

[ROUND11-REUSE](VAULT-CONFIG-ROUND11-REUSE.json) records rechecked verifier raw hashes, Pool emission 4d5140e0925 hashes, unchanged round-10/round-1/dispatcher dependencies, accepted round-9 transitive source/object evidence and comparison of every sealed X21 program object with REKEY-X21 round6 FINAL-GUARD. Lane footprint 118,996,517 bytes, below 3 GB. No package-wide replay, deployment query, runtime suite, SBF build or unchanged full regression ran.

Landing review: [ROUND11-LANDING](VAULT-CONFIG-ROUND11-LANDING.json), `review_landing.py HEAD origin/future-version`. This checks branch/evidence consistency, not fulfillment of the overall security contract.

## Handoff

Established: exact custody projection excluding state byte 108; non-Pool-root custody preservation from the adopted projections, including nested Pool attempts via the pinned source's pre-dispatch CPI gate; separate FREEZE provenance/authorization and initial-None persistence/state equality; deployment-check line naming non-None freeze authority as AVAILABILITY trust. Round 9 is explicitly split and round 10's counterexample remains unchanged and proves old-projection inequality alongside new-projection equality.

Retained assumptions: adopted full SPL/runtime semantics and complete source/trace/decoder/stack-height observation linkage, canonical/address/history and ordinary-vault-authority domain, physical initial image/threading and matching-mint history. These are spelled out above and in full statements; none is claimed measured or silently discharged. No new behavioral trust is adopted. Gate behavior, signer exclusion, packing/custody induction and initial-None propagation are proved rather than supplied as hypotheses.

Validation run: twelve exact final focused X21 targets, seventeen theorem axiom audits; failed/intermediate changed-source attempts retained. Reused: accepted unchanged objects/source closure and round-10 counterexample; no package/full regression replay.

Remaining blocker for the overall lane target: other Pool-handler equalities and eventual composition/physical deployment linkage, not the non-Pool conditional split proved here. Next deliverable: the requested AS8I/AS8C/AS8D custody-field equalities under RuntimeFaithfulPool6, then transaction composition with these non-Pool results. Out of scope this round: **the AS8I/AS8C/AS8D equalities; conservation; the deployment observation itself**.

Status: target not yet established.
