# Round 12 — Pool-handler custody and freeze statements

This is the **Round 12 append by continuation** to [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md), preserving the accepted rounds 4–11 new-files-only convention. The original record and its round-11 lead review are unchanged. That review accepts the non-Pool split and requests exactly this next deliverable. Merged `origin/future-version` first, fast-forward `513e594ed55` to `dd14a5a3cfa65ed266b2c009e69144f4650dfd5d`.

**Established conditionally:** for a committed successful Pool AS8I (on an existing selected vault after initialization), AS8C or AS8D root, round 11's `custodyConfigurationBytes` is unchanged and `stateByte11` is unchanged. The state result is stronger than “unchanged unless mint-authorised Freeze/Thaw”: none of these handlers emits either opcode. This holds with either Initialized or Frozen at entry and does not require mint freeze authority None. Round 10's counterexample and round 11's non-Pool Freeze/Thaw exception remain unchanged.

The result is [handler_custody_freeze12](../lean/refine/AspisVaultPoolHandlers12.lean#L25). It is a conditional successful-root source/runtime refinement, not a composed security theorem or a deployment observation. **EntryOwner and RuntimeAtomic6 remain named and pending.** Out of scope: **composition over a whole transaction sequence (next); conservation; the deployment observation**.

## Exact statement and source connection

[ROUND12-STATEMENTS](VAULT-CONFIG-ROUND12-STATEMENTS.md) gives every final numbered source, full theorem statement and definition, and complete final axiom output. The principal result is:

```lean
custodyConfigurationBytes (root.post key) = custodyConfigurationBytes (root.pre key) ∧
stateByte11 (root.post key) = stateByte11 (root.pre key)
```

Its exact quantified domain is the unchanged round-11 initial clean image, custody equality from entry to that initial image, and `Live11` at entry; the actual successful processor log; and the actual AS8I/AS8C/AS8D handler computation yielding that SAME log. `Write6.SourceLog` stores that computation, not an effect or preservation assertion. `kind ≠ .terminal` selects precisely these three constructors of the four-constructor `HandlerKind`. There is no externally selected safe log, prefix-preservation callback or assumption of the desired postcondition. The final statement keeps the initial image separate from entry: a Frozen entry need not pass the source parser's Initialized-only check. Entry-to-initial custody equality is the round-11 induction invariant, not a claim that entry equals initial in amount/state.

The other lead's endpoint row is cited through [contracts/RuntimeFaithfulPool6.lean](../lean/refine/contracts/RuntimeFaithfulPool6.lean), importing its unchanged definition at `AspisStateRuntime6.lean:28`. It is **not redefined**. As in round 11's packaging workaround, actual imports use the top-level module because the read-only earlier `contracts` directories shadow new lane facades. RuntimeFaithfulPool6 is an endpoint fold for **the computed processTrace5 log** at this occurrence. Its source/root occurrence identity and primitive interpretations must be linked to actual execution. It supplies no callee behavior, byte invariant or write exclusion by itself.

The source proof derives `GoodEntries12`: every Pool call has the accepted `SafeIx` builder/tag provenance, there are no verifier entries, and WRITEs remain separately classified by round 6. This includes every call and every WRITE of each successful computed handler, not only its last operation. System builder rows prove that a `SystemBuilt` instruction cannot be a Token instruction. Thus any Token CPI in the selected handlers has tag 12 (TransferChecked) or 18 (InitializeAccount3). For a selected existing initialized clean non-native vault, TransferChecked changes only its amount; InitializeAccount3 cannot reinitialize it. Frozen/error cases have no effective data mutation. The raw byte effects imply round 8's stronger configuration equality, which is projected to round 11's custody and state separately.

The ordered fold follows round 8's CPI/WRITE pattern: advance the actual supplied interpretations at each occurrence; maintain custody=initial and live input at every CPI; use accepted round-6 `every_write_ne_vault` and the unrelated-key write frame for every WRITE; finally apply RuntimeFaithfulPool6 to the SAME computed log. No root-entry physical state is substituted for a later CPI predecessor. Round 8's `Token4.bytes_configuration` is reused unchanged. Unlike round 8's target-account write argument, only an unrelated-key frame is needed here: no write target's physical range or length is asserted from this projection.

## Trust projections and every hypothesis

All new behavioral definitions are Prop-valued projections of rows already in force. They are defined inside `namespace AspisX2`, with keyed `contracts/` facades. They introduce no axiom or new trust adoption. The raw contracts and all their quantifiers are printed in ROUND12-STATEMENTS. Their application to physical execution remains conditional.

- `AspisContracts.SPL_LEGACY_EXEC21.poolAmount12`, Effects12:23: for the existing clean non-native initial domain, a live predecessor with retained custody bytes, and a Token instruction with tag 12/18, supplies raw `transferBytes4`: same owner and either identical bytes or replacement of exactly amount `[64,72)` by eight bytes. The supplied unsigned/signed functions are literally the fold parameters. It supplies no whole-log, custody, state or root equality. The clean source excludes delegate/allowance changes; a distinct destination retains its delegate fields. Self-transfer and rejected calls are unchanged. An already initialized account rejects InitializeAccount3. No amount/conservation equation is supplied.
- `AspisContracts.RUNTIME_CUSTODY21.poolForeign12`, Effects12:36: the existing foreign-program owner/data exclusion, projected on the same invocation interpretations for a Token-owned selected key. This is the same operational ownership fact used in round 11, not Pool-PDA signer exclusion. It needs no new canonical-PDA or no-ancestor restriction. Lamports are unconstrained.
- `AspisContracts.AccountWriteBoundary.poolFrame12`, Effects12:45: unrelated keys are unchanged by a direct write, including a rejected write. This is the form-2 account-write frame projection, not a claim about data/ranges/owner/lamports of the written key. The earlier guarded successful-write contract is unchanged. Round 6 proves each actual WRITE targets a different key; that fact is not a root hypothesis.
- Per-CPI rejected-effect rollback in these projections is the adopted full SPL/runtime semantics. It is distinct from the **pending whole-transaction RuntimeAtomic6** and supplies no failed-transaction endpoint equation.

Source references for these projections are rechecked in [ROUND12-SOURCES](VAULT-CONFIG-ROUND12-SOURCES.json): Token reference `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, processor InitializeAccount3 common implementation at 84–138 (AlreadyInUse before packing), TransferChecked at 227–340 (frozen rejection, delegate handling, self-transfer, amount packing), account packing at state.rs:151–183 and optional-payload packing at 253–285. For None optional fields, packing retains the unused payload. Exact reference hashes match round 11. This is evidence for the adopted semantics, **not a measured deployed Tokenkeg image**. The inherited adopted row text is quoted in the unchanged imported `AspisVaultFreezeGap10` and `contracts/RuntimeCpi_poolTokenTransferChecked`.

All remaining principal-theorem hypotheses, with justification:

1. `u,s,v,w`: arbitrary symbolic primitive interpretations, shared literally by the row projections and RuntimeFaithfulPool6. No identity substitution or physical-state satisfier is used.
2. `builders : SystemBuilders12`: conjunction of the seven existing SDK System builder rows (`poolCreateAccount`, `poolTransfer`, `poolAllocate`, `poolAssign`, and seeded create/allocate/assign) and `poolSystemTokenDistinct`. The definition contains only those unchanged contracts, no state/conclusion field. These are the same round-1/round-8 builder facts.
3. `eqRow : SdkTypeModels.poolPubkeyEq`: unchanged pinned key-equality contract needed by accepted source WRITE ownership proofs.
4. `Initial11 token mint pda initial`: the named round-1/round-11 initial clean image, successful emitted parse, matching mint/authority, Token program owner/constant and `Clean`. Physical initial image/decoder linkage is an application obligation. No new initial amount restriction is added.
5. `entry`: entry's custody equals initial custody, the round-11 invariant at the selected root's input. Amount and state may differ. `live`: entry's state is Initialized or Frozen; source error paths remain possible and no Frozen input is silently excluded. The fold derives this invariant at successors from its unchanged state byte.
6. `systemId`, `program ≠ token`, `system ≠ token`: named target-program identities/distinctness required by the accepted WRITE key-exclusion theorem. The Token constant comes from Initial11. No platform-width assumption is used.
7. `entryOwner : Primitive3.EntryOwner accounts root`: exactly the named pending owner-only input-metadata correspondence, unchanged from round 3/P1-ACC round 34. It is not claimed adopted or discharged.
8. `runtimeFaithfulPool6` and `rootSuccess`: the other lead's unchanged adopted successful-root endpoint row and committed-success domain. The literal computed log is supplied by `computed`; its identity with the handler log is `source`, and `otherHandlers` selects the requested handlers. These are concrete source equations, not preservation assertions. Their physical occurrence linkage remains required.

The separate `failed_custody_freeze12` uses only a transaction, its named **pending RuntimeAtomic6**, a failed-commit flag and a key. It projects that conditional whole-account rollback equality into the two requested observations. It does not discharge RuntimeAtomic6 or infer a failed-root equality from successful-source facts.

## Theorems

Every full statement, including local helper premises, is in ROUND12-STATEMENTS. File abbreviations below are `AspisVaultPool<name>.lean`; all theorem names are in `AspisRefine.Pool.VaultConfig.Handlers12`.

| Theorem / location | Classification and exact effect |
|---|---|
| `configuration_split12`, Effects12:53 | Local symbolic byte lemma: round-8 configuration equality plus both lengths ≥72 implies custody and state equality. |
| `good_append12`, Source12:18; `good_pool12`, Source12:22 | Local log lemmas: append shape iff both shapes; GoodLog yields mapped Pool-entry shape. |
| `root_shape12`, Source12:41 | Emitted root-page WRITE log preserves GoodEntries12 from its input. |
| `initialize_writes_shape12`, Source12:48 | Same for all nine initialization WRITEs. |
| `checkpoint_writes_shape12`, Source12:56 | Same for checkpoint/master WRITEs. |
| `deposit_writes_shape12`, Source12:64 | Same for deposit lane/root-page WRITEs, including both AppendOne writes. |
| `initialize_shape12`, Source12:80 | Computed successful AS8I log has source-derived GoodEntries12. |
| `checkpoint_shape12`, Source12:103 | Computed successful AS8C log has source-derived GoodEntries12. |
| `deposit_shape12`, Source12:126 | Computed successful AS8D log has source-derived GoodEntries12. |
| `raw_split12`, Fold12:23 | Raw amount packing and input length ≥72 yield custody/state equality via unchanged round-8 Token byte lemma. |
| `same_data_split12`, Fold12:36 | Raw owner/data equality yields both projections. |
| `pool_step12`, Fold12:50 | One actual fold CPI preserves custody/state under adopted projections, builders, Initial11, predecessor custody/live and source SafeIx. |
| `fold_split12`, Fold12:85 | Ordered fold induction on source GoodEntries12 and WRITE key exclusion. Intermediate only; source-facing root theorem discharges shape and exclusion. |
| `handler_custody_freeze12`, Handlers12:25 | Conditional successful-root refinement for exactly AS8I/AS8C/AS8D. Both endpoint projections equal entry. |
| `failed_custody_freeze12`, Handlers12:67 | Separate conditional rollback projection under named pending RuntimeAtomic6. |

## Validation, receipts and reuse

[ROUND12-COMPILES](VAULT-CONFIG-ROUND12-COMPILES.json) records every attempt, exact source hash/revision, command, expanded LEAN_PATH, exit, wall time, peak RSS, swap, admission/caps and full stdout/stderr including axiom audits. There are eight exact final Lean sources, all clean in X21. [ROUND12-AXIOMS](VAULT-CONFIG-ROUND12-AXIOMS.json) records 19 final audits: all sixteen new theorems and three boundary definitions. The output contains 117 printed external labels, normalizing to **72 distinct pinned externals** (short and fully-qualified names are retained and mapped). Each has its pinned declaration and trust row. Only the three accepted logical axioms and these emitted externals occur; no final forbidden/unmapped axiom occurs.

Every launch checked `W/p0/HOLD` absent immediately before its own serial `FV_CAP_G=8 fv_slot.sh` scope. Exact environment:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)
```

The first two overlays were read-only. The lane's X21 overlay retains accepted X21 objects and precedes `x21env/joint/out`; no retired lane/X20 Pool object tree was used or copied. Every compile used `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. No OOM, cap increase or swap occurred. `x20/aeneas-objs` is the sealed X21 library root, not a retired Pool overlay.

| Attempt suffix (`VAULT-CONFIG-r12-`) | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| effects-01 | 1 | 0:01.67 | 4684196 | 0 |
| effects-02 | 1 | 0:01.74 | 4690124 | 0 |
| effects-03 | 0 | 0:01.83 | 4698812 | 0 |
| effects-04 | 0 | 0:01.75 | 4699388 | 0 |
| source-01 | 1 | 0:16.86 | 4758872 | 0 |
| source-02 | 1 | 0:16.72 | 4768024 | 0 |
| source-03 | 1 | 0:09.76 | 4791348 | 0 |
| source-04 | 1 | 0:09.90 | 4791964 | 0 |
| source-05 | 1 | 0:09.82 | 4789660 | 0 |
| source-06 | 0 | 0:09.86 | 4832236 | 0 |
| source-07 | 0 | 0:10.04 | 4832488 | 0 |
| fold-01 | 1 | 0:00.51 | 1578288 | 0 |
| fold-02 | 0 | 0:01.85 | 4709068 | 0 |
| handlers-01 | 1 | 0:01.76 | 4696344 | 0 |
| handlers-02 | 0 | 0:01.78 | 4706876 | 0 |
| handlers-03 | 0 | 0:01.74 | 4707236 | 0 |
| runtime-facade-01 | 0 | 0:01.70 | 4668748 | 0 |
| spl-facade-01 | 0 | 0:01.70 | 4687960 | 0 |
| foreign-facade-01 | 0 | 0:01.64 | 4686400 | 0 |
| write-facade-01 | 0 | 0:01.63 | 4686792 | 0 |

Early attempts had binder/macro hygiene and dependent-log equation elaboration errors; all failed outputs are retained, never counted as final evidence. Source-02's broad context simplification exhausted its ordinary heartbeat allowance; the proof was restructured to use explicit append shape and product equation decomposition. No limit was raised. Fold-01 launched before its source import had a clean object and failed on that missing object; the now-clean source supplies fold-02. Effects-04 supplies the exact committed-source receipt after early uncommitted preflight. Source-07 adds the two missing helper axiom audits after source-06. Handlers-03 generalizes the input domain to retain Frozen entries via the initial custody invariant; handlers-02 remains valid evidence only for its earlier, more restrictive statement. No unchanged package/full manifest regression ran.

[ROUND12-REUSE](VAULT-CONFIG-ROUND12-REUSE.json) freshly checks all 1,111 refinement-local import source hashes and resolved object hashes; 1,086 unchanged pairs match the accepted round-9 transitive evidence. All 181 located host source files also match. Round-11 bytes/projection evidence and round-8 byte/source lemmas are reused; this is not a fresh full dependency replay. All sealed X21 program objects match REKEY-X21 round6 FINAL-GUARD. Raw Pool Funs/Types recheck to `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`, emission **4d5140e0925**, Pool source pin **25693841f3e**. Verifier raw hashes also match the unchanged pin. Lane footprint is 129,098,367 bytes, below 3 GB. No deployment query, wallet/key operation, transaction, runtime suite, SBF build or emission/library/model edit occurred.

Landing review: [ROUND12-LANDING](VAULT-CONFIG-ROUND12-LANDING.json), `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`. This is evidence/branch consistency checking, not a security-contract acceptance claim.

Final upstream synchronization merged `fe58140b46da39662984fbbf1f79ee375b6a8e4a`; all 1,111 dependency source hashes remain identical to the compiled/reused record. Only unrelated RR/HW-SPEC sources changed upstream; no unchanged proof replay was needed.

## Handoff

Established: AS8I after selected-vault initialization, AS8C and AS8D preserve round-11 custody bytes and the state byte at committed successful roots, under the unchanged RuntimeFaithfulPool6 and the explicitly recorded adopted raw primitive projections. Both Initialized and Frozen entry states are covered by the retained custody/live invariant. Source call/WRITE classification and ordered-fold preservation are proved, not hypothesized. The failed-transaction projection stays separately conditional on RuntimeAtomic6.

Retained: initial/entry custody and live domain; deployed Token semantics/decoder and complete source/physical occurrence linkage; SDK builder/equality boundaries; **pending EntryOwner and RuntimeAtomic6**. No new behavioral trust adoption is claimed. The primitive row facades and complete statements are available for lead audit.

Validation run: eight final focused X21 modules and nineteen axiom audits, with every failed/intermediate attempt retained. Reused: accepted unchanged round-8/9/11 objects and receipt chain, with fresh source/object hashes. Remaining blocker for the overall lane target: whole-transaction sequence composition and physical release linkage. Next deliverable: compose these Pool-handler results and round 11's non-Pool custody/FREEZE split across the complete transaction sequence. Out of scope: **whole-transaction sequence composition (next); conservation; the deployment observation**.

Status: target not yet established.
