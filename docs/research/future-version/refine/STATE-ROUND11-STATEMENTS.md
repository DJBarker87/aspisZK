# STATE round 11 — partial marker-preservation results

18 November 2026. To zk-73. **Status: target not yet established.**

The complete successful-root theorem over AS8I/AS8C/AS8D/ASQ8 and the sequence double-spend theorem are **not delivered**. The largest completed fragment is occurrence-local System funding/payer exclusion and source-derived AS8I vault/Token-call exclusion. These results contain no all-entry preservation, all-handler disjointness, or sequence-uniqueness premise. No successful-root marker-mutation witness was found or compiled.

The branch remains `aspis/state-20261117`. The first operation after reading the worktree state merged future-version from `97135f48dee` to `cacfdc3c72a`. P1-ACC rounds 35–36 subsequently landed and were merged at `45fbda9fec3`. All STATE rounds 1–10, STATE-REKEY, the common brief, repository AGENTS and pin rules were read. Historical “unadopted” labels in earlier source/receipts are superseded by the statuses below; their unchanged bytes and receipts were retained.

## Completed fragment and exact theorem output

[STATE-ROUND11-CHECKS.md](STATE-ROUND11-CHECKS.md) preserves every public `#check` and final `#print axioms` output literally, including every binder. Principal declarations:

- `AspisRefine.State.Funding11.payer_exclusion11`: successful System funding at the supplied **actual physical predecessor**, under adopted `poolSystemFundingOwner10`, excludes any account whose owner there differs from System. `seeded_marker_payer_exclusion11` specializes it to an existing marker with the explicit selected-program observation `program ≠ system`. This uses no PDA, signature, or private-key argument.
- `marker_alias_forces_system11`: without that observation the exact conclusion is `payer = markerKey → program = system`. This guards against silently deleting the distinction premise.
- `system_marker_fields11`: reuse the adopted System footprint to preserve a marker's owner, full data and length at a System occurrence, **including target aliases**. `system_funding_marker_unchanged11` gives literal full AccountCopy equality (also lamports) when its target differs; target freshness is still an explicit local application obligation here.
- `initialize_token_call11` / `initialize_computed_token11`: invert the emitted AS8I vault initializer and its existing logging runtime. The Token CPI uses infos `[vault,mint,tokenProgram]`, copy index 0, and has exactly the vault writable. Its actual ordered log is `pre ++ [invoke_copy_v1 ...]`; all prior System operations remain in `pre`. The emitted call/instruction is retained, not replaced by a modeled CPI.
- `initialize_computed_marker_exclusion11`: combine that exact logged call with the actual accepted vault planner. Every old marker is absent from this instruction's writable set. Entry bytes and the later runtime state are kept separate.
- `initialize_plan_vault11`: the actual eight-lane AS8I planner validates mint index 9 and vault index 10, and returns the same vault preparation. `initialize_root_vault_exclusion11` consumes the exact **adopted** `AspisContracts.EntryOwner` row and excludes an old marker at root position 10. `entry_owner_compat11` discharges STATE's opposite-oriented `EntryOwner8` equation from it.

These are helper/stage results. In particular the helper call and planner have not yet been assembled into a proof classifying **every** CPI and WRITE of a successful dispatched AS8I root. Their names must not be used to claim the whole root.

## Every premise and its status

| Premise | Status and complete assertion / authoritative definition |
| --- | --- |
| `RuntimeFaithfulPool6` | **Adopted, reused**, not yet applied to a complete root preservation result. `contracts/RuntimeFaithfulPool6.lean` imports the unchanged `AspisStateRuntime6.lean`: `root.RootSuccess → ∀ log, processTrace5 program accounts data [] = .ok (.Ok (),log) → root.post = fold unsigned signed verifier writePost root.pre log`. |
| `RuntimeAtomic6` | **Adopted**, OWNER-DECISIONS-20261118 item 3.1. Exactly `transaction.committed = false → transaction.after = transaction.before`. Existing X21 `Runtime6.failed_transaction_unchanged/fields` and satisfier/violator receipts are reused; unused by these successful local stages. No separate call-error frame is inferred from it. |
| `AspisContracts.EntryOwner` | **Adopted, used**, item 3.2. Exactly `∀ i a, Slice.index_usize accounts i = .ok a → (root.pre a.key).copied_owner = a.owner`. P1-ACC rounds 35–36 supply its nonempty satisfier and violator. `entry_owner_compat11` proves the old STATE orientation; `initialize_root_vault_exclusion11` consumes the adopted definition directly. |
| `poolSystemFundingOwner10 call before` | **Adopted, used**, item 3.3. Exactly `∀ system payer target config, system_program.id = .ok system → systemCall5 (instruction call) payer target config true → System5.success call → (before payer).copied_owner = system`. `before` must be this actual call's predecessor, not an arbitrary root entry substituted for it. Round 10's joint satisfier and violator remain unchanged and X21-rekeyed. |
| `RuntimeOwnerChange8` | **Adopted**, item 3.4, corrected VAULT-CONS round 9. Exactly `program = oldOwner ∧ writable = true ∧ ∀ b ∈ data, b = 0#u8` on an actual owner-changing runtime atom. Reused definition/satisfier/violator; unused by this partial fragment. Its raw-atom instantiation and fold application remain owed; it is not assumed at arbitrary root endpoint differences. |
| `poolSystem u s` | **Adopted, reused and used**, exact `contracts/RuntimeCpi_poolSystem.lean`. Successful raw unsigned/signed System calls, identified by `systemCall5`, satisfy `systemFields5` on the same `poolEffect`; no restatement or strengthening. `System5.occurrence_fields/fields_vault` discharge the local field-preservation conclusion. |
| `eqRow` | **Adopted SDK row, reused and used**: `∀ p q, Pubkey.PartialEq.eq p q = .ok (decide (p = q))`, exact `SdkTypeModels_poolPubkeyEq.lean`. |
| `borrow` | **Adopted byte boundary, reused and used**: each successful `try_borrow_data` and dereference on account `a` returns `(before a.key).copied_data.deref`. Exact `S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean`; the physical state parameter in the displayed theorem is retained. |
| `clone` | **Adopted SDK row, reused and used**: `∀ a b back, AccountInfo.clone a = .ok (b,back) → b = a`. Exact `S2TrustedSdkBorrow_poolAccountInfoClone.lean`. |
| `metas` | **Adopted SDK constructors, reused and used**: `AccountMeta.new key signer = .ok {pubkey:=key,is_signer:=signer,is_writable:=true}` and `new_readonly` is identical with `is_writable:=false`. Exact `SdkInstructionBuilders_poolAccountMeta.lean`. |
| `systemId`, `built`, `ok` | **Local occurrence observations, not new runtime rows**: `system_program.id = .ok system`; actual `systemCall5 (instruction call) payer target config debit`; actual raw success `System5.success call`. In a future root proof these must be obtained for every matching occurrence from its source/runtime realization. |
| `programDistinct` | **Explicit local domain condition; root/deployment instantiation still pending**: `program ≠ system`. It is neither an adopted extra row nor silently inferred from marker seeding. `marker_alias_forces_system11` states exactly what can be proved without it. Thus no unconditional selected-deployment payer-exclusion theorem is claimed. |
| `ownerRead` in local stages | **A projection of adopted EntryOwner, discharged in the root-indexed result**: `account.owner = (before account.key).copied_owner`. The displayed standalone helper statements retain it explicitly; it is not claimed for refreshed accounts at later arbitrary predecessors. |
| `planned`, `h`, `accepted` and input indices | **Local emitted-source equations**, full typed versions printed in CHECKS. Includes the actual vault planner result, eight-lane initialization plan, actual initialization runtime/log computation and successful existing-vault validator. `initialize_plan_vault11` derives indices 9/10 from source. No statement here assumes all root entries preserve markers. |
| `marker` | **Selected-account domain**, unchanged `Fold8.ExistingMarker8 program before key`: Pool ownership, `page_bytes_are_zero = .ok false`, byte length 208, and existence of an emitted successful marker decode. No PDA/non-signing property is hidden in this definition. |
| `freshTarget` | **Pending source application obligation** in the stronger full-AccountCopy System theorem only: `key ≠ target`. It is not needed for `system_marker_fields11`; round 6/8 fresh-planner exclusion is available for the source-derived instance. |
| Remaining arguments | Arbitrary typed keys, AccountInfos, primitive interpretations, runtime states, root, plan, bytes and source inputs. These carry no implicit source occurrence identity, transaction threading, marker invariance or uniqueness condition. |

The four newly adopted rows are hypotheses of the existing adopted runtime trust class, **not new axioms**. Only EntryOwner and funding-owner are consumed by the newly completed fragments. Atomicity and OwnerChange remain available named adopted hypotheses for the unfinished composition. No row is asserted globally over every arbitrary physical state merely because a stateless emitted invoke returns success.

## P1-ACC, NULLIFIER and VAULT composition

P1-ACC is no longer pending: cite `AspisRefine.State.MarkerOwner35.root_marker_size`, `AspisMarkerOwner35X21.lean`, receipt `P1-ACC-r36-marker-x21-1` in `P1-ACC-ROUND36-COMPILES.json`. It discharges the displayed entry-equality premise and proves root-exit Pool ownership and exactly 208 bytes for the newly written marker under adopted rows. It does not itself give the all-old-marker preservation/sequence induction.

Reuse NULLIFIER rounds 1–3, especially `AspisRefine.PublishedNullifier.returned_nullifier_model` in `AspisPublishedNullifier.lean`, and the existing STATE admission/image provenance. The remaining join must identify the SAME terminal request nullifier, returned model/public bytes, authenticated marker key and post-write encoded/decoded nonzero marker across the committed sequence. Equal request nullifiers must select the same authenticated marker; a first committed spend's marker must persist to the second admission. No one-note/one-nullifier claim follows without the separate extraction/commitment-binding argument on both spends.

Reuse VAULT-CONFIG `committed_sequence13`, VAULT-CONS `AspisVaultSequenceSolvency17` and their raw trace/owner-change projections. They are not premises implying marker preservation. They provide the existing `Execution21`/`Transaction21`, root/transaction state threading and raw-trace decomposition to consume alongside the marker invariant. No new transaction carrier was introduced here. The remaining joined theorem must use the SAME roots, physical endpoints and ordered committed transaction sequence for STATE, NULLIFIER and VAULT-CONS, including multiple roots in a transaction and separate rollback. Those VAULT results were cited, not recompiled or re-proved.

## Exact next step

First instantiate the System results on actual computed occurrences and justify `programDistinct` for the selected Pool execution; then reconstruct AS8I, AS8C and AS8D WRITE lengths at **each actual fold predecessor**, derive all WRITE target exclusions (including ASQ8), and connect the AS8I stage result to the full dispatcher log. Retain ASQ8's existing X21-rekeyed WRITE bounds from round 9. Consume every System/Token/verifier/WRITE case to prove the all-four-handler fold, and only then apply `RuntimeFaithfulPool6`.

After that, combine P1-ACC's newly owned 208-byte marker with the encoded/decoded nonzero/nullifier result and admission exclusion, prove root/transaction/sequence induction on the reused physical carrier, and derive two committed terminal positions have distinct nullifiers. Failed transactions use the now-adopted `RuntimeAtomic6` equality. **No composition or induction is claimed by this pass.**

## Validation

Only distinct new/changed source snapshots were compiled through `fv_slot.sh`, 60-second budgets, default 8 GiB, no swap, Lean 4.36.0-rc2 and X21. Literal expanded LEAN_PATH is recorded in every entry: STATE overlay, Stream A overlay, then env/x21's pool-bind path. No REBUILD-X20 root was used. Six final modules have byte-matching exit-0 receipts and no sorryAx; all inventories are subsets of STATE's existing X21 external inventory, modulo existing namespace qualification. This does not discharge emitted externals.

| Module | Final attempt | SHA256 | Wall | RSS KiB |
| --- | --- | --- | --- | --- |
| `AspisStateEntryOwner11` | `STATE1-r11-entryowner11-1794985584630069000` | `367d76557a35b3b3d035a07c0c7c891daa7d93e429f90c1f9454c8b8a9e77d8e` | 0:02.58 | 4657280 |
| `AspisStateInitializeExclusion11` | `STATE1-r11-initializeexclusion11-1794985044779359000` | `3f0e539d5c37e9e96e81e710f91d626f1abfb1ce49129b2949aed154437b2de4` | 0:02.48 | 4671416 |
| `AspisStateInitializeLog11` | `STATE1-r11-initializelog11-1794985365109582000` | `e99357e30839e5989bfd0a3c62a989f373840c3626701418981cf9b5d3e700a3` | 0:02.70 | 4660744 |
| `AspisStateInitializePlan11` | `STATE1-r11-initializeplan11-1794985569131645000` | `9c065c6b5976e0bd70ee05a4a09395ee58b04fff83f7c01a074bdf2145aa1979` | 0:02.96 | 4677196 |
| `AspisStateInitializeToken11` | `STATE1-r11-initializetoken11-1794985295531595000` | `4c6f54349872e8a1c4aaf6acf7e4c6f2459a2799dfe126ded7753ee207060f47` | 0:02.85 | 4672888 |
| `AspisStateSystemFunding11` | `STATE1-r11-systemfunding11-1794984783264092000` | `f488b8d0260af0820bf53c2ea24c7c3d5ee63e89ca824550d4c943b18bedb037` | 0:02.34 | 4655260 |

All 19 attempts, including failed proof snapshots and two import failures, are preserved in COMPILES. A broad source tactic reached the default heartbeat limit and was replaced by explicit bind inversion; no limit was raised. A copied partial `contracts` package directory shadowed the complete package in Stream A; only that newly copied object and its empty directory were removed, and P1-ACC's identically sourced top-level `EntryOwnerX21` object was reused instead. ENTRY-REUSE records both the correction and final object/source hashes. Subsequent new source snapshots compiled against the restored path. No existing object or source was modified.

The record validator first rejected planted wrong source hashes, nonzero exits, nonliteral LEAN_PATH, sorryAx and unknown axioms, then accepted final records. REUSE checks direct unchanged STATE source/object hashes against their existing X21 receipts; the transitive re-key evidence is cited. This is focused compilation, not a full coherent replay. No unchanged Lean rerun, Rust change/build, emission, deployment, wallet operation, key cleanup or publication ran.
