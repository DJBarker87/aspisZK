# Round 8 — complete terminal-handler configuration invariant

The **one Round 8 deliverable is complete conditionally on the named boundaries below**: configurationBytes is preserved across the actual TERMINAL handler's entire CPI prefix and its complete combined log, hence from root.pre to root.post under the **adopted RuntimeFaithful31**. EntryOwner and RuntimeAtomic6 remain named and pending. Status: target not yet established.

This is the **Round 8 append by continuation** to [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md), following the accepted rounds 4–7 new-files-only convention. The existing record is unchanged. Read the round 7 lead review at `f83eefa6d6c` and the landing `c0568c4edf5`: only the terminal WRITE-suffix induction/endpoint was accepted; the CPI prefix was specifically left to round 8. Merged origin/future-version first, fast-forward to `c0568c4edf5`; merged the subsequent `cfbf6fd9671` before landing, then the final P3-JOIN round 44 upstream `11030b917325`; that addition is outside this import closure. The later upstream work changes no source in this import closure; compile-free hash collection was refreshed, with no unchanged regression rerun.

**Out of scope:** the other handlers; the RuntimeFaithfulPool6 composition; conservation; the deployment observation. This is a conditional source/physical execution invariant, not a composed security theorem, an all-handler or transaction-history invariant, a new deployment validation, or a proof of the overall soundness target.

## Exact claims and composition

All statements, interpretation parameters, definitions and final #check / #print axioms output appear in [ROUND8-STATEMENTS](VAULT-CONFIG-ROUND8-STATEMENTS.md). Its numbered source is authoritative where Lean elides a term. New namespace: `AspisRefine.Pool.VaultConfig.Prefix8`.

1. [AspisVaultTerminalConfig8.lean](../lean/refine/AspisVaultTerminalConfig8.lean):14, **terminal_cpi_prefix8**: for any physical entry, actual emitted successful terminal computation `h`, the same unsigned/signed/verifier/write interpretations as the account fold, a canonical legacy-Token-owned selected vault and distinct System/Token identities, the named SDK/runtime/callee contracts prove:

   ```lean
   configurationBytes (fold u s v w entry (cpiPrefix8 out) key) =
     configurationBytes (entry key)
   ```

   Here `cpiPrefix8 out = out.takeWhile (fun e => !e.isWrite)`. It is computed from the actual combined log, not an arbitrary supplied safe-call list. The proof recovers actual prepare, verifier and settlement stages from `run` and `terminal_stages`. It proves System preparation's full data/owner preservation, proves the verifier contributes the actual read-only call, and uses the at-most-one actual signed withdrawal TransferChecked. The absent-plan private-transfer branch appends no Token CPI. There is no InitializeAccount3 branch in this handler prefix.
2. Same file:76, **terminal_configuration8** proves the requested complete terminal-handler configuration equality:

   ```lean
   configurationBytes (root.post vaultKey) =
     configurationBytes (root.pre vaultKey)
   ```

   Its full premise list is reproduced in STATEMENTS and itemized below. Actual `terminal_computed_write_bounds9` supplies the ordered physical checked suffix. Round 7's **Fold7.checked_suffix_vault7** is used directly with those predecessor checks and source-derived `Write6.every_write_ne_vault`; no caller-supplied bounds, exclusion, per-step preservation or whole-fold equality is added. `checked_prefix8` identifies this exact split with the canonical actual CPI prefix. The prefix theorem closes that prefix, and adopted RuntimeFaithful31 identifies root.post with the complete actual fold. Thus both AppendOne WRITEs are included through the reused round 7 induction/round 9 bounds. This composes round 7's induction rather than assuming the suffix endpoint is entry.
3. Same file:150, **terminal_failed_configuration8** restates round 7's rollback consequence for any `Transaction21`, named pending `runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction`, and `transaction.committed = false`: configurationBytes after equals before for any key. The statement is generic rollback, with no asserted terminal-handler classification; it is separate from the successful-root theorem and does not treat RuntimeAtomic6 as adopted.

The configuration projection is exactly Primitive3.configurationBytes: program owner plus all data bytes except offsets [64,72), the eight-byte amount. Mint, token authority, delegate tag/key, state, native tag/reserve, delegated amount and close-authority tag/key are retained. No lamports equality or amount arithmetic is claimed.

## Source helpers and their limits

- [AspisVaultTerminalSystem8.lean](../lean/refine/AspisVaultTerminalSystem8.lean):19/25/31/39: raw_signed8, raw_unsigned8, raw_copy_one8, raw_copy_two8 extract raw invoke success from the concrete emitted Solana runtime. The copy versions additionally consume the narrowly named wrapper-success contract below.
- Same file:49, system_log8: induction on a list with exact System-builder provenance and actual raw success at every member; at every recursively advanced physical predecessor a non-System-owned key keeps its full data and owner. The helper's provenance/success premises are discharged by the next source facts; they are not top-level assumptions of the complete theorem.
- Same file:68/101, seed_system8 / marker_system8: recover every actual create-with-seed, allocate-with-seed, assign-with-seed and funding transfer from LoggedSeedCalls and marker_creation_result. Apply round 5's occurrence_vault at each actual physical predecessor. The selected Token-owned key can alias payer or target: no distinct-address premise is added. System cannot change its config unless its predecessor is System-owned, and the induction preserves the non-System owner. Lamports may change.
- [AspisVaultTerminalToken8.lean](../lean/refine/AspisVaultTerminalToken8.lean):23/33/45: push_length8, extend_length8, data_shape8 prove symbolic header/length facts on the small TransferChecked builder data. No large concrete byte normalization is performed.
- Same file:58, checked_instruction8: the source checked-value planner produces **exact tag 12, length 10, Token program, source meta at 0 and destination meta at 2**. SafeIx's old tag-12-or-18 predicate is not used as TransferChecked provenance.
- Same file:81/115, identity_domain8 / terminal_domain8: recover the actual AccountInfo reads/parses and source checks. Source is Clean (no delegate, zero delegated amount, no close authority, non-native); destination is non-native. Source and destination are distinct by the successful exact-five check. The exact writable set and instruction come from this same accepted plan, including private-transfer exclusion when the plan is `some p`. No externally supplied clean-state or writable-set premise appears in terminal_cpi_prefix8 or terminal_configuration8.
- Same file:158, physical_domain8: joins those actual reads to entry with poolTryBorrowDataBytes and transports the data through full System/verifier configuration identity to the **actual physical settlement predecessor**. The local helper's config premise is discharged by source System preparation and read-only verification in terminal_cpi_prefix8. It is not a new boundary contract. If the key aliases destination, only destination non-native is used, with source cleanliness vacuous by source/destination distinction.
- [AspisVaultTerminalPrefix8.lean](../lean/refine/AspisVaultTerminalPrefix8.lean):12/20/31/49/58: take_write8, rootWrites_prefix8, terminalWrites_prefix8, noWrite_prefix8, checked_prefix8 identify the canonical actual CPI prefix without changing the log or assuming WRITE effects. They cover both page variants and the final marker WRITE.
- Same file:73, settlement_config8: the actual computed signed-copy-two settlement uses round 4's byte-effect contract on writable selected keys, with the physical domain above; other keys use the existing copy-two frame contract. It has only source planning and computed-stage equations plus explicitly intermediate entry-to-predecessor config equality; the successful-root theorem supplies all of these. Amount bytes are symbolically erased by round 3's replacement lemma.

These are local source/helper theorems until composed in terminal_cpi_prefix8 and terminal_configuration8. Their complete hypotheses are visible in STATEMENTS; none is silently promoted to an implementation instance or a whole-component security claim.

## Hypotheses, boundaries and pending clauses

The full successful theorem retains these exact existing round 7 parameters/contracts, with the same physical interpretations used by Faithful31.fold:

- `eqRow : SdkTypeModels.poolPubkeyEq`; `clone : S2TrustedSdkBorrow.poolAccountInfoClone`; `metas : SdkInstructionBuilders.poolAccountMeta`.
- `createExecute : SignedCopyOneSemantics`; `createBoundary : RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute`; `createVisible : ...copyOneState createExecute signed`; `createFrame : ...copyOneFrame createExecute signed`.
- `createMeta : SdkInstructionBuilders.createWithSeedWritable`; `allocateMeta : ...allocateWithSeedWritable`; `assignMeta : ...assignWithSeedWritable`; `transferMeta : ...transferWritable`.
- `unsignedFrame : RuntimeCpi.poolInvokeUnsignedFrame unsigned`; `signedFrame : ...poolInvokeSignedFrame signed`.
- `invoke : InvocationSemantics`; `verifierBoundary : RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke`; `verifierFrame : RuntimeCpi.poolInvokeFrame invoke verifier`.
- `execute : SignedCopyTwoSemantics`; `boundary : RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute`; `frame : RuntimeCpi.poolFrame execute signed`.
- `writePost : WriteDataPostState`; `writeBoundary : AccountWriteBoundary.poolWriteData writePost`; `borrow : S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (root.pre key).copied_data.deref)`.
- **Adopted** `runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime unsigned signed verifier writePost root`, the terminal account-fold endpoint clause, not the retired configuration-effect proposal. No RuntimeFaithfulPool6 is used.

Round 8 additionally consumes the existing accepted `systemRow : RuntimeCpi.poolSystem unsigned signed` (round 5) and `tokenRow : RuntimeCpi.poolTokenTransferChecked unsigned signed` (round 4). These are projections of the adopted RuntimeCpi / SPL-LEGACY-EXEC21 semantics, not new adoptions. They apply to the supplied fold functions, not substitute post-functions.

**One newly spelled-out trust-row projection:** `copySuccess : RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess`. The complete Prop definition is in [AspisVaultSignedCopySuccess8.lean](../lean/refine/AspisVaultSignedCopySuccess8.lean):11 and its canonical keyed entry point [contracts/RuntimeCpi_S2TrustedSdkBorrow_signedCopySuccess.lean](../lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_signedCopySuccess.lean). For each of the signed-copy-one and signed-copy-two wrappers, an actual successful returned copy implies the same raw invoke_signed succeeded. It carries **no callee field effect, configuration preservation, clean-domain assertion or endpoint**. The earlier wrappers' contracts equate opaque wrapper results to their execute interpretation; equality alone supplies no relationship to a separately opaque raw invoke. This missing error-propagation projection is now explicit, not proved from opaque emission and not a new adoption request.

Its justification is the existing Pool externals trust-map form 4, **RuntimeCpi + S2TrustedSdkBorrow**, whose item notes the wrapper invokes then copies after success (research `3dbb6b35d88`, ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv). Checked against pinned Rust `25693841f3e`, `programs/aspis-pool/src/account_write.rs`: invoke_signed_copy_v1:111–130 and invoke_signed_copy_two_v1:158–190 both match `program::invoke_signed`, return its Err immediately, then borrow/copy. Rust source at the pin is the precise basis; no inference from an SDK display name or wrapper result alone is used. The adopted RuntimeCpi wording quoted in round 5 requires successful invoke / invoke_signed for callee semantics, so these are the same invocation's success, not a new operation. The contract is a def, never an axiom or structure.

Packaging detail retained from the first failed import: Lean resolves the nested `contracts` directory through the earlier read-only re-key overlay and does not fall through to the lane for a missing child. The mandated overlay ordering was preserved. The definition lives in a top-level implementation module; the canonical keyed file is a compiled re-export, not imported by the main closure. No read-only tree was modified. Both current sources have final X21 compile receipts.

The remaining factual/domain premises are all explicit:

- Actual `h : run solana ... runtime [] = .ok ((.Ok (),after),out)` and `rootSuccess : root.RootSuccess` select an actual successful terminal computation/root; all values and interpretations remain universally quantified parameters.
- `systemId : solana_sdk_ids.system_program.id = .ok system` and **explicit** `tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token` identify the real programs. Compared with round 7, tokenId makes its phrase “Token-owned vault” precise for callee application. No arbitrary Pubkey named token is silently treated as Tokenkeg; this is the brief's Token-owned-vault domain, not an assumed preservation result.
- `vaultOwner : (root.pre vaultKey).copied_owner = token`; `poolDistinct : program ≠ token`; `systemDistinct : system ≠ token`. These select the already Token-owned vault and distinct program identities, as in the prior round. No distinct-account-key premise, canonical-vault-address premise, platform-width fact, initial clean-byte premise or deployment observation is added.
- **Pending** `entryOwner : Primitive3.EntryOwner accounts root`, unchanged from round 7/P1-ACC round 34:

  ```lean
  ∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
    Aeneas.Std.Slice.index_usize accounts i = .ok a →
      (root.pre a.key).copied_owner = a.owner
  ```

- **Pending RuntimeAtomic6** appears only in the separate rollback theorem, with the exact existing transaction/failed/key premises described above. It is not needed or silently adopted for the successful terminal result.

The standalone prefix theorem uses the subset spelled out in its full statement: no EntryOwner, WRITE boundary, create visibility or RuntimeFaithful31 is needed until the WRITE-suffix/root composition. Existing deployed Token decoder/image linkage remains the SPL-LEGACY-EXEC21 release input; it is not established here.

## X21 receipts and validation

[ROUND8-COMPILES](VAULT-CONFIG-ROUND8-COMPILES.json) retains **all 24 attempts**, including errors and compiler-generated error axiom output, with exact target, Lean and capped launch commands, committed source revision/SHA256, expanded LEAN_PATH, exit, wall, peak RSS, swaps, complete stdout/stderr and cgroup admission/limits. Failed runs are retained as failures, never credited as evidence. [ROUND8-AXIOMS](VAULT-CONFIG-ROUND8-AXIOMS.json) audits the **24 final theorem/boundary sets** from the final exit-0 sources: only propext, Classical.choice, Quot.sound and 68 pinned external constants occur. Every external has exact declaration/trust-row attribution from the accepted re-key map; **no unmapped or forbidden axiom** occurs. Public helper statements and final axiom output are in STATEMENTS.

Final source revision for all six modules: `979b0cf93b1f`; later commits add records/merge unrelated upstream only. Final attempts:

| Receipt under W/receipts | Target | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| VAULT-CONFIG-r8-final-boundary-01 | AspisVaultSignedCopySuccess8 | 0 | 1.03 s | 2,720,796 | 0 |
| VAULT-CONFIG-r8-final-canonical-01 | contracts.RuntimeCpi_S2TrustedSdkBorrow_signedCopySuccess | 0 | 1.06 s | 2,713,788 | 0 |
| VAULT-CONFIG-r8-final-system-01 | AspisVaultTerminalSystem8 | 0 | 1.98 s | 4,707,624 | 0 |
| VAULT-CONFIG-r8-final-token-01 | AspisVaultTerminalToken8 | 0 | 2.93 s | 4,741,028 | 0 |
| VAULT-CONFIG-r8-final-prefix-01 | AspisVaultTerminalPrefix8 | 0 | 7.93 s | 4,753,108 | 0 |
| VAULT-CONFIG-r8-final-config-01 | AspisVaultTerminalConfig8 | 0 | 1.98 s | 4,718,148 | 0 |

Every launch checked `test ! -e W/p0/HOLD` immediately before `FV_CAP_G=8 bash W/fv_slot.sh <unique attempt> 300 bash W/p0/vault/round8-run.sh`. All ran serially, `lean -j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. No OOM, cap increase, uncapped job, package replay or unchanged full regression. Final helper recompiles were required by added complete #check / fully qualified axiom output and then propagated dependency changes; the main theorem was recompiled after those helper changes. No arithmetic release gate was involved. Uploads wrote `.next` then renamed within W/p0/vault. No wallet/key operation occurred. Lane footprint: 112,396,782 bytes.

The exact LEAN_PATH starts:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : $(cat env/x21/lean_path_joint.txt)
```

The first two overlays were read-only. The lane's X21 overlay was freshly created for the accepted round 7 cutover and is reused for this dependent round; no retired objs/objs-x20 or copied object tree is on the path. It precedes x21env/joint/out. Path SHA256: `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`.

Fresh compile-free raw hashes match the X21 pin: Pool emission **4d5140e0925**, Rust pin **25693841f3e5e57814811a6a05ccb14d4147b957**, Pool Funs `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. Verifier Funs/Types retain `7f1be3f7…` / `83070dda…`. These checks were collected after focused compiles, not represented as fresh prelaunch validation.

[ROUND8-REUSE](VAULT-CONFIG-ROUND8-REUSE.json) records all 1,087 local refinement dependency hashes and resolved object paths/hashes. All objects exist and located host sources match. The canonical re-export's object is recorded at its direct compiled path and marked outside the runtime import closure. All **1,074 round 7 source/object pairs are unchanged**. All 55 sealed program files and 148 relevant source/object pairs match the accepted X21 final re-key guard. Earlier unchanged library/model evidence is reused by reference, not claimed as a new coherent closure replay. Critical reused receipts include `REKEY-X21-r6-039-1794944076162209338` (EveryWrite6), `STATEREKEY-r1-11-1794942428220211253` (StateRuntime6), and `STATEREKEY-r2-TerminalBounds9-1794943968436144866` (TerminalBounds9), all accepted exit 0; the round 7 reuse record supplies their exact source/object/receipt chain. Round 4/5 contract objects are among the checked X21 re-key pairs.

Landing review `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version` at `67dd514be788` exited 0 (prior review at `625a3814627` also exited 0). [ROUND8-LANDING](VAULT-CONFIG-ROUND8-LANDING.json) retains the exact command, tool hash and complete output. It reports 6/6 current-source clean exit-0 compiles in X21, no forbidden source constructs, no raised limits, new-files-only and no conflicts/outside-path changes. The legacy X20/bind-first counters are zero, as expected for X21. Pool-dependent credit is requested only for the exact complete conditional terminal-handler result backed by these X21 receipts. Only new Lean sources and new lane record/evidence files are included; no Rust, emitted Lean, model, library or pre-existing tracked file was edited by this lane.

## Handoff

Established: actual terminal CPI-prefix configuration preservation, including source-derived System builder/success provenance, read-only verifier, and exact TransferChecked instruction/clean physical domain; composed with round 7's checked-WRITE suffix induction and adopted RuntimeFaithful31 into root.post/root.pre configuration equality. The one Round 8 terminal deliverable is complete under the explicit boundaries. Assumptions retained: existing SDK/borrow/frame/copy/WRITE and Token/System callee contracts; adopted RuntimeFaithful31; pending EntryOwner; actual successful source/root, canonical Token/System identities, Token-owned entry and distinct program identities. Added explicit wrapper invoke-success projection of existing RuntimeCpi/S2TrustedSdkBorrow and token-program identity. Pending RuntimeAtomic6 remains only in the separate rollback corollary. No preservation callback or clean-vault premise is added.

Validation: 24 focused X21 attempts retained, final six current-source modules exit 0; 24 final axiom sets audited, 68 mapped external constants; dependency/pin hash comparisons refreshed; accepted dependencies reused. No full replay. Remaining blocker beyond this round: other-handler physical predecessor correspondence and RuntimeFaithfulPool6 composition, plus named pending EntryOwner/RuntimeAtomic6 and existing release linkage inputs. Next deliverable: other-handler configuration folds under RuntimeFaithfulPool6. Conservation and the deployment observation remain out of scope.

Status: target not yet established.
