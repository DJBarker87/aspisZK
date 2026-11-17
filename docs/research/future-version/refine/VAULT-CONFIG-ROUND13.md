# Round 13 — composition over committed transaction sequences

This is the **Round 13 append by continuation** to [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md), following the accepted new-files-only convention of rounds 4–12. The existing record and its round-12 lead review remain unchanged. That review accepts all three root cases and requests this composition. Merged `origin/future-version` first: fast-forward `65f9386c782` to `1ddf4e3bf13`.

**Established conditionally:** starting at the physical post-initialisation copy described by round 1, for any finite ordered sequence of committed transactions, each containing any finite ordered sequence of terminal Pool, other Pool or non-Pool roots, custody configuration bytes equal the initial bytes at every root input/output, transaction before/entry/after and the final endpoint. A differing root, transaction or final state byte implies a matching-mint-authorised legacy Token FreezeAccount/ThawAccount observation within that same interval. With initial matching-mint freeze authority None and its complete threaded mint history, the state byte is unchanged at every root and transaction, and equals the initial byte at the final endpoint. Empty transactions and the empty sequence are covered. There is no disjoint-account condition or bound on sequence length.

This is a **conditional source/runtime composition**, not a physical deployment instance or a composed soundness/conservation result. **EntryOwner remains named and pending** inside the Pool-root evidence. **RuntimeAtomic6 remains named and pending** in the separate failed-transaction case, which is the only failed-transaction claim. Out of scope: **conservation; the deployment observation**.

## Final statements

All names below are in `AspisRefine.Pool.VaultConfig.Sequence13`. [ROUND13-STATEMENTS](VAULT-CONFIG-ROUND13-STATEMENTS.md) contains the complete numbered sources, every expanded constructor/definition, full printed principal statements and all final `#print axioms` output. [ROUND13-AXIOMS](VAULT-CONFIG-ROUND13-AXIOMS.json) maps every external label to its pinned declaration and trust row.

The final general theorem is [committed_sequence13](../lean/refine/AspisVaultTransactionSequence13.lean#L122):

```lean
theorem committed_sequence13 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda) (distinct : token ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
    Live11 (after key) ∧
    (stateByte11 (after key) = stateByte11 initial ∨
      ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
    (∀ t ∈ ts, TransactionResult13 token mint key initial t)
```

`TransactionResult13` asserts custody equality to the initial image at this transaction's **before, entry and after** endpoints, plus its state-byte equality or a Freeze/Thaw witness in this transaction, plus `RootResult13` at **every root**. `RootResult13` asserts initial custody at root pre/post and state equality or a Freeze/Thaw witness in that root's observations. `FreezeInstruction11` is unchanged: Token program, matching mint, opcode 10 with Initialized→Frozen or opcode 11 with Frozen→Initialized, and `FreezeAuthorization11`. The latter includes the exact ordinary-signer or distinct configured multisig-members/threshold alternative; it does not incorrectly demand the authority account itself be a signer in the multisig case. Amounts and lamports are absent from the custody conclusion.

The initial-None theorem is [committed_sequence_initial_none13](../lean/refine/AspisVaultTransactionSequence13.lean#L142):

```lean
theorem committed_sequence_initial_none13 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda) (distinct : token ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial)
    (mintAfter : Step11 → Option solana_pubkey.Pubkey)
    (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 (transactionEvents13 ts) mintAfter)
    (mintHistory : MintHistory11 mintAfter (transactionEvents13 ts) none) :
    custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
    stateByte11 (after key) = stateByte11 initial ∧
    (∀ t ∈ ts, TransactionResult13 token mint key initial t ∧
      stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∧
      ∀ r ∈ t.2, stateByte11 (r.1.post key) = stateByte11 (r.1.pre key))
```

There is **one complete mint history across the whole sequence**, including matching-mint authority updates in Pool roots, rather than separately reset histories for non-Pool roots. `mint_none_persists11` derives None at every observed occurrence from initial None and the unchanged SPL row; no per-root or per-transaction None assumption is introduced. Every finite prefix is itself in the universally quantified domain. This is a conditional history theorem, not a measurement that any particular deployed mint has authority None. Physical observation completeness/decoder linkage remains required, exactly as in round 11.

The separate failure theorem [failed_transaction13](../lean/refine/AspisVaultTransactionSequence13.lean#L181) has **only** `t : Transaction21`, `runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t`, `failed : t.committed = false`, and `key`, and concludes custody and state equality between `t.after key` and `t.before key`. It reuses `failed_custody_freeze12`. It does not derive rollback from successful-root facts, does not discharge the pending whole-account rollback hypothesis, and does not claim the committed-sequence theorem covers failed tentative instruction traces.

## Every hypothesis and its justification

The following expands the principal statements' operational packages. They contain **no preservation assertion**. Observation carriers are pairs/lists; `Root13` is an inductive disjunction of source-backed cases, not a callback supplying the theorem's conclusion. No axiom, new model definition replacing an old model, or physical-state satisfier is introduced.

1. `pool, system, token, mint, pda, key`, the initial copy, transaction observations and physical endpoint states are arbitrary quantified carriers. `system` is tied to `solana_sdk_ids.system_program.id` by preprocessing evidence, and each Pool case has its original program-identity facts. Symbolic invocation/write interpretations remain the literal functions shared by the primitive contracts and endpoint row at that occurrence.
2. `initialization : Initial11 token mint pda initial` is the unchanged round-1/11 initial domain: physical Token owner, legacy Token constant, successful emitted parser, decoded mint/authority and `Clean` (no delegate, delegated allowance zero, no close authority, non-native). The round-1 post-check/borrowed-copy-to-physical link remains required. No additional initial amount assumption is added. `initial_live13` proves the actual byte is Initialized from the emitted parser's state check; **Live11 initial is not a hypothesis**.
3. `canonical : Canonical11 pool pda` is the named canonical-address target precondition of RUNTIME-CUSTODY21. `distinct : token ≠ system` is the named program-distinctness target fact; it excludes the nonce-data alternative for the Token-owned selected vault. No platform-width premise is used.
4. `postInitialization : before key = initial` identifies the starting physical selected account with round 1's post-initialisation image. `Transactions13` threads each transaction's actual `before` to the previous actual `after`; its empty case equates endpoints. These are observation identities, not custody or state conclusions.
5. `CommittedTrace13` at each transaction expands to: `committed = true`; actual instruction list equals the observed root list's first projections; `Thread21` from actual **entry** to tentative state; `Root13` and `RootSuccess` for every root; and the raw preprocessing contract below. `Transaction21.after` therefore reduces to tentative. Empty lists are permitted. Root source/validator occurrence identity and complete physical trace linkage remain application obligations, as in the accepted endpoint rows.
6. Each `Root13.terminal` contains **exactly** the existing round-8 theorem's non-invariant inputs: `poolPubkeyEq`, `poolAccountInfoClone`, `poolAccountMeta`; `createExecute`, `invokeSignedCopyOne`, `copyOneState`; seeded create/allocate/assign writable metadata and transfer writable metadata; unsigned/signed invoke frames and `copyOneFrame`; `invoke`/`verifier`, `invokeForReturnData`/`poolInvokeFrame`; signed-copy-two execute/boundary/frame; `poolSystem`, `poolTokenTransferChecked`, `signedCopySuccess`; `writePost`/`poolWriteData`; entry `poolTryBorrowDataBytes`; actual accounts/data/slot/rent/runtime/after/log; System and Token id equations; **pending EntryOwner**; Pool/Token and System/Token distinctness; unchanged **RuntimeFaithful31**; and the actual successful `run` equation. These are the accepted round-8 SDK, account-write, primitive and successful-root boundaries. The selected vault owner is **derived** from initial custody, not stored as a root assumption. The post-byte length needed to project round 8 is also derived, not assumed.
7. Each `Root13.handler` contains the unchanged round-12 inputs: `u,s,v,w`; `SPL_LEGACY_EXEC21.poolAmount12`, `RUNTIME_CUSTODY21.poolForeign12`, `AccountWriteBoundary.poolFrame12`; `SystemBuilders12` (seven System builder rows plus System/Token distinctness); `poolPubkeyEq`; actual System/accounts/data; System-id and Pool/Token/System distinctness; **pending EntryOwner**; unchanged **RuntimeFaithfulPool6**; nonterminal `HandlerKind`; actual processor computed log and `Write6.SourceLog` for that same log. Source classification and every WRITE's vault exclusion are proved in round 12, not root assumptions. Custody-at-entry and Live11 are derived by this induction.
8. Each `Root13.nonPool` contains actual root program, unchanged `SPL_LEGACY_EXEC21.custodySplit11`, `RUNTIME_CUSTODY21.custodySplit11`, `RUNTIME_CUSTODY21.nonPoolOrigins11`, program≠Pool, ordinary-vault-authority decoder observations and `Thread11` from root pre to root post. These are precisely the accepted round-11 semantic projections/domain observations, including nested Pool gate, stack-height and transaction-level constant boundaries inside origin linkage. No Pool-ancestor exclusion, no absence-of-PDA-signer conclusion, no selected safe log and no custody equality is stored.
9. The initial-None theorem additionally has `mintAfter`, the unchanged `freezeAuthorityNone11` SPL transition projection, and `MintHistory11 ... none` on the **flattened whole-sequence observation list**. The latter identifies each event's pre-authority with the preceding observed post-authority. The physical matching-mint history must include every relevant update, including Pool roots and other-program calls; it is not legitimate to discard an update or reset to None at transaction boundaries. Initial None is the named case input; its deployment observation is out of scope.
10. The failed case uses only the **pending RuntimeAtomic6** hypothesis described above. It is not a committed-trace assumption and is not discharged here.

## Transaction preprocessing is explicit

Round 2's `committed_before_unconstrained` remains valid: successful-root endpoint rows alone say nothing about `Transaction21.before → entry`. The new theorem does not silently identify those endpoints. The keyed definition is [contracts/RUNTIME_CUSTODY21_preprocess13.lean](../lean/refine/contracts/RUNTIME_CUSTODY21_preprocess13.lean), defined in the AspisX2 namespace section of `AspisVaultTransactionSequence13.lean:16`:

```lean
solana_sdk_ids.system_program.id = .ok system ∧
∀ key, (t.entry key).copied_owner = (t.before key).copied_owner ∧
  ((t.entry key).copied_data = (t.before key).copied_data ∨
    (t.before key).copied_owner = system)
```

This is a **retained raw runtime contract hypothesis**, projecting the already named RUNTIME-CUSTODY21 complete-validator-trace paragraph quoted verbatim in `AspisVaultFreezeGap10.lean:40–47`. That paragraph explicitly requires preprocessing/rollback effects to instantiate `atom before entry` and `rollback ...`; it does not license omitting them. The operational projection used here is that fees change lamports and validated durable-nonce preprocessing can change System-owned nonce data; ownership is retained. No lamport equality is asserted. The physical runtime instance, including the nonce System-owner validation, must justify this projection. It is **not proved from the root rows, not a new axiom, and not a claim that the concrete validator instance has been established**. The record keeps this preprocessing instance obligation visible in addition to the existing root/trace linkage obligations. The requested custody/state projection follows by owner≠System and a small raw owner/data lemma. Root endpoint equalities cannot replace this input.

## Proof chain and classifications

| Theorem | Location | What is established |
|---|---|---|
| `live_size13` | RootSequence13:88 | Local byte lemma: a live byte at offset 108 implies length ≥109. |
| `terminal_split13` | RootSequence13:96 | Local byte projection: round-8 configuration equality and live predecessor imply custody/state equality; post length follows from equality. |
| `root_split13` | RootSequence13:106 | Conditional source/runtime root composition of round 8, round 12 and round 11; maintains custody and liveness, with interval Freeze/Thaw witness. |
| `initial_live13` | InitialLive13:9 | Local emitted-parser theorem deriving Initialized from Initial11. |
| `committed_roots13` | CommittedRoots13:20 | Ordered induction over arbitrary root lists and their actual threaded endpoints, including every root's result. |
| `preprocessing_split13` | TransactionSequence13:56 | Raw runtime-contract projection into the two observations for Token≠System. |
| `transactions_fold13` | TransactionSequence13:67 | Ordered transaction induction; raw preprocessing, root composition, committed endpoint, and before/after threading. |
| `committed_sequence13` | TransactionSequence13:122 | Principal conditional composition starting at round 1's initial physical image. |
| `committed_sequence_initial_none13` | TransactionSequence13:142 | Principal None case using one complete mint history; no resetting None at intermediate boundaries. |
| `failed_transaction13` | TransactionSequence13:181 | Separate pending RuntimeAtomic6 rollback projection only. |

No old source, Rust, emitted Lean, Aeneas library or model file was edited. The generic induction does not normalize large concrete data. Every new theorem has `#print axioms`.

## Validation, receipts and reuse

[ROUND13-COMPILES](VAULT-CONFIG-ROUND13-COMPILES.json) preserves **all six attempts**, each exact target/command, committed source revision and SHA256, expanded LEAN_PATH, exit, wall, peak RSS, swap, admission/cgroup files and complete stdout/stderr. Five exact final modules are clean in X21. [ROUND13-AXIOMS](VAULT-CONFIG-ROUND13-AXIOMS.json) contains eleven final audits (ten theorems and the preprocessing definition): only propext, Classical.choice, Quot.sound and **74 printed labels normalizing to 72 pinned emitted externals**, each with its trust-row/declaration mapping. No forbidden or unmapped axiom appears in any final audit.

Every serial compile checked `W/p0/HOLD` absent immediately before its own `FV_CAP_G=8 bash W/fv_slot.sh` launch; scopes used MemoryHigh=6 GiB, MemoryMax=8 GiB and MemorySwapMax=0. Every module used `lean -j1 -M7000 -DElab.async=false`. The exact path is:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)
```

The first two overlays remained read-only. The lane overlay was freshly established for X21 in the accepted preceding rounds; this round adds objects for new modules only. It precedes `x21env/joint/out`, and neither retired lane objects nor a copied object tree are used. `x20/aeneas-objs` on the sealed path is the X21 library root, not a retired Pool overlay.

| Attempt (`VAULT-CONFIG-r13-`) | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| root-01 | 0 | 0:01.86 | 4714828 | 0 |
| initial-01 | 1 | 0:02.41 | 4705492 | 0 |
| initial-02 | 0 | 0:02.43 | 4718428 | 0 |
| roots-01 | 0 | 0:02.59 | 4708228 | 0 |
| transactions-01 | 0 | 0:02.12 | 4717120 | 0 |
| preprocess-01 | 0 | 0:01.68 | 4692472 | 0 |

Initial-01 failed on a nonexistent slice lemma and conversion from the parser index result to the state-byte observation; initial-02 explicitly splits the lookup option and is the final clean source. Its failed audit is retained only as failure evidence. There was no OOM, raised cap, swap, package replay or unchanged full regression. Focused dependencies compiled before the next dependent target.

[ROUND13-REUSE](VAULT-CONFIG-ROUND13-REUSE.json) freshly fingerprints all 1,118 local refinement source/resolved-object pairs and checks all 188 located host sources. Of these, 1,107 source/object pairs match prior transitive fingerprints; six additional unchanged round-11 modules match their accepted clean exact-source receipts, with their resolved objects freshly fingerprinted (those receipts did not retain prior object fingerprints). All five new final objects have exact-source receipts above. Sealed program objects match `REKEY-X21-20261117-round6/FINAL-GUARD.json`. Raw Pool Funs/Types recheck to `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`: emission **4d5140e0925**, pin **25693841f3e**. Verifier raw hashes also match the accepted pin. Lane footprint: **130,160,044 bytes**, below 3 GB. These are focused compiles with checked reuse, not a fresh complete release dependency replay.

Landing review is [ROUND13-LANDING](VAULT-CONFIG-ROUND13-LANDING.json), produced by `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`. It checks landing/evidence consistency, not security-contract acceptance. No deployment query, wallet/key operation, on-chain transaction, SBF rebuild, runtime/adversarial suite or emission/model change occurred.

Final upstream synchronization merged `14faf91225dca4e0d70994ce3c24984e85488f73`. All 1,118 dependency source hashes still match the compile/reuse record; upstream changed unrelated RR/HW-SPEC files. No unchanged proof replay was required.

## Handoff

Established: round-1 initial-image custody is constant across any finite committed transaction sequence, including all three accepted root cases and raw fee/nonce preprocessing; changed root/transaction/final state has a matching-mint-authorised Freeze/Thaw witness in the same interval. Initial None plus one complete matching-mint history gives unchanged root/transaction state and initial final state. Failed transactions are covered only through the separate pending RuntimeAtomic6 hypothesis.

Retained: the enumerated SDK/primitive/endpoint contracts, canonical and initial-domain facts, complete source/physical trace/decoder and mint-history linkage, raw preprocessing runtime instance; **EntryOwner and RuntimeAtomic6 remain named and pending**. No new axiom or concrete deployment instance was established. Conservation and the deployment observation are out of scope.

Validation run: five exact final focused X21 compiles and eleven final axiom audits; one failed initial-parser attempt retained. Reused: freshly hash-checked accepted round-11/12 transitive objects/receipts and sealed X21 program roots. Remaining blocker for the overall target: physical release instantiation, including pending EntryOwner/RuntimeAtomic6 and preprocessing/history linkage. Next deliverable: discharge or explicitly instantiate those physical runtime/observation boundaries against the release artifacts.

Status: target not yet established.
