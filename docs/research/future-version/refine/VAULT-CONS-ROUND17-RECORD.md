# Round 17 — finite committed-sequence conservation and solvency

18 November 2026. The one requested deliverable is established **conditionally on the unchanged round-16 operational domain and named contracts**: for every finite committed CONFIG sequence from round 1's physical base, including the empty sequence,

```text
A_end + Σ W = A_base + Σ D + Σ U
A_base + Σ D ≤ A_end + Σ W
```

The second line is the Nat-safe solvency statement. No truncated subtraction, cumulative-u64 bound, positive-residual U, disjointness, maximum sequence length or new runtime contract is introduced. Both endpoint amounts are actual `vaultAmount1 = some ...` observations. This establishes coverage of the recorded base/deposit obligations after recorded withdrawals; it does not instantiate a separate deployed liability ledger.

Merged `origin/future-version` first: merge baseline `82cb2f1c28d`; exact compiled source revision `393d0210a6d84be209e4845db70fac6bf47f36fa`. Read `/Users/dominic/ZK/AGENTS.md`, round-16 lead review, COMPLETE CONFIG and ROUND13, and audited `committed_sequence13`, `Transactions13`, `CommittedTrace13`, `Root13`, `TransactionEvidence16` and `per_committed_transaction16`. All lane files are new except the explicitly requested Round 17 append to VAULT-CONS-20261117.md. No Rust, emitted source, model, library or landed theorem/contract was edited.

## Statements, attribution and proof classification

All names below are in `AspisRefine.Pool.VaultCons.Sequence17`, in [AspisVaultSequenceSolvency17.lean](../lean/refine/AspisVaultSequenceSolvency17.lean). [ROUND17-STATEMENTS](VAULT-CONS-ROUND17-STATEMENTS.md) contains the complete numbered source, all quantified final statements, exact imported package definitions and all four final `#print axioms` results. There are no omitted implicit execution hypotheses.

| Theorem | Line | Established claim / classification |
|---|---:|---|
| `telescope17` | 26 | Pure list/Nat telescoping of supplied `transactionBalances4` along `Transactions13`. A mathematical helper; its balance premise is discharged at the principal caller. |
| `committed_sequence_conservation17` | 57 | Conditional source/runtime finite-sequence equation with physical Some endpoints; retains CONFIG's per-transaction results and every positional root/transaction balance. |
| `committed_sequence_solvency17` | 85 | Same operational hypotheses; physical Some endpoints and `A_base + ΣD ≤ A_end + ΣW`, derived solely from conservation and Nat nonnegativity of explicit U. |
| `failed_transaction_amount17` | 105 | Separate conditional runtime rollback projection: physical amount option unchanged, and empty-effective-flow `Balance4` whenever the input has an observed amount. ONLY RuntimeAtomic6 supplies rollback. |

`sequenceSum17 flow observations` is `(observations.map (fun rss => flow rss.flatten)).sum`. The outer positions are transactions; `rss` is that transaction's ordered root receipt lists. Each of `deposits16`, `debits16`, `credits16` sums the unchanged `contribution4` over those root lists. Thus a term has transaction/root/receipt indices `(i,j,k)`, even when identical transactions or receipts repeat. It is not keyed by value in a map. The retained `transactionBalances4` supplies equal root-list lengths, `List.Forall₂ Balance4` for the actual corresponding root endpoints, and a physical transaction `Balance4` at each position. The input `List.Forall₂ TransactionEvidence16` supplies the matching source/raw receipt attribution at the same positions.

D/W are the round-16 source-computed Pool planned transfers; U is the explicit external Transfer/MintTo credit sum under effective non-Pool roots. Pool receipts remain computed hybrid receipts, and non-Pool receipts remain scoped effective raw receipts. No equality to all raw Pool children is asserted. Self transfers/zero terms retain round-4 semantics. Empty transactions, empty root lists, repeated keys and the empty sequence are covered by list induction.

The principal proof applies **per_committed_transaction16**, then telescopes exactly its returned balances using actual transaction AFTER/next BEFORE identities. CONFIG supplies live/custody-equal final bytes, allowing `custody_amount16` to prove the genuine final Some amount even in the empty sequence. No endpoint default can turn account deletion into an observed zero. The source theorem is reused through its accepted object, not reproved or assumed as a new runtime field.

## Every hypothesis and its justification

The two committed top theorems have identical inputs. The complete Lean statements are printed in ROUND17-STATEMENTS; the inventory below includes the packages' contents, rather than treating their names as discharge.

1. `pool system token mint pda key`, `initial`, `ts`, `observations`, `before after`: universally quantified actual program/account identities, physical base, finite observations and endpoints. Their physical occurrence/decoder linkage remains an application obligation.
2. `initialization : Initial11 token mint pda initial`: round-1/CONFIG clean physical legacy Token image. Owner/Token identity, successful parser, expected mint, canonical PDA authority, no delegate/allowance/close authority/native reserve. This is the requested base domain. No new amount-zero premise is added.
3. `canonical : Canonical11 pool pda`: accepted canonical Pool/PDA target domain: there exist pool state and bump with the emitted vault-authority derivation returning `(pda,bump)`. The separate ordinary-authority observation is retained in amount evidence, rather than inferred from this derivation. No absence-of-signer conclusion is assumed.
4. `distinct : token ≠ system`: accepted preprocessing domain; fees/validated nonce preprocessing can change System-owned data, not the selected Token-owned data. No physical BEFORE=ENTRY premise is substituted.
5. `source : ∀ t ∈ ts, CommittedTrace13 ... t`: committed=true; actual instruction list equals observed roots; Thread21 from actual entry to tentative endpoint; Root13 and RootSuccess at every root; raw `RUNTIME_CUSTODY21.preprocess13`. The last row fixes owner and fixes data unless the old owner is System; its concrete validator/nonce instance remains required. It asserts no amount relation.
6. Root13 has the unchanged CONFIG constructors, enumerated exhaustively in [CONFIG ROUND13](VAULT-CONFIG-ROUND13.md), items 6–8, and reproduced as source in ROUND17-STATEMENTS. Terminal: SDK Pubkey equality/clone/meta; create/execute/copy and System builder writable/frame rows; unsigned/signed invoke frames, verifier and return-data frames; signed-copy-two execution/boundary/frame; poolSystem/poolTokenTransferChecked/signedCopySuccess; writePost/poolWriteData; entry borrow bytes; actual successful run, slot/rent/runtime/log; System/Token identities and Pool/Token/System distinctness; **EntryOwner**; ADOPTED **RuntimeFaithful31** for the SAME primitives. Other handler: actual u/s/v/w; poolAmount12/poolForeign12/poolFrame12; SystemBuilders12; equality; System/accounts/data identities/distinctness; **EntryOwner**; ADOPTED **RuntimeFaithfulPool6**; nonterminal handler kind, actual processor log and SourceLog. Non-Pool: actual program, custodySplit11 SPL/runtime rows, nonPoolOrigins11, program≠Pool, ordinary-authority decoder observations, Thread11 between actual endpoints, including nested gate/height/constant linkage. None contains the requested conservation equation.
7. `evidence : List.Forall₂ (TransactionEvidence16 ...) ts observations`: exact positional amount evidence. TransactionEvidence16 is Forall₂ AmountEvidence16 over actual roots and their receipt lists, with these two constructors:
   - Pool: actual u/s/v/w; `poolArithmetic16` and `existingInit16` on those same functions; `poolAmount12`, `poolForeign12`, write frame, `readonly16`, SystemBuilders12, SDK equality/meta, signed/unsigned copy-success; actual accounts/data/computed log; System identity, Pool/Token and System/Token distinctness; **EntryOwner**; ComputedRoot16 (actual successful source equation plus adopted endpoint at those functions); PoolDomain16 (Initialized/non-native G1 at each actual Token primitive fold input).
   - Non-Pool: actual writes/exec/validator tree; `traceComplete6` for that root; `amountEffect3` on the SAME exec; AmountDomain6 (Initialized/non-native G1 at effective Token nodes); actual current program≠Token; RawRules16 on the identical tree. RawRules16 contains DATA-only rawForeignWrite16, **RuntimeOwnerChange8** at actual owner changes, ordinary-authority decoder observations, rawCustody16, rawAuthority16, forwarded PDA rawOrigin16, nested height/constant observations and **RuntimePoolNestedOutcome15**, recursing through surviving foreign scopes. It contains neither custody equality nor an amount equation. These are exactly the eight adopted semantic projections and retained domains in [ROUND16-RECORD](VAULT-CONS-ROUND16-RECORD.md), “Named semantic projections, domains and justifications”; their full source is reproduced in ROUND17-STATEMENTS.
8. `thread : Transactions13 ts before after`: first BEFORE is the supplied BEFORE, every next BEFORE is the actual preceding AFTER, and the empty case equates endpoints. Requested sequence domain, not an amount premise.
9. `postInitialization : before key = initial`: physical observation identifying the requested round-1 base. Intermediate custody/live/amount observations are derived, never supplied as hypotheses.

For `telescope17`, the only assumptions besides quantified keys/lists/endpoints are Transactions13 threading and transactionBalances4. It is explicitly a mathematical projection of a proved caller result. For `failed_transaction_amount17`, universally quantified keys and Transaction21 are followed by exactly **`runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t`** and **`failed : t.committed = false`**. Its conditional Balance4 additionally takes `vaultAmount1 (t.before key) = some a` to state a physical amount; the unconditional conclusion already preserves the amount option. There is no committed trace, successful root, returned source log, or hidden rollback premise.

**Named pending:** EntryOwner and RuntimeOwnerChange8 remain USED and PENDING. **RuntimeAtomic6 remains NAMED PENDING**, used only by the separate failed theorem, not either committed theorem. RuntimeAtomic6 is the unchanged whole-account BEFORE rollback contract; its physical interpretation (including fees) is not established here. The empty list in the failure theorem is the zero effective flow justified by rollback, not a theorem that attempted CPI logs or tentative raw bodies are empty.

**RuntimePoolNestedOutcome15 remains a named Prop hypothesis**, USED inside RawRules16. Per the authoritative “Classification of RuntimePoolNestedOutcome15” entry in [VAULT-CONS-20261117](VAULT-CONS-20261117.md), it is an **instance of the adopted compiler/translation class**, specifically AllocatorABICompilerSourceToELF and pin-record emission-fidelity F1/F2, measured by F2 for the Pool ELF. It is not a new owner-batch trust request. This classification supersedes stale pending-row wording in the immutable round-15/16 sources/records. Its concrete deployed-ELF/emission/occurrence/height instance is still required. RuntimeCpiExact13 is WITHDRAWN and UNUSED; no RuntimePoolNestedNoCpi14 row is introduced.

No hypothesis was added to the round-16 committed operational interface; only its conclusion is extended. No PlatformWord64, cryptographic assumption, presumed final solvency, chosen U residual or per-step conservation field was added.

## Validation, reuse and landing

[ROUND17-COMPILES](VAULT-CONS-ROUND17-COMPILES.json) records the exact source revision/hash, target, command, expanded LEAN_PATH, stdout/stderr, exit, wall/RSS/swap, admission and cgroup evidence. Source SHA256: `8417a1599df439b80e4afdb1a0b1b8dffaacd263b0e7d56c5e5853253f9babaa`.

| Attempt | Target | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| VAULT-CONS-r17-sequence-01 | AspisVaultSequenceSolvency17.lean | 0 | 0:01.77 | 4723896 | 0 |

One smallest changed module, one launch, no failures. Checked W/p0/HOLD absent immediately before `FV_CAP_G=8 bash W/fv_slot.sh ... 180 bash W/p0/vcons/compile-r16.sh AspisVaultSequenceSolvency17 r17-sequence-01`. The unchanged compile wrapper uses `lean -j1 -M7000 -DElab.async=false`, stages the object and renames it into the overlay. MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, serialized lane scope; admission details and host reservations are in the receipt. No full manifest, unchanged gate, runtime/adversarial suite, arithmetic gate, SBF rebuild, or cold dependency build was run.

Fresh overlay W/p0/vcons/objs-x21 references 34 accepted individual resolved objects by symlink. Prior overlay retained at `quarantine/objs-x21-before-r17-393d0210a6d`. Exact order:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)
```

The first three overlays stayed read-only; ours precedes x21env/joint/out. No object tree was copied. [ROUND17-REUSE](VAULT-CONS-ROUND17-REUSE.json) freshly fingerprints all **1,424 inherited paths**, all matching accepted ROUND16-REUSE, plus the new source/object. Reused receipts: ROUND16-COMPILES, transitively round 15 and CONFIG ROUND13. Lane footprint 42,691,722 bytes, below 3 GB. Sealed environment SHA256 `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. Pool emission **4d5140e0925**, pin **25693841f3e**, raw Funs `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`, checked through those matching inherited paths. This is focused X21 validation with verified reuse, not a coherent frozen-release replay.

[ROUND17-AXIOMS](VAULT-CONS-ROUND17-AXIOMS.json) records all **four** theorem audits. Only propext/Classical.choice/Quot.sound and **72 pinned external declarations** occur; each external is mapped to its inherited trust row/declaration location. No forbidden/unmapped axiom occurs. Exact printed output is also retained in COMPILES and STATEMENTS. Pending/adopted contracts remain Prop hypotheses, not axioms.

[ROUND17-LANDING](VAULT-CONS-ROUND17-LANDING.txt) records `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`. Pool-dependent credit uses the new exact-source X21 receipt and inherited exact-source X21 records. Reviewed source/evidence commit `2b0d855e0af`: **1/1 clean exact-source X21 compile**, no missing X21 evidence/hash, no unsound constructs, no raised limits, and only the requested master-record append as a non-addition. Older bind/X20 counters are retired diagnostics. The subsequent receipt commit changes documentation only. The review is a landing/evidence consistency check, not physical deployment or security-target acceptance.

## Scope and handoff

Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend**. The explicitly requested finite-sequence arithmetic composition is established here; the listed broader protocol/security composition remains outside this deliverable. No wallet/key/account cleanup or deployment action occurred.

Established: conditional finite-sequence conservation with transaction/root attribution and physical endpoints, Nat-safe solvency, and separate RuntimeAtomic6-only failed-transaction amount rollback. Assumptions retained exactly as inventoried above; no new execution hypothesis. Validation run: one focused X21 compile, four axiom audits, landing review; reused 1,424 fingerprint-matching accepted paths, no unchanged gates. Remaining blocker for the overall target: pending EntryOwner/RuntimeOwnerChange8/RuntimeAtomic6, physical compiler/translation/runtime/decoder and deployed base/history instantiation, plus named out-of-scope obligations. Next deliverable: lead acceptance of the conditionally complete lane; deployment instantiation stays a deployment item.

Status: target not yet established.
