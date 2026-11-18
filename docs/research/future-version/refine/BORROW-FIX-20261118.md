# BORROW-FIX round 1 — carried reads and occurrence copies

18 November 2026. Status: target not yet established.

This installs the corrected local interface, physical carried-read lemmas, successful/violating copy fixtures, and a **relative** two-occurrence changing-data interface satisfier. It does not re-establish any consumer or exhibit a complete real deposit/transfer/withdrawal execution. The latter remains a release blocker; the relative satisfier explicitly assumes two opaque SDK source successes and constructs copy semantics, rather than manufacturing those successes or identifying the constructed semantics with emitted CPI operations.

## Recovery and authority

Read `/Users/dominic/ZK/AGENTS.md` and the complete read-only [BORROW-STATE-AUDIT-20261118.md](BORROW-STATE-AUDIT-20261118.md). Verified the clean starting worktree at `5c960bb116ab9d6ee14b3f851620659a962512ee`, read its complete eight-file change, and found no BORROW-FIX record. Verified the host `W/p0/bfix` was empty, no BFIX receipt existed, and `/tmp/bfix-run.sh` had to be recreated. No pre-reboot compilation is credited. Fetched and merged origin/future-version, producing `b6d2fc3af0776f84951a3094f23da0b355990985` and adopting item 7's record before compilation. Later additions and comment/import repairs are identified by exact source SHA256 in every receipt; the final statement appendix matches those successful source bytes.

[OWNER-DECISIONS-20261118 item 7](../OWNER-DECISIONS-20261118.md) **ADOPTS EntryData and EntryLamports as runtime-class rows**, the data/lamport twins of EntryOwner. This supersedes the audit's earlier pending-row coverage assessment and the pre-reboot comments, not its mathematical finding. No new whole-handler or security fact is trusted.

**Suspension stays in force until every retained consumer is re-established on PoolBorrowCarried + EntryData and the joint real changing-data satisfier lands.** Work order: (1) VAULT-CONS solvency, (2) STATE-RAW no_double_spend, (3) VAULT-CONFIG, (4) `aspis/state-20261117` only where its sequence results are still needed, otherwise superseded. The interface fixture in this record does not lift that suspension.

## Installed contracts and scope

All short source paths here are under `docs/research/future-version/lean/refine/`. [STATEMENTS.md](BORROW-FIX-20261118-evidence/STATEMENTS.md) retains complete exact sources, all theorem statements/binders, file:line locations, source hashes, and successful attempt identities. These are local interface/source-helper statements, not complete refinements or composed security theorems.

- `contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean`: `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes`. A successful borrow+deref equals the AccountInfo's own carried data-cell interpretation. No physical state parameter and no success assertion.
- `contracts/EntryData.lean`: `AspisContracts.EntryData cellBytes accounts root`. Every selected entry AccountInfo carries this occurrence's `root.pre` data, including duplicate entries. ADOPTED runtime class, item 7.
- `contracts/EntryLamports.lean`: the corresponding ADOPTED lamport row, included because full-copy consumers observe balances. It asserts no lamports-accessor semantics or borrow success.
- `contracts/RuntimeCpi_copyOccurrence1.lean`: `ReachedCall calls n ix infos root` selects the actual successful call constructor with those infos; `SuccessiveCalls calls` equates each successor pre with its predecessor post over all keys. Source-log/seeds provenance and actual-call-list completeness remain caller obligations.
- `contracts/RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean`, `...copyTwoDataAt.lean`, `...ownerCopyStateAt.lean`: C1/C2/CO at one selected reached occurrence, using `execute n` and that call's post, with no universal predecessor. C1/CO give full AccountCopy equality; C2 gives data projections at the two selected indices. The separately returned owner in CO remains unlinked, as in the old CO clause. Frames, error propagation, instruction semantics and the identification of these occurrence semantics with emitted calls are separate obligations.
- `AspisBorrowCarriedRead1.lean`: `physical_borrow` composes carried+entry+slice membership with the two source-success equations; `physical_clone_borrow` additionally requires exact carried-cell sharing to an entry account. It does not assert opaque clone correctness, key equality, or global physical linkage for arbitrary AccountInfos.

The old `poolTryBorrowDataBytes`, `copyOneState`, `copyTwoData`, and `ownerCopyState6` files are retained unchanged and **superseded for physical changing-execution linkage**. The diagnostic freezing results remain informative. No convenience lemma reconstructs the old unrestricted global read row.

### Adopted SDK/runtime text and pinned SDK reading

Pool trust map `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv` assigns `try_borrow_data`, `Ref::deref`, Ref/RefCell/Rc to S2TrustedSdkBorrow; the inventory calls this row "AccountInfo read side, RefCell/Ref/Rc". The corrected encoding interprets that read side against carried cells, not an arbitrary physical state.

The adopted CPI/S2 instantiation text in `.../ASPIS-TRUST-ROWS-20261112.md:130` says: "each makes exactly one invoke / invoke_signed, then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error)." Its successive-call paragraph at :132 says the next call's pre is its predecessor's post; the occurrence interface preserves this explicitly rather than quantifying a pure copy over every before.

The corrected RuntimeCpi row at :103 says: "after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state". This record installs only local read-back linkage, not an added callee/handler outcome.

Read local pinned SDK `solana-account-info-2.3.0/src/lib.rs:121–125` in both matching cargo caches. Its body is:

```rust
pub fn try_borrow_data(&self) -> Result<Ref<&mut [u8]>, ProgramError> {
    self.data
        .try_borrow()
        .map_err(|_| ProgramError::AccountBorrowFailed)
}
```

This justifies successful reads from **self.data** and propagation of borrow failure. Neither S2-ENTRY nor EntryOwner supplies physical data/lamport agreement; item 7 supplies the explicit entry runtime rows. No proof of universal borrow success is claimed. A fixed cell interpretation is never an implicit clock: changing a reused cell requires an explicitly indexed snapshot/stateful relation. `two_occurrence_satisfier` uses explicitly indexed snapshots; `changing_interface_satisfier` uses one fixed carried interpretation and two supplied occurrence handles with source read equations. It does not assert that the same immutable handle can return two different fixed pure results.

## Theorems, hypotheses, satisfiers and violators

Full statements and exact file:line locations are in [STATEMENTS.md](BORROW-FIX-20261118-evidence/STATEMENTS.md). No structure/class stores the desired conclusion. Every source-success or membership hypothesis is explicit.

| Theorem | Establishes | Hypotheses and justification / limitation |
|---|---|---|
| `physical_borrow` | physical pre-data for this passed/read entry | adopted S2 carried row; adopted EntryData; entry index membership; actual successful borrow and deref (named read preconditions) |
| `physical_clone_borrow` | same physical equation for a clone's carried data | above plus exact data-cell sharing, the named clone/provenance obligation; not assumed as a physical conclusion |
| `copy_satisfiers` | C1/C2/CO for successful occurrence-indexed supplied semantics | arbitrary image function, call inputs/list/index; no logical premise; still requires a reached occurrence and membership when applied |
| `copy_one_violator` | wrong full copy violates reached C1 | passed-account membership; distinct chosen good/bad copies; explicit singleton reached successful call |
| `copy_two_violator` | wrong copied data violates reached C2 | membership; distinct chosen good/bad data; same index selected twice is permitted |
| `owner_copy_violator` | wrong full copy violates reached CO | membership; distinct chosen full images; owner-return linkage is not claimed |
| `two_occurrence_satisfier` | two reached calls, successor threading, both entry rows, all three copy rows | arbitrary image function and input slice; no logical premise; call list has two actual successful constructors, not an empty-domain test; entry cell interpretations indexed explicitly |
| `lane_image_changes` | symbolic counter byte 0 versus 1 changes bytes | arbitrary 88-byte prefix and 679-byte suffix arrays; no logical premise |
| `lane_image_width` | these images have length 768 | same array widths, arbitrary byte; no PlatformWord64 premise or huge concrete normalization |
| `singleton_member`, private `singleton_selected` | entry membership/provenance for the fixture's one-account slices | singleton selection input; the latter's membership is the named passed-account precondition |
| `changing_interface_satisfier` | two reached calls with pre/post/pre threading, both EntryData/EntryLamports rows, all C1/C2/CO rows, changing 768-byte lane images; excludes old B(s0) ∧ B(s1) | adopted carried row; **two actual opaque borrow+deref successes with the named 0→1 images**; arbitrary handles/header/tails/copy base/ix/seeds. It constructs physical states and occurrence copy models; it does not prove that these source preconditions occur in a complete handler, relate the copy models to emitted calls, or prove validator validity |

The violators have actual reached-call witnesses and successful returned copies, not unreachable/failed-call witnesses. The changing relative witness explicitly derives EntryData from the SDK row and supplied successful source reads, rather than assuming the physical read equations or entry reconstruction being demonstrated. SDK successes cannot be constructed from an opaque declaration alone. This is the same source-success boundary respected by round 15; the real changing execution and all remaining consumer premises still need a joint witness in later rounds.

## Consumer repair index

The complete original audit index is also reproduced in [CONSUMERS.md](BORROW-FIX-20261118-evidence/CONSUMERS.md), with its original immutable branch labels: [BORROW-STATE-AUDIT section 5](BORROW-STATE-AUDIT-20261118.md#5-exhaustive-theorem-consumer-index). Every positive B/C1/CO/C2 consumer there must migrate before use in a changed physical execution; the table also labels controls/diagnostics that do not themselves need sequence re-establishment. This includes P1 marker/creation, Pool plan/settlement/whole-handler/process and payment-bound consumers as well as the headline STATE-RAW and VAULT rows. Single-root results need local membership/provenance repair for the new interface; they are not claimed false merely for having one old B instance.

[STATE-EXTENSION.md](BORROW-FIX-20261118-evidence/STATE-EXTENSION.md) extends that complete index to `aspis/state-20261117` at `78c12e43a64e408c7cac20cff299858bb5a1b944`, including all direct theorem signatures. It finds **15 affected statements in 11 direct STATE files**, including FreshExclusion6, InitializeExclusion11 and EntryOwner11. Ten additional files form import controls; mere imports are not classified as retained inconsistent premises. Shared inherited consumer statements remain in the original index. Owner-only compatibility, source-selection/log extraction, System-owner and write-model controls are distinguished from the physical read/copy consumers.

## Validation and resources

Smallest module first: `BFIX-carried-01`, exit 0. All ten final Lean source hashes have a clean X21 compile. [COMPILES.json](BORROW-FIX-20261118-evidence/COMPILES.json) retains every attempt's exact target, runner/command, source SHA256 and source-revision note, complete LEAN_PATH, exit, wall time, peak RSS, swaps, cgroup peak/limits, admission accounting and complete `#print axioms` output. It also retains the recreated runner and all reference links. Every attempt used `FV_CAP_G=8 bash $W/fv_slot.sh BFIX-... 300 bash $W/p0/bfix/scripts/run.sh MODULE`, `lean -j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. HOLD was checked absent before **each** launch; only one lane compile ran at once. No package/manifest replay, cold build, Rust, Aeneas, SBF, runtime regression or release gate was run.

Exact environment: own fresh `W/p0/bfix/objs-x21`, then read-only `W/state-rekey/objs-x21`, `W/p0/rekey/objs-x21`, `W/p0/vault/objs-x21`, `W/p0/vcons/objs-x21`, `W/p0/sraw/objs-x21`, then committed `env/x21/lean_path_joint.txt` (SHA256 `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`). No retired overlay is used. Because Lean resolves a `contracts` package from its first root, 62 missing contract object paths were reference-linked to the ordered read-only roots (no byte copying); these paths are enumerated in COMPILES.json. Own objects take precedence. Read-only objects/program environment were reused, not rebuilt.

Verified all four historical X7 source hashes supplied in the brief. Separately checked the **current pin 25693841f3e** Pool Funs/Types against the X21 installed sources and the POOL-R3A raw sources: respectively `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` and `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`, both equal. The historical Pool Funs hash is not the compiled pin. These checks are source identity, not a new emission/build gate.

Failed attempts are retained: `BFIX-entrydata-01` was the package-path missing-object failure, repaired by reference links; `BFIX-fixtures-01` exposed unsupported dependent elimination of X21 Result/ITree equality, repaired by `Result.ok_injective` and constructor projections; `BFIX-changing-01` exposed nondefinitional Slice/Vec representations and a singleton-index proof gap, repaired with their symbolic representation lemmas and membership bound. Failed partial axioms output is not accepted evidence. `BFIX-changing-02` passed; `BFIX-changing-03` was required by adding EntryLamports to its conclusion. No unchanged full regression or memory-pressure retry occurred.

All clean results use only propext, Classical.choice, Quot.sound and these pinned external constants:

| External | Row and declaration |
|---|---|
| `solana_pubkey.Pubkey` | SdkTypeModels, shared opaque key carrier (`AspisShared/TypesExternal.lean:27`, X21 packaging of the emitted SDK type) |
| `alloc.rc.Rc` | S2TrustedSdkBorrow, `AspisX2/TypesExternal.lean:64` |
| `core.cell.RefCell` | S2TrustedSdkBorrow, `AspisX2/TypesExternal.lean:29` |
| `core.cell.Ref` | S2TrustedSdkBorrow, `AspisX2/TypesExternal.lean:36` |
| `solana_account_info.AccountInfo.try_borrow_data` | S2TrustedSdkBorrow, `AspisX2/FunsExternal.lean:255` |
| `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | S2TrustedSdkBorrow, `AspisX2/FunsExternal.lean:99` |

Declarations cited above are in `evidence/aspis-extraction-20261112/x21-install/host-record/joint/src/`. No new axioms, incomplete proofs or reduction shortcuts occur in final source. Every new theorem has an executed `#print axioms`; the relative changing witness does not hide its SDK assumptions in a new axiom.

The final fetch/merge brought only unrelated RR sources/records from origin; none of these ten sources or their imported dependency closure changed, so no unchanged compile was repeated.

Mac disk was 94 GiB free on recovery and 103 GiB before the source/record commit; checked again before commits against the 5 GiB STOP rule. Host remained at 48 GiB free/98%; own overlay was under 1 MiB including reference links after compilation. No deletion, wallet/key action, deployment or external message occurred. Out of scope: consumer re-establishment (next rounds), RR, privacy and deployment.

Landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version` at `3207807e596` exited 0. [LANDING.json](BORROW-FIX-20261118-evidence/LANDING.json) retains the exact tool hash/output and wall time. All 15 landing paths were additions inside the allowed directories; all ten Lean files had exact-source clean X21 receipts. No conflicts, unsound constructs, raised limits, oversized blobs, attribution lines or exit-0 incomplete-proof entries were found. The displayed failed-attempt axiom sets are historical diagnostics only. X20/bind-first informational counts are zero because this lane uses the mandated X21 environment. Subsequent changes are records only; no gate was repeated.

Next deliverable: re-establish VAULT-CONS solvency on the corrected occurrence interface, followed in the mandated order by STATE-RAW, VAULT-CONFIG and any still-needed STATE results, and construct the joint real changing-data source/runtime satisfier. The original security target is unchanged.

Status: target not yet established.

## Lead review of round 1 (soundness lead, session zk-a9 holding the former zk-11 role, 18 November 2026)

Accepted: the corrected interface is installed in the form the audit's section 4 prescribes, and all ten Lean files
have clean X21 receipts. Statements read in full by the lead (PoolBorrowCarried, EntryData, EntryLamports,
ReachedCall, SuccessiveCalls, the three ...At copy contracts, physical_borrow, physical_clone_borrow,
changing_interface_satisfier). What each is:
- PoolBorrowCarried, EntryData, EntryLamports and the three ...At contracts are DEFINITIONS (contract hypotheses), not
  theorems. Nothing about the emitted Pool is proved by them.
- physical_borrow and physical_clone_borrow are local lemmas: a read of a passed account at ONE entry occurrence.
- changing_interface_satisfier is a RELATIVE satisfier. It takes PoolBorrowCarried and two successful SDK reads with
  different lane images as hypotheses and builds everything else. It is not the joint real changing-data satisfier:
  it has singleton account slices, supplied copy models, and no emitted handler.
Two conditions the consumer rounds must meet before any sequence theorem is called re-established:
1. The link from execute n to the emitted copy boundary. The ...At contracts speak about a supplied family
   execute : Nat -> Semantics. The emitted copy functions are single pure functions of their arguments. Each consumer
   must state the link between the two as an explicit premise, and its joint satisfier must include that link at two
   occurrences with changing data. Since equal arguments give equal results, the satisfier must show the two
   occurrences pass different account-info values; if the link forces the two posts to agree, that is the old
   vacuity again and the round STOPS.
2. Fresh handles per entry. One cellBytes for the whole sequence, with EntryData at every occurrence, implies that a
   handle value appearing at two entries carries the same entry data there. That consequence must be written in each
   consumer's record with its justification (the S2-ENTRY fresh-cells text), and the joint satisfier must use distinct
   handles for the same key at the two occurrences.
The sequence-level VAULT-CONS, STATE-RAW and VAULT-CONFIG theorems stay SUSPENDED. Round 2: VAULT-CONS solvency.
Status: target not yet established.
