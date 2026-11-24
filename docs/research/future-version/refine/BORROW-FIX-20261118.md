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

## Round 2 — mandatory joint-premise STOP (18 November 2026)

**No VAULT-CONS sequence statement is re-established.** The mandatory (A) preflight fails in a retained arithmetic conjunct, independently of the corrected borrow/copy interface. A successful positive distinct-account Token transfer is incompatible with `PoolArithmetic16 token u s`. Both the unsigned deposit and signed withdrawal copy-boundary subcases are now compiled negative results. This is a finding about the universal contract encoding, **not** a counterexample to SPL Token or to solvency. No replacement solvency theorem is proved from these inconsistent premises.

Merged `origin/future-version` first (initial merge already up to date at local source base `8ad61896d77a92be7e43678387c0e5090cd853e6`). Final fetch/merge fast-forwarded to `ca43a62e71cae09a425da0e33279573345a882f5`; only unrelated RR files changed, with no change in these modules or their dependency closure, so no compile was repeated. Read the complete repository AGENTS, the round-1 lead review and landing merge message `a5fad8bfc0d`, audit sections 3–5 and the VAULT consumer index. Sparse patterns were not widened. No old VAULT-CONS source was edited. The old sequence applications remain **superseded for changing physical executions and SUSPENDED**, with their original proofs retained unchanged.

### A: failed conjunction, before sequence re-proving

The intended replacement preserves the physical amount conclusion of `committed_sequence_solvency17`: genuine `some aBase`/`some aEnd` observations and `aBase + sequenceSum17 deposits16 observations ≤ aEnd + sequenceSum17 debits16 observations`. Its source premises must replace the terminal `Root13` borrow/copy fields with carried/entry/occurrence contracts, retain actual successful source computations and physical threading, and retain the round-16 amount evidence. The retained portion already prevents the required positive deposit/withdrawal witness. Consequently **there is no finalized full corrected sequence-theorem statement or joint satisfier in this round**: (A)'s STOP applies before that deliverable can be certified. The complete old statement is retained at `lean/refine/AspisVaultSequenceSolvency17.lean:85–103`; it is not relabelled as a corrected statement. This is an explicit uncompleted requirement, not a premise-removal claim.

The minimal failed conjunction is written and compiled in full, with every argument explicit, in [STATEMENTS.md](BORROW-FIX-ROUND2-20261118-evidence/STATEMENTS.md). For deposit it is:

```lean
PoolArithmetic16 token u s ∧
AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16 ∧
src ≠ dst ∧
account_write.invoke_copy_two_v1 (transferOne2 token src mint dst authority)
  (Array.to_slice infos) 0#usize 2#usize = .ok (.Ok copies)
```

Here `infos : Array AccountInfo 5#usize`; `transferOne2` has the real four-meta, ten-byte TransferChecked format, amount **one**, and source/destination meta positions 0/2. `transfer_one_decodes2` proves its actual `instructionOp3` decoder result. The signed withdrawal conjunction substitutes `signedCopySuccess` and `invoke_signed_copy_two_v1 ... seeds 0 2`; it too implies False. Neither negative theorem assumes EntryData, a balance conclusion, a whole-handler outcome, account-slice singleton, or the old B/C contracts. It applies whatever the full handler slice or call history is. These are **necessary CPI subcases**, not a fabricated full handler fixture. No full-width two-transaction witness, fresh-handle witness, or write-followed-by-handler-continuation witness is claimed.

Exact cause:

1. `AspisVaultPoolArithmetic16.lean:15–16` defines `unsignedExec16 u infos ix before` by the **pure** SDK success `program.invoke ix infos`, independent of `before`; :18–20 does the same for signed invocation.
2. `poolArithmetic16` (:30–33) installs `amountEffect3` for every infos/seeds. `amountEffect3` in `AspisVaultAmountEffect3.lean:132–139` quantifies **every physical before** satisfying only `NonNative3` for the selected key, without carried-input/predecessor linkage.
3. A successful emitted copy, with the retained `unsignedCopySuccess16` or `signedCopySuccess` contract, therefore makes that same instruction successful at a counterfactual zero-source predecessor. `zeroToken2` constructs an Initialized, non-native, 165-byte image; `zero_token_domain2` proves its domain and `vaultAmount1 = some 0` symbolically.
4. `RawEffect3` then requires `b + 1 = 0` at the source of a distinct transfer. `raw_positive_transfer_zero_stop2` proves the contradiction for **every** positive amount. It does not rely on the counterfactual image being the actual passed account or having a matching mint/authority; the erroneous all-before quantifier is precisely what omits that linkage.

The zero image's shape is proved before amount use. A generic lemma handles all-zero little-endian strings. No 165-byte broad normalization or enlarged recursion/resource limit is used in the successful proof. An earlier small-image `rfl`/simp attempt hit default recursion depth and was replaced with symbolic list equations, rather than raising the limit.

**New finding for the owner:** the audit's SAFE classification of state-indexed arithmetic did not cover `unsignedExec16`/`signedExec16` turning a pure emitted success into success at arbitrary states. Correcting only B/C does not repair this retained conjunct. The adopted SPL-LEGACY-EXEC21 text in `AspisVaultAmountEffect3.lean:6–22` says *successful instructions* have checked subtraction/addition semantics; it does not adopt success for one immutable argument tuple at every counterfactual predecessor. No new row is adopted here. The next repair must make the execution-success/effect relation occurrence/predecessor scoped (or prove the exact input-state consistency guard), while retaining the real SPL arithmetic conclusion. Adding sufficient funds to the **actual** root alone does not fix the universal contract. The generic `amountEffect3` theorem with genuinely state-dependent `exec` is not refuted.

### B and C: compiled consequences, without claiming a satisfier

`AspisVaultOccurrenceBoundary2.lean` defines explicit caller/source obligations `EmittedOneAt2`, `EmittedTwoAt2`, `EmittedOwnerAt2`. Each equates `execute n` at the complete supplied arguments to the **emitted** boundary function at those arguments. They are Prop definitions, not adopted SDK facts or emitted implementation proofs.

`equal_arguments_one2`, `equal_arguments_two2`, and `equal_arguments_owner2` compile the equal-arguments consequence for arbitrary occurrence positions `n,m`. `equal_arguments_selected_posts2` composes C1 at two reached occurrences, membership, one successful copied result and both source links to prove equality of the two selected full post copies. This equality is conditional on equal complete arguments; it does not force posts to agree when fresh account-info values differ. No joint witness showing different arguments is credited because A stopped first.

`repeated_handle_entry_data2` compiles the stronger cell-level statement: two passed accounts with `a0.data = a1.data`, selected at arbitrary indices in two entry slices under **one** cellBytes, have equal entry physical data. It does not require equal keys; for the same-key case it says exactly the requested consequence. `changing_entries_fresh_cells2` proves different data cells, different AccountInfo values, and different slices when the two selected entry bytes differ at the same index. These results derive representational requirements; they do not manufacture opaque Rc values or assert actual fresh reconstruction.

Justification is in the **accepted** SDK class, not a new adoption. The S2-ENTRY paragraph in `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-TRUST-ROWS-20261112.md:137–144` says:

> each non-duplicate AccountInfo has its own freshly created Rc<RefCell<..>> for lamports and data, with no borrow outstanding;

and:

> a duplicate entry (dup marker) is an Rc clone of the earlier AccountInfo, so it shares both cells.

That supports constructing fresh entry cells for different invocations; it does not prove that opaque immutable Rc values at two invocations are unequal in Lean, nor bytes=physical-pre. The latter is the separately adopted EntryData row, owner item 7. A future satisfier must supply/derive distinct cell values for changing same-key entries and prove exact membership/provenance. No freshness premise is silently upgraded to a theorem about actual SDK output.

### C2: pinned emitted continuation inspection; joint test remains blocked

Inspected the **current X21** `W/x21env/joint/src/AspisX2/Funs.lean`, SHA256 `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`, pin `25693841f3e`. The checked-out historical `x21-install/host-record/joint/src` source has the old X7 hashes and different line numbers; it is **not** the source credited here. Initial inspection used that historical copy; the final site citations and source audit were corrected to the installed pin before recording. [EMITTED-SITES.md](BORROW-FIX-ROUND2-20261118-evidence/EMITTED-SITES.md) retains numbered installed-source excerpts.

| Handler / site in installed Funs | Continuation after first direct account-data WRITE | Carried-data read after that WRITE? |
|---|---|---|
| Deposit: writer :18782, first WRITE :18812; handler :20412 | lane write → `write_root_page_v1` → return. Page writer :18656 has only more writes; handler returns `r5`. All account-data length borrows precede writes. | None in this suffix. |
| Terminal transfer/withdrawal: writer :25796, first WRITE :25844; handler :27152 | lane write → page writes → marker write → successful `set_return_data` → return. Length borrows occur first. | None in this suffix. |
| Initialize: writer :27569, first WRITE :27587; handler :29094 | `initialize_writes_fit_v1` runs first; then master write followed by eight lane writes; successful return. | None in this suffix. |
| Checkpoint: writer :29318, first WRITE :29347; handler :29404 | length read and both bounds checks first; checkpoint write → master write → return. | None in this suffix. |

The deposit and withdrawal Token CPIs write Token accounts before the direct Pool WRITE suffix. Their following delta validation reads the returned **AccountCopyV1 vectors**, not `try_borrow_data` through the old Token handle: :19439–19449 and :25730–25739. The five-info arrays and copy indices 0/2 are visible there. Creation paths similarly route created-account checks through returned copies/created lengths; no new post-write same-handle data-borrow site is reported. Reused write/log order results: `AspisVaultTerminalPrefix8.lean:31` (`terminalWrites_prefix8`), `AspisVaultPoolSource16.lean:197–262` (`terminal_shape16`), and `AspisVaultRootAccounting16.lean:37` (`computed_source16`). They are cited as existing source/log facts, not recompiled or re-proved. A log of writes alone does not prove the absence of an unlogged read: the continuation inspection above supplies that source check.

This is a source inspection of the pinned continuations, not a compiled whole-handler no-read theorem or the requested joint execution test. A stopped first, so **condition 3 is not reported fully discharged**. No new snapshot interpretation is adopted and no false same-handle post-write-read equation is assumed. The joint satisfier including these continuations remains part of the next deliverable after arithmetic repair.

### Scope, hypotheses and before/after accounting

All exact theorem statements, binders, file:line and full successful source bytes are in [STATEMENTS.md](BORROW-FIX-ROUND2-20261118-evidence/STATEMENTS.md). Classification: every result this round is a **local logical/source-interface diagnostic**, not a component refinement, sequence solvency theorem or composed security result.

| Hypothesis / parameter | Class and justification |
|---|---|
| arbitrary keys, amount, physical states, functions, base copy, arrays, seeds, positions | mathematical universally quantified parameters; no existence/success claim |
| positive amount / src≠dst; program id and decoder result in generic stops | caller transfer-domain obligations; the concrete one-unit wire constructor discharges program id and decoding in the CPI stops |
| `PoolArithmetic16 token u s` | retained round-16 **claimed projection** of adopted SPL-LEGACY-EXEC21; this round disproves its compatibility with positive pure SDK success; not a newly accepted row |
| `unsignedCopySuccess16`, `signedCopySuccess` | adopted RuntimeCpi/S2 error-propagation contracts; source definitions `AspisVaultPoolSource16.lean:15` and `AspisVaultSignedCopySuccess8.lean:11` |
| successful invoke/copy equations | explicit **satisfier-only source-success assumptions** in these negative preflight tests; opaque SDK boundaries, not fabricated handler successes |
| `Emitted*At2`, ReachedCall, successful returned copy, index membership | **caller obligations**, exact actual boundary/occurrence/provenance links for B's diagnostic; they assert no balance or solvency |
| EntryData at the two slices | **adopted runtime row**, OWNER-DECISIONS-20261118 item 7; slice membership and handle equality/changed bytes are caller-selected diagnostic conditions |
| C1/copyOneStateAt in selected-post lemma | **adopted RuntimeCpi/S2 contract realization**, round-1 corrected definition; actual occurrence and source link remain caller obligations |
| zero source amount in raw-effect lemma | mathematical diagnostic precondition; discharged by `zero_token_domain2` in both arithmetic stops, not assumed of the real transaction |

No theorem this round assumes PoolBorrowCarried to fabricate a global borrow row; the B/C interface diagnostics need no borrow success. EntryLamports is imported for the corrected interface context, but no theorem silently claims a joint realization of that row.

| Required consumer | Before | After this round |
|---|---|---|
| `roots_accounting16` | Root13 at every successful root + positional AmountEvidence16 | **SUSPENDED**, no replacement; retained arithmetic blocks positive Pool subcase before induction. |
| `committed_transaction16` | CommittedTrace13 + TransactionEvidence16 + initial custody/live | **SUSPENDED**, same blocker. |
| `accounting_transactions16` | all CommittedTrace13 + positional transaction evidence | **SUSPENDED**, same blocker. |
| `per_committed_transaction16` | preceding premises + postInitialization | **SUSPENDED**, same blocker. |
| `committed_sequence_conservation17` | preceding premises + same sequence threading | **SUSPENDED**, same blocker. |
| `committed_sequence_solvency17` | same premises; Some endpoint amounts and Nat inequality | **SUSPENDED**, same blocker. |

There are **no re-established statements**, hence no claimed before/after quantifier or conclusion change. Old source bytes are unchanged. SAFE per-transaction/single-root proofs and `telescope17` are reused only as references during inspection; none is re-proved as a workaround. The proposed borrow/copy replacement has not been promoted to an applicable sequence result. A complete corrected statement, all-premises changing-data witness and D proofs remain uncompleted under A's explicit STOP.

Out of scope: **STATE-RAW, VAULT-CONFIG, aspis/state-20261117** (later rounds, in that order), **P1-ACC, RR, privacy and deployment observations**. This round lifts no suspension.

### Validation receipts and resources

[COMPILES.json](BORROW-FIX-ROUND2-20261118-evidence/COMPILES.json) includes every attempted target, argv, exact source SHA256, source-revision note, full LEAN_PATH, exit, GNU time wall/RSS/swaps, cgroup cap/peak, admission and complete axioms output. The unchanged round-1 runner and all reference links were reused. Own `W/p0/bfix/objs-x21` is first, then exactly the round-1 read-only overlays and X21 joint path. No retired emission/model tree was rebuilt or copied. Host disk remained 48 GiB free / 98%; own complete overlay 1.2 MiB.

| Final module | Exact receipt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| `AspisVaultOccurrenceArithmeticStop2` | `W/receipts/BFIX2-arithmetic-06` | 0 | 2.70 s | 4,696,220 | 0 |
| `AspisVaultOccurrenceBoundary2` | `W/receipts/BFIX2-boundary-01` | 0 | 2.59 s | 4,643,076 | 0 |
| `AspisVaultOccurrencePreflightStop2` | `W/receipts/BFIX2-preflight-02` | 0 | 3.04 s | 4,690,420 | 0 |

All launches checked HOLD absent immediately before `FV_CAP_G=8 bash $W/fv_slot.sh BFIX2-... 300 bash $W/p0/bfix/scripts/run.sh MODULE`; one lane scope at a time. Runner: Lean 4.36.0-rc2 `-j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. No limit raised. The arithmetic 01–05 failures are retained: representation reduction, an incompletely simplified product equation, then default recursion-depth/list-simplification issues. Symbolic shape lemmas replaced the problematic reduction; no failed proof is credited. Preflight-01 passed; preflight-02 was required by the **source change correcting comments' emitted site numbers to the actual pin**. No unchanged successful compile was rerun. Arithmetic-01 printed stale round-1 revision.txt metadata; exact source SHA256 remains recorded and COMPILES.json supplies the correct base+uncommitted-source revision. Revision metadata was corrected before attempt 02.

Every final theorem has an executed `#print axioms`. All final results use only propext/Classical.choice/Quot.sound and pinned external declarations:

| External constant(s) printed | Trust row |
|---|---|
| `solana_pubkey.Pubkey` | SdkTypeModels (shared carrier) |
| `alloc.rc.Rc`, `core.cell.RefCell` | S2TrustedSdkBorrow |
| `solana_program.program.invoke`, `...invoke_signed` | RuntimeCpi |
| `account_write.invoke_copy_two_v1`, `...invoke_signed_copy_v1`, `...invoke_signed_copy_two_v1`, `...invoke_signed_copy_owner_and_account_v1` | RuntimeCpi + S2TrustedSdkBorrow copy-boundary instantiation |

These are the X21 packaged Pool external declarations identified by the Pool externals map and trust-row copy paragraph (:130–132). No non-emission axiom, sorryAx or reduction shortcut occurs in successful results. Failed-attempt axioms are historical diagnostics only. No complete manifest/runtime/Aeneas/Rust/SBF/deployment suite was run; the changed deliverable is local Lean diagnostics and records.

Next deliverable: repair the retained pure-success/all-predecessor arithmetic projection at actual occurrences; restate the complete corrected sequence premises; prove the joint full-width changing-data sequence with the emitted links and write continuations; only then resume `roots_accounting16` through `committed_sequence_solvency17`. Preserve the release target and all suspensions.

Status: target not yet established.

Round-2 landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version` at `c7f79fcb376943a3cd36b95b3d41a6be231a855a` against `ca43a62e71cae09a425da0e33279573345a882f5` exited **0**. [LANDING.json](BORROW-FIX-ROUND2-20261118-evidence/LANDING.json) records command, script SHA256, output and wall time. All three final Lean sources have clean exact-source X21 receipts; no unsound constructs, raised limits, oversized blobs, attribution or successful incomplete-proof entries. The sole modified existing path is this explicitly requested append-only round record; all Lean/evidence paths are additions. Subsequent changes are records only; no gate rerun. Mac disk was checked before each commit, 168 GiB free, above the 5 GiB STOP threshold. No deletion, key/wallet action or deployment occurred.

## Lead review of round 2: the STOP is correct, and it is a third finding of the same kind (soundness lead, session zk-a9, 18 November 2026)

Accepted as a compiled STOP at step (A). Three modules clean in X21. The lead read the definitions and confirms the
finding from the source, independently of the worker's proof:
- AspisVaultPoolArithmetic16.lean:15-20 defines unsignedExec16 / signedExec16 as "if the pure SDK invoke of (ix, infos)
  succeeds then some post else none". The test does not mention the physical state b.
- AspisVaultAmountEffect3.lean amountEffect3 quantifies over EVERY physical before whose selected account is in the
  non-native domain, and concludes the checked amount equation between before and after.
- So poolArithmetic16, together with one successful positive transfer between distinct accounts, asserts the amount
  equation from a before in which the source holds zero: b + n = 0 with n > 0. The premises are contradictory.
What this means, stated plainly. This is a defect of the contract ENCODING. It is not a counterexample to SPL Token,
to the Pool, or to solvency. But every theorem that takes poolArithmetic16 among its premises and covers a
transaction with a successful positive transfer is vacuous for that transaction. Those are the round-16 VAULT-CONS
results (AspisVaultRootAccounting16, AspisVaultPoolAccounting16, AspisVaultTransactionAccounting16) and everything
built on them, including committed_sequence_solvency17 and the STATE-RAW solvency conjuncts.
Correction of earlier claims (AGENTS.md security section 2):
- the 18 November audit classified the per-transaction arithmetic as SAFE. That classification is SUPERSEDED for
  every result that uses poolArithmetic16;
- the earlier records that call VAULT-CONS solvency established, landed or complete are SUPERSEDED: it is not
  established for any execution containing a successful positive transfer. The release target is unchanged.
This is the third defect of one family (RootsBuilt on 17 November; the stateless borrow and copy contracts on
18 November; now pure success applied at every state). Each was found only by building a joint real-shaped
satisfier. Per AGENTS.md security section 7 the lead is not commissioning another single repair first. Next:
1. a read-only CLASS audit of every contract and every Exec-style definition on future-version and the lane branches
   for the shared shape: a result of a pure emitted function related to a universally quantified physical state;
2. then the arithmetic repair, as an occurrence-scoped re-encoding of the adopted SPL-LEGACY-EXEC21 row (success and
   effect at a reached call, between that call's pre and post), covering whatever the class audit finds beside it.
Round 2 also compiled the two consequences the lead asked for (equal arguments give equal copies; a handle seen at
two entries carries the same entry data) and inspected the emitted continuations for reads after writes (none found
in the four handlers). The inspection is a source reading, not a theorem; condition 3 is not discharged.
All VAULT-CONS, STATE-RAW and VAULT-CONFIG sequence results stay SUSPENDED; the round-16 per-transaction VAULT-CONS
results are now SUSPENDED as well.
Status: target not yet established.

## Class audit and its consequences (soundness lead, session zk-a9, 18 November 2026)

The read-only class audit the round-2 review called for is recorded as PURE-STATE-CLASS-AUDIT-20261118.md (source and
records inspection at future-version ca43a62e71c and the lane branch tips it lists; nothing compiled, nothing replayed).
Its first table is the list of affected results. The lead read the audit's classification sections and checked its
main new claim against the source; the rest is the audit's reading and is NOT yet kernel-checked.
Five shapes, all of one family (a pure emitted result tied to a universally quantified state):
- B, the global key-indexed borrow (known since the 18 November finding);
- C1 / CO, a copied account image asserted at every predecessor (known);
- C2-all, NEW in scope: the two-copy contract is stated for one interpretation, but four whole-handler theorems take
  it for EVERY physical state. The lead confirmed the binder at AspisPaymentProcess.lean:49,
  AspisPaymentPhysicalBound19.lean:97, AspisPoolWholeHandlerStep.lean:55 and AspisPoolWholeProcessStep.lean:44. The
  real post-state of a transfer depends on the balance before it, so the real execution cannot meet that premise
  once a settlement succeeds;
- A, pure invoke success applied at every state (round 2, compiled);
- H, NEW: one argument-free stack-height result is required to be non-top at every nested Pool node (Rules10,
  RawRules16), which excludes any successful top-level processor call in the same interpretation. Source reading
  only; to be compiled before it is relied on.
Additional SUSPENSIONS, effective now, beyond those already recorded:
1. P1-ACC physical whole-handler and payment results: terminal_handler_final_step, terminal_process_final_step,
   payment_process_final_step, physical_payout_without_extraction_bound19 (C2-all, and B, C1 inside them). Earlier
   records that give these conditional refinement credit for the real payment path are SUPERSEDED.
2. P1-ACC marker and local copy results of rounds 33, 35 and 36 (seed_log_copy, created_marker_log_fields,
   marker_log_fields, full_fold_marker, root_marker_size, seed_creation_physical, marker_creation_physical,
   marker_stage_thread): their C1 / CO premises quantify every predecessor even where the theorem uses one.
   "MARKER done" in the earlier log is SUPERSEDED.
3. STATE-RAW F7 (foreign_fold10, f7_same_trace10, preprocessing_scope10) and the VAULT-CONS non-Pool arithmetic
   (nonPool_accounting16, nonPool_physical_amount16): shape H, pending the compiled check.
NOT suspended, with the reason: the other local results that use the global borrow once (P1-ACC identity and
terminal settlement steps, VAULT-CONFIG terminal configuration, STATE-RAW local endpoints). The audit classes them
restrictive but consistent for one compatible snapshot. They carry no credit for a changing execution, and none may
be composed across entries until re-encoded.
NOT affected, per the audit (do not suspend by import association): the verifier-side Rust-level bound and the
P1-PARSE pinned model gate, NULLIFIER's returned-nullifier equality, CAMPAIGN's model bound, COMPLETE's statement,
and the RR lane (model-only, no emitted externals).
Every affected theorem remains a correct Lean theorem. What fails is its applicability to a real changing execution.
None of this is a counterexample to the Pool, to SPL Token or to solvency. The release target is unchanged.
Repair, one form for the whole class (the audit's section "Shared repair form"): each external contract is stated at
one reached occurrence, between that occurrence's pre and post, with the arguments' provenance explicit. The audit
finds every repair to be a re-encoding of an already adopted row (EntryData / EntryLamports, RuntimeCpi + S2 read-back,
SPL-LEGACY-EXEC21, RuntimeStackHeight) and proposes no new row. Order of work: finish the occurrence interface
(arithmetic and stack height, round 3), then re-establish consumers with the joint real-shaped satisfier first, in
the order VAULT-CONS, the P1-ACC payment path, STATE-RAW, VAULT-CONFIG.
Status: target not yet established.

## Round 3 — occurrence arithmetic and invocation height

18 November 2026. **H is now a compiled contradiction; the pure emitted height link is a compiled STOP for the lead/owner.** Installed the two local occurrence contracts below as re-encodings of adopted rows, with no new adoption. No consumer is re-established and no suspension is lifted. These are local interface statements and diagnostics, not a whole-handler refinement or a deployment result.

Read the complete `/Users/dominic/ZK/AGENTS.md`, round-2 lead review and class-audit consequences, the audit's first table, A, H, Shared repair form, and its relevant contracts/definition/consumer census rows (including Rules10, RawRules16, amountEffect3, RuntimeFaithful31 and SourceCall21). The audit's reading is not credited as proof. Fetched and merged `origin/future-version` before compiling (merge `18c63ab17aa4d3fa61ad16a9eb93a4a242791326`, lead parent `80bfb5ebc9dd94374ea96a27100d1c7fc2ff57c6`). The merge brought unrelated RR records and the lead suspension record; no old contract/theorem source was edited. Sparse patterns were not widened.

### Statements and authority

[STATEMENTS.md](BORROW-FIX-ROUND3-20261118-evidence/STATEMENTS.md) gives the **complete exact source, every statement/binder and file:line, and SHA256** for all five added modules. It is part of this round's statement record. The contract bodies, fully stated here, are:

```lean
AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token calls n ix infos root :=
  ReachedCall calls n ix infos root → ix.program_id = token →
  ∀ key, NonNative3 token (root.pre key) →
    ∃ op, instructionOp3 (ix,[]) = some op ∧
      RawEffect3 op key (root.pre key) (root.post key)

AspisContracts.RuntimeStackHeight.stackHeightAt observe calls n ix infos root depth :=
  ReachedInvocation calls n ix infos root → observe n = .ok depth
```

`ReachedCall` is the round-1 successful `.call ... true body` constructor at this exact list position. `ReachedInvocation` is its new outcome-general counterpart: `calls[n]? = some root ∧ ∃ signers before after success body, root = .call ix infos signers before after success body`. It includes failed attempts. `SuccessiveCalls` remains the round-1 equation `b.pre = a.post` for each consecutive pair. Neither contract quantifies a second physical predecessor; `root.pre` and `root.post` are that selected occurrence's own states. No consumer conclusion is a field of either contract.

**A authority, verbatim adopted SPL-LEGACY-EXEC21**, read at `AspisVaultAmountEffect3.lean:6–22`: “For the measured, deployed legacy Tokenkeg program, its successful instructions have the SPL Token state-transition semantics.” The relevant arithmetic text is “Transfer to a distinct destination of the same mint subtracts the encoded amount from source and adds it to destination, with checked arithmetic; self-transfer does not create a strict debit. An error rolls back that instruction's changes.” The same row says “The decoder and deployed Tokenkeg image must be linked to these semantics at release.” `amountEffectAt` preserves RawEffect3 and its complete decoder projection, including all operation alternatives; the fixture merely selects positive TransferChecked. It **supersedes `poolArithmetic16`/`PoolArithmetic16`'s unsignedExec16/signedExec16 instantiation for physical occurrence linkage**, not the generic state-dependent `amountEffect3` theorem/contract. No claim is made that sufficient funds alone proves SPL success: mint, authority, account/seed provenance, parsing and deployed-image linkage remain caller/release duties.

Full SPL-LEGACY-EXEC21 row text (same source, no new adoption):

> SPL-LEGACY-EXEC21:
> For the measured, deployed legacy Tokenkeg program, its successful instructions
> have the SPL Token state-transition semantics. In particular, for an existing,
> initialized, non-native token account whose token authority is the canonical
> Pool PDA (not a multisig or the system/incinerator special owner), a strict
> decrease in its amount at a token instruction is a Transfer/TransferChecked or
> Burn/BurnChecked from that account. Authority validation succeeds for its
> owner or its recorded delegate; for the delegate, the delegated allowance must
> cover the amount. For this non-multisig authority, validation requires the
> runtime signer privilege. Transfer to a distinct destination of the same mint
> subtracts the encoded amount from source and adds it to destination, with
> checked arithmetic; self-transfer does not create a strict debit. An error
> rolls back that instruction's changes. Token data cannot be changed directly
> by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
> image must be linked to these semantics at release.

**H authority, verbatim adopted RuntimeStackHeight text**, read in `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-TRUST-ROWS-20261112.md:77`: “SBF realisation the sol_get_stack_height syscall (invocation depth)”. The correction at :105 says “Since runtime_stack_height_v1 is opaque in the emission, the host branch does not enter the proofs; the direction of transfer recorded earlier stands (the emission must not be used for rejection facts at that check).” The full :77 paragraph limits accepted-implies transfer and explicitly excludes rejection transfer. `OWNER-DECISIONS-20261118.md:40–41` records RuntimePoolNestedOutcome15 as “an instance of the adopted compiler/translation class (10 November).” These texts are authority for occurrence-observed depth and the existing compiler-class gate, not an adoption of globally equal heights. `stackHeightAt` **supersedes the global height equation in `RuntimeStackHeight.nested11` and in the nested clauses of Rules10/RawRules16 when composing different invocation depths**. It does not replace the source-outcome proof or silently revise those old definitions. The rejected-call constructor's effective post is its pre by Execution21's existing rollback definition.

Complete RuntimeStackHeight entries read for this round:

> - RuntimeStackHeight, closed: host realisation is the constant TRANSACTION_LEVEL_STACK_HEIGHT = 1 (solana-instruction 2.3.3 lib.rs:290); SBF realisation the sol_get_stack_height syscall (invocation depth); it feeds require_transaction_level_invocation_v1 (processor.rs 797-803, CpiInvocationForbidden). Direction of transfer, recorded in the row: the host value admits every invocation depth the chain admits at depth 1, so the host program's accepted set contains the deployed one at that check. Statements of the form "accepted implies P" transfer from the emission to the deployed program; statements about rejection at this check do not. The soundness headline is of the first kind.

> - RuntimeStackHeight. Host realisation: Aspis's own cfg branch (processor.rs 786-795) returns the constant 1; the SDK's host get_stack_height returns 0. Since runtime_stack_height_v1 is opaque in the emission, the host branch does not enter the proofs; the direction of transfer recorded earlier stands (the emission must not be used for rejection facts at that check).

### Compiled arithmetic results and source link

`AspisAmountOccurrenceFixtures3.lean` constructs three full physical states with source/destination amounts `(3,0)`, `(2,1)`, `(1,2)` and identical other account images. Images have 165 bytes, initialized state and a zero native tag. The two calls use the **same complete instruction and infos**, not just the same bytes: round 2's ten-byte `transferOne2` encodes TransferChecked amount 1, source ≠ destination. Both call constructors are successful. `two_transfers_satisfier3` proves both ReachedCall facts, SuccessiveCalls, both amountEffectAt instances (all selected keys), entry-source amounts 3 and 2 (hence different and each sufficient for 1), and first.post = second.pre. It assumes no arithmetic effect. `token_byte_amount3` proves the packed observations; `small_transfer_effect3` proves the checked equations, including unchanged bytes for irrelevant keys. This is a structural interface satisfier, not an SPL implementation execution certificate.

`no_debit_violator3` rejects a successful positive transfer with source amount 3 both before and after. `insufficient_violator3` rejects a successful one-unit distinct transfer from an initialized non-native zero source, for **every** supplied post-state. Both are violations at their own reached occurrence, without counterfactual predecessors.

`old_refuted_new_holds3` proves, in the same two-occurrence situation, both new arithmetic rows and both exact source/outcome links, while refuting PoolArithmetic16. Its one additional premise is the emitted invoke success at those arguments; the proof **applies** round 2's `unsigned_arithmetic_positive_stop2`, rather than re-proving the old obstruction. The new satisfier itself does not need or manufacture that opaque success.

The exact success-to-occurrence premise is the **caller obligation** `EmittedInvokeAt3 calls n ix infos root`: it identifies this list element and call constructor, and requires `InvokeSuccessAt3 ix infos flag`, defined by `flag = true ↔ solana_program.program.invoke ix infos = .ok (.Ok ())`. `emitted_success_reached3` proves emitted success plus this link gives the selected successful ReachedCall; `reached_emitted_link3` checks the converse packaging for the supplied successful fixture. This is not asserted to follow from RuntimeFaithful31: that row is a successful root's final fold equation. SourceCall21 concerns a selected terminal handler and does not by itself identify this Token CPI. Actual source log/seeds/account completeness and predecessor provenance remain caller obligations. A signed CPI needs the analogous full-arguments link including its actual seeds; this round does not claim a signed source instance.

`equal_arguments_outcomes3` proves two linked equal-argument calls have equal Bool outcomes. **This does not refute the two successful transfers**: invoke returns Unit success, not account state. The compiled `old_refuted_new_holds3` simultaneously accommodates both links and different balances, conditional on that single source success. No theorem infers equal post-state from equal Unit results. The round-2 copied-value equal-argument obstruction still applies when those copied results are joined; no copy/source joint satisfier is claimed here.

### Compiled H check, replacement fixture, and mandatory STOP

Before installing H's replacement, `AspisStackHeightOccurrenceCheck3.rules_top_success_stop3` compiled the audit claim for **Rules10**: at any selected `.call ix infos signers before after success body` with `ix.program_id = pool`, Rules10 plus `processor.process_instruction pool topInfos data = .ok (.Ok ())` is False. The top source arguments need not equal the nested arguments; the nested success flag may be false. The proof extracts Rules10's non-top height equations and applies the existing `Hybrid15.nested_not_success15` from AspisVaultNestedResult15. It does not assume a rejection conclusion. This establishes the requested disjunction through Rules10; RawRules16 was read but not separately replayed. The claim is contradictory, so the alternative “consistent; lift precautionary suspension” does not apply. Only the lead can change suspension status.

`top_nested_satisfier3` constructs **one tree** with a successful outer call and a rejected nested child, both invoking the same supplied instruction (take Pool = ix.program_id). Its reached list is exactly `[root, child]`, and `root.body` is literally that child. An occurrence observation returns top at 0 and nested at 1. It proves both selected reaches, RootSuccess, child effective-post = pre, both stackHeightAt rows and unequal observations. `height_violator3` rejects reporting the top observation for that selected nested depth. These are structural runtime-interface fixtures; no emitted processor success is assumed or asserted for the outer node.

The exact remaining **caller/source obligation** is `EmittedHeightAt3 observe n := observe n = processor.runtime_stack_height_v1`. `equal_pure_heights3` proves any two such links equate their observations. `height_pure_link_stop3` composes both reached rows, both pure links and top ≠ nested to derive False. **STOP H at this compiled link obstruction**: the occurrence row can describe both depths; a single fixed interpretation of the argument-free pure emitted observation cannot instantiate both. This needs the lead/owner's source-environment/translation treatment before any consumer may be reinstated. No host constant behaviour or invented fresh-value axiom repairs it here.

### Every hypothesis and its class

All complete binders are in STATEMENTS.md; the classification below covers them without treating plain type parameters as trust assumptions.

| Binders / premise | Class and justification |
|---|---|
| token, src, mint, dst, authority, base, infos; ix, lists, positions, states, body, signers, Bool flag, observations, U8 values and post functions | Mathematical inputs / fixture parameters. No source success, physical validity, authority or deployment fact follows merely from their names. |
| `amountEffectAt`, RawEffect3 conclusion and NonNative3 selected-input scope | Re-encoding of adopted SPL-LEGACY-EXEC21 quoted above; RawEffect3 is proved in fixtures, never assumed as a fixture field. NonNative3 is the row's named domain, discharged by token_byte_amount3 (or reused zero_token_domain2). |
| ReachedCall, ReachedInvocation, exact list member and call arguments; SuccessiveCalls; path/depth being the actual invocation's depth | Caller provenance/threading obligations. Fixture constructors prove their list membership/tree nesting/threading; actual source/validator instance remains open. Depth parameter must be the selected invocation's actual depth, not an arbitrary number chosen to fit an observation. |
| source ≠ destination | Satisfier-only transfer-domain assumption, as required by the brief; no key-distinctness axiom. It is also the violators' explicit domain. |
| small_transfer_effect3's `debit`, `credit` | Arithmetic fixture parameters relating four small bytes, not assumed RawEffect3. Discharged for 3→2, 0→1 and 2→1, 1→2 by tiny closed decisions. |
| `top ≠ nested` in height fixtures | Satisfier-only depth-domain assumption for top versus nested invocations. Reused as a caller depth distinction in the pure-link diagnostic; no assertion that the pure external realizes it. |
| stackHeightAt | Re-encoding of adopted RuntimeStackHeight quoted above. Its depth/source identity is separately a caller obligation. |
| Rules10 + nested program=Pool + top source success in rules_top_success_stop3 | Deliberately tested **old-premise conjunction**, not a new assumption offered for use. Rules10 contains the adopted runtime height/compiler outcome encodings; exact top processor success and source/root identity are caller obligations. This theorem refutes their conjunction. |
| EmittedInvokeAt3 / InvokeSuccessAt3; equal_arguments_outcomes3's first/second links | Named caller/source success and exact-argument provenance obligations. Not derived from an adopted whole-handler row and not an adoption. Fixture conditional theorem packages both from one supplied emitted success and its actual successful constructors. |
| old_refuted_new_holds3's `success` | Caller/source computation obligation, explicitly conditional and not discharged by sufficient funds. It is not needed by two_transfers_satisfier3. |
| PoolArithmetic16 in the old refutation's proof | The **old contract being negated**, passed to the unchanged round-2 stop theorem, not retained as a new positive assumption. |
| emitted_success_reached3's `link`, `success`; reached_emitted_link3's `reach`, `success` | Caller source/list identity and actual source success; packaging consequences only. |
| height_pure_link_stop3's first/second rows, reachFirst/reachSecond, linkFirst/linkSecond, different | Adopted occurrence-height projection + caller selected invocation/depth/source links and depth distinction. Their incompatible pure instantiation is the conclusion under test, not a satisfier claim. |
| rules check's extracted stack/constant/nested equations | Old Rules10 clauses, not added hypotheses: RuntimeStackHeight / SdkConstant; reused nested_not_success15 proves the source-gate consequence. No PlatformWord64 premise is used anywhere. |

### Validation, reuse and scope

[COMPILES.json](BORROW-FIX-ROUND3-20261118-evidence/COMPILES.json) retains **all ten attempts**, complete argv, exact source hashes, **git revisions** (not revision-plus-notes strings), full LEAN_PATH, exit, wall, peak RSS, swaps, cgroup limits/peaks/events, admission and executed #print axioms output. [AXIOMS.md](BORROW-FIX-ROUND3-20261118-evidence/AXIOMS.md) lists **every** external constant printed by final theorems with its trust row. Final audits contain only propext/Classical.choice/Quot.sound and pinned emission externals; no non-emission axiom, sorryAx or reduction shortcut. Failed output is retained only as failed evidence.

| Final target | Successful receipt under W/receipts | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---:|---:|---:|
| AspisStackHeightOccurrenceCheck3 | BFIX3-height-check-01 | 0 | 2.59 s | 4,683,904 | 0 |
| contracts.SPL_LEGACY_EXEC21_amountEffectAt | BFIX3-amount-contract-01 | 0 | 6.70 s | 4,610,412 | 0 |
| contracts.RuntimeStackHeight_stackHeightAt | BFIX3-height-contract-01 | 0 | 5.70 s | 4,589,396 | 0 |
| AspisStackHeightOccurrenceFixtures3 | BFIX3-height-fixtures-02 | 0 | 2.96 s | 4,640,204 | 0 |
| AspisAmountOccurrenceFixtures3 | BFIX3-amount-fixtures-05 | 0 | 2.72 s | 4,677,980 | 0 |

Every launch checked HOLD absent, then used `FV_CAP_G=8 bash $W/fv_slot.sh BFIX3-... 300 bash $W/p0/bfix/scripts/run.sh MODULE`, one lane scope at a time. MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0; no cap or Lean limit raised. The unchanged round-1 runner/reference links were reused. Own `W/p0/bfix/objs-x21` is first, followed by exactly state-rekey, rekey, vault, vcons, sraw X21 overlays and committed X21 joint path (SHA256 f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d). Current installed Pool Funs/Types hashes were rechecked: 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc / 1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8, X21 pin 25693841f3e. No missing object was encountered or rebuilt. Host lane footprint 1.5 MiB, host free 62 GiB at the resource check; Mac free 164 GiB at source-commit checks. No deletion or wallet/key action occurred.

Arithmetic failures 01–02 were broad-list simplification/implicit reduction and selected-if elaboration timeouts; replaced by explicit symbolic byte projections and branch simplification, never by a larger cap. Attempts 03–04 isolated the remaining selected conditional/numeral rewrites; named tiny byte-value lemmas replaced them. Height-01's sole error was introducing a hypothesis before reducing the statement's let binder; height-02 fixed that source. Every retry changed source and recorded a real git revision. No unchanged successful compile was rerun. Reused round-1 occurrence definitions, round-2 decoder and stop theorems, existing nested gate and read-only objects, rather than recompiling their unchanged closures. No full manifest, runtime/adversarial suite, Aeneas, Rust, SBF or deployment gate was run for these local interfaces.

**Out of scope:** re-establishing any consumer (**VAULT-CONS next round, joint satisfier first**); C2-all callers in P1-ACC; STATE-RAW and VAULT-CONFIG consumers; clock and return-data contracts (**restrictive but consistent in the audit, not yet re-encoded**); deployment observations. H's explicit compiled outcome confirms the precautionary finding; it does not lift any suspension. The next deliverable requires the lead/owner to resolve the pure emitted height interpretation and then a joint real-shaped consumer-premise satisfier including source/copy links, before consumer proofs resume.

Status: target not yet established.

Round-3 landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version` at `66c570d4782` against `80bfb5ebc9dd94374ea96a27100d1c7fc2ff57c6` exited **0**. [LANDING.json](BORROW-FIX-ROUND3-20261118-evidence/LANDING.json) retains exact revisions, script hash, wall time and output: five of five exact committed Lean sources have clean X21 receipts; no unsound constructs, raised limits, oversized blobs or attribution. The only modified existing path is this requested append-only record. Subsequent changes only add this landing result and remove numbered-appendix trailing whitespace; no Lean or dependency source changed, so no compile was repeated. `git diff --check` is clean after the appendix formatting correction.

## Lead review of round 3: arithmetic repaired, stack height is a compiled STOP, and what follows for the architecture (soundness lead, session zk-a9, 18 November 2026)

Accepted. 5/5 clean in X21. Statements read by the lead: amountEffectAt, stackHeightAt, ReachedInvocation,
equal_arguments_outcomes3, rules_top_success_stop3, height_pure_link_stop3.
Established:
- amountEffectAt is installed as an occurrence-scoped re-encoding of SPL-LEGACY-EXEC21 (success and effect at one reached
  call, between its own pre and post). Two successful one-unit transfers with the SAME instruction and account infos
  and balances 3, 2, 1 satisfy it; the old poolArithmetic16 is refuted on the same situation.
- The audit's shape H is now COMPILED, not only read: rules_top_success_stop3 shows Rules10 at one nested Pool node
  together with one successful top-level processor call is contradictory. The precautionary suspension of STATE-RAW F7
  and of the VAULT-CONS non-Pool arithmetic is CONFIRMED (RawRules16 was read, not separately compiled).
- stackHeightAt is installed, and one tree with a successful outer call and a rejected nested child satisfies it.
The STOP, and the lead's reading of it. height_pure_link_stop3: if the observed height at two occurrences is tied to the
emitted runtime_stack_height_v1, the two heights are equal. The emitted function has no argument, so in one Lean
theorem it has one value. equal_arguments_outcomes3 is the same fact for invoke: one argument tuple has one outcome.
This is not special to stack height. It is the common root of all five audit shapes: the emission is a pure model of
ONE execution in ONE environment. Clock, stack height, borrows, CPI results and copies are all environment readings,
and one Lean theorem can hold only one interpretation of them. Every defect found since 17 November came from
instantiating that single interpretation at two executions.
Consequence for how the fund-safety results must be built (the lead's proposal; the owner is being told, see below):
- Layer 1, per execution. Theorems about the emitted handler for ONE execution of the Pool program (one top-level
  instruction, or one nested attempt), with the external contracts taken once, in that execution's environment.
  Their conclusion is a PHYSICAL statement about that execution's own pre and post (for example: this occurrence's
  amount effect; this nested attempt is rejected and changes nothing).
- Layer 2, sequences. Theorems over a list of occurrences whose premises are ONLY physical occurrence statements
  (the ...At contracts of rounds 1 and 3, threading, entry clauses) and which mention no emitted external function.
  Solvency, no-double-spend and configuration are Layer 2 statements.
- The join. That each real execution, in its own environment, is an instance of the emitted code is used once per
  execution to turn a Layer 1 conclusion into a Layer 2 premise. It cannot be one Lean term, because Lean has one
  interpretation of the externals. It is the adopted compiler / translation / runtime class applied per execution,
  and it must be WRITTEN as a named statement of the trust boundary, not left implicit. The Emitted...At links of
  rounds 2 and 3 are that join; they may be instantiated at ONE occurrence per theorem and never at two.
What this changes in the claim, plainly: a sequence result would no longer be a single Lean theorem from contract
hypotheses about the emitted code. It would be a Layer 2 theorem, a Layer 1 theorem, and the per-execution statement
joining them. The earlier single-theorem form was not stronger: its hypotheses were contradictory for real
sequences. The alternative is a translation in which the externals take an explicit environment argument, which
means a translator change, a re-extraction and a re-keying of every proof.
The lead proceeds with what both routes need: the Layer 2 form of VAULT-CONS, with its joint real-shaped satisfier
first. No suspension is lifted by this round.
Status: target not yet established.


## Round 4 — physical Layer 2 statement; STOP at unconditional satisfier

18 November 2026. **The requested deliverable is not complete.** A physical
Layer 2 statement and exhaustive old-premise census are written and compile
in X21. The necessary changing-transfer preflight is compiled. B's
**unconditional** real-shaped joint satisfier is not proved; C, D and the
final E list are not completed. No Layer 2 solvency theorem is claimed.
In particular, the requested result label “Layer 2 statement proved from
physical premises; Layer 1 and the join open” is **not earned by this round**.
No suspension is lifted. The lead's Layer 1 / Layer 2 / join arrangement
remains a **proposal to the owner**, not an adopted architecture.

Read the complete repository AGENTS, round 1–3 records and reviews, the class
audit's bundle-expansion section and VAULT-CONS census rows. Fetched and
merged origin/future-version FIRST: merge `544a8bb1b38202439ed34f27bd13dfc14d4bbfb3`
from lane head `ab6c4d36c3620499bd7660757feb6fddf200af1d`. Only new Lean/evidence
files were written; this record is the specifically requested append. No old
Lean source, Rust, emission, Aeneas or model source was edited. Sparse checkout
was not widened. No wallet/key operation occurred.

### A: exact proposed statement, before B and before proof

The statement/census source commit is `e45b8db9db7` and precedes the diagnostic
proof commit `aba02137bce`. Full exact sources, every binder, hashes and
file:line are in [STATEMENTS.md](BORROW-FIX-ROUND4-20261118-evidence/STATEMENTS.md).
The immutable old statements/definitions are reproduced with line numbers,
source hashes and revision in [SOURCE-INPUTS.md](BORROW-FIX-ROUND4-20261118-evidence/SOURCE-INPUTS.md).
The full statement is:

```lean
Layer2Statement4 :=
  ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState),
    initial.copied_data.deref.val.length = 165 →
    before key = initial → Transactions13 ts before after →
    List.Forall₂ (PhysicalTransaction4 pool token key) ts observations →
    ∃ aBase aEnd : Nat,
      vaultAmount1 (before key) = some aBase ∧
      vaultAmount1 (after key) = some aEnd ∧
      aBase + sequenceSum17 (deposits16 pool token key) observations ≤
        aEnd + sequenceSum17 (debits16 pool token key) observations
```

PhysicalTransaction4 and all five recursive physical predicates are defined
in full in the source appendix; the following census describes every clause.
This is a candidate antecedent awaiting the B/C tests, not a theorem being
credited on the strength of a declaration or an axioms print.

### A census (full)

The Layer 1 / Layer 2 / join arrangement is the lead's proposal to the owner,
not an adopted architecture. `AspisVaultPhysicalStatement4.lean` defines the
proposed Layer 2 statement; it does not prove it. The exact source and line
numbers are in STATEMENTS.md. This file precedes B and any proof of D.

### Before and after (security rule 3)

Before: `committed_sequence_solvency17 pool system token mint pda key initial
initialization canonical distinct ts observations source evidence before after
thread postInitialization`. The complete old binder and conclusion are in the
source appendix. `source` is universal CommittedTrace13 at every transaction;
`evidence` is positional TransactionEvidence16. Both carry emitted links.

After: `Layer2Statement4` quantifies pool/token/key, initial, ts, observations,
before/after, then requires initial data width 165, before(key)=initial,
Transactions13 threading, and positional PhysicalTransaction4. The latter
contains preprocessing's selected-data frame, exact ordered roots and receipt
lists, root success, physical endpoint linkage, direct-write frames, direct
nested rejection, occurrence-local decoded RawEffect3, and source scope. It
contains no emitted external function, no final balance, no root balance and
no transaction balance. Scope4's zero foreign raw debit is a local physical
custody exclusion obligation, NOT discharged by calling it a premise.

The carrier is UNCHANGED: emitted Pubkey/Instruction/AccountCopyV1 and the old
Execution21, Transaction21, ObservedTransaction13 and Observations1. Exact
physical observer vaultAmount1, contribution4, sequenceSum17, deposits16 and
debits16 are unchanged. The conclusion is literally the old existential
Some/Some endpoint inequality, factored as SolvencyConclusion4. The new domain
also permits failed transactions with empty effective flow (old solvency17
covered committed transactions only; failed_transaction_amount17 was separate).
Initial11/Canonical11 and System identities move to the one-execution source
obligations; their numerical consequence needed here is the physical initial
width. This is a DIFFERENT antecedent, not a premise-removal refinement of the
old emitted-code theorem. No implication between antecedents is claimed.

### Complete old top-level and bundle field census

P = PHYSICAL, L = EMITTED LINK, N = NOT NEEDED at Layer 2. A parameter is
identified separately from its Prop fields; no existence or success follows
from a parameter. Every L is removed from Layer2Statement4. No STOP at A needs
an emitted function to perform the sequence arithmetic.

| Old location / every binder or field | Class | Disposition / expanded content |
|---|---|---|
| solvency17 pool, system, token, mint, pda, key; initial; ts, observations; before, after | P (parameters) | pool/token/key and all physical carriers retained; system/mint/pda no longer needed by Layer 2 arithmetic |
| initialization : Initial11 | L | copied_owner=token is P; LEGACY_SPL_TOKEN_PROGRAM_ID success and parse success are L; parsed.mint=mint, parsed.authority=pda, Clean parsed are one-execution domain facts. Retain only derived physical width=165 at this layer |
| canonical : Canonical11 | L | exists pool,bump with emitted vault_authority_address program pool = ok(pda,bump); discharge in Layer 1 for signer-origin exclusion, no address function in Layer 2 |
| distinct : token != system | N | needed only to derive preprocessing/foreign frames from owners; selected physical frame supplied here |
| source : forall t in ts, CommittedTrace13 | split below | universal over actual transactions retained by positional physical evidence |
| evidence : Forall₂ TransactionEvidence16 ts observations | P wrapper; contents split below | keep positional matching; remove embedded source bundles |
| thread : Transactions13 ts before after | P | [] means before=after; cons means t.before=before and remaining thread from t.after |
| postInitialization : before key=initial | P | retained exactly |
| CommittedTrace13 committed=true | P | retained in committed branch; failed branch is separately explicit |
| CommittedTrace13 instructions=map fst roots | P | retained exactly |
| CommittedTrace13 Thread21 entry tentative | P | retained exactly; sequential physical state endpoints |
| CommittedTrace13 forall observed root, Root13 and RootSuccess | split | RootSuccess P retained; Root13 expanded below and removed |
| CommittedTrace13 preprocess13 | split | SDK System-id equation L; forall key entry.owner=before.owner and (entry.data=before.data or before.owner=system) P. Retain selected-data equality, derived in Layer 1 on Token-owned target |
| TransactionEvidence16 | P wrapper | Forall₂ (fun root rs => AmountEvidence16 ... root rs) exact roots rss; no additional hidden fields |
| AmountEvidence16.pool u,s,v,w | P parameters | supplied pre-dependent effects, NOT proof of physical provenance; removed at this layer |
| AmountEvidence16.pool arithmetic : PoolArithmetic16 | L | forall infos amountEffect3(unsignedExec16 u infos); forall infos,seeds amountEffect3(signedExec16 s infos seeds); Exec16 tests pure emitted invoke success independently of before. Replace by TokenEffects4's actual occurrence RawEffect3; this is amountEffectAt's physical consequent |
| AmountEvidence16.pool init : ExistingInit16 | L | universal InitAccount3 frame under Initial11/live/custody guards. Specialize actual call; its amount frame is covered by unchanged physical Token effect; source tag classification L |
| AmountEvidence16.pool spl : poolAmount12 | L | universally transferBytes4 for u/s under token/tag/live/custody guards, including error. Needed for Layer 1 custody/domain propagation; no custody-preservation goal in Layer 2 |
| AmountEvidence16.pool foreign : poolForeign12 | P | foreign u/s preserve owner/data under Token ownership; selected actual occurrence becomes Frames4 |
| AmountEvidence16.pool writeFrame : poolFrame12 | P | writePost changes no other key; actual writes excluding vault become Frames4 |
| AmountEvidence16.pool readonly : Readonly16 | P | not-writable key implies v(...,before,key)=before(key); actual verifier occurrence becomes frame |
| AmountEvidence16.pool builders : SystemBuilders12 | L | conjunction poolCreateAccount, poolTransfer, poolAllocate, poolAssign, poolCreateAccountWithSeed, poolAllocateWithSeed, poolAssignWithSeed, poolSystemTokenDistinct. All SDK builder/value contracts used once for source classification, no SDK call in Layer 2 |
| AmountEvidence16.pool eqRow, metas | L | poolPubkeyEq (opaque eq equals propositional equality); poolAccountMeta (opaque meta constructors' fields). Source/argument provenance, removed |
| AmountEvidence16.pool signedCopy, unsignedCopy | L | successful emitted signed/unsigned two-copy wrapper implies emitted invoke[_signed] success; removed, actual successful constructor supplies occurrence success |
| AmountEvidence16.pool accounts,data,out | P parameters | one-execution inputs/log; no physical assertion; not needed once physical tree and exact receipts supplied |
| AmountEvidence16.pool systemId | L | system_program.id=ok system; removed |
| AmountEvidence16.pool poolDistinct, systemDistinct | N | source classifier facts, not needed by physical arithmetic |
| AmountEvidence16.pool entryOwner | P | passed AccountInfo at selected index carries root.pre owner at its key. EntryData and EntryLamports are likewise one-entry physical facts, needed only in Layer 1 read/copy derivations; Layer 2 reads no AccountInfos or copies |
| AmountEvidence16.pool computed : ComputedRoot16 | L | terminal: RuntimeFaithful31 and run success. handler: kind != terminal, RuntimeFaithfulPool6, processTrace5 success and SourceLog. Full details below |
| AmountEvidence16.pool domain : PoolDomain16 | P | recursive actual fold predecessor NonNative3 when pool call targets token; specializations retained as TokenEffects4's per-call input domain |
| AmountEvidence16.pool resulting computedReceipts16 pool out | L | source .pool CallRecord instructions paired with [pool], others filtered out. Replace by exact physical scopedReceipts16 including full ancestry; one-execution source attribution still open |
| AmountEvidence16.nonPool writes,exec,validator | P parameters | generic relational writes and state-dependent exec, no emitted success test inherently; no function needed after per-occurrence physical projection |
| AmountEvidence16.nonPool complete : traceComplete6 | P | validator=observed and Raw6 writes exec validator; Raw6 atom writes; seq children valid + a.post=b.pre; true call exec ix b=some a + body valid + body.pre=b + body.post=a; false call effective post=b. Retain physical endpoints/frames/selected token effects, discard generic exec |
| AmountEvidence16.nonPool spl : amountEffect3 exec token | P | forall receipt,before,after,key, Token program + NonNative + exec success gives decoded RawEffect3; specialize own reached call, never pure SDK success/all-before |
| AmountEvidence16.nonPool domain : AmountDomain6 | P | recursive true Token calls' input NonNative3, false scopes suppressed; retained selected occurrence domain |
| AmountEvidence16.nonPool current, foreign | P | current!=token is physical executing-program classifier used to derive direct-write frame; Layer 1 duty |
| AmountEvidence16.nonPool rules : RawRules16 | split below | expanded instead of treating bundle name as discharge |
| AmountEvidence16.nonPool scopedReceipts16 token [] root | P | actual effective Token scopes once; foreign successful scopes expand bodies, failed scopes empty; retained exactly for both new root cases |

#### Root13 (all constructor alternatives, not simultaneous assumptions)

| Constructor / every field | Class | Disposition |
|---|---|---|
| terminal eqRow, clone, metas | L | opaque equality, AccountInfo clone, AccountMeta construction semantics; one-execution source facts |
| terminal createExecute,unsigned,signed,invoke,verifier,execute,writePost | P parameters | mathematical interpretations, not assertions of correct runtime implementation; no supplied effect functions at Layer 2 |
| terminal createBoundary | L | emitted invoke_signed_copy_v1 equals supplied createExecute; remove |
| terminal createVisible | L | old universal copyOneState at every before; replace one-execution copyOneStateAt ONLY where source proof uses returned image; no copy used at Layer 2 |
| terminal createMeta,allocateMeta,assignMeta,transferMeta | L | writable meta projections of actual SDK seeded/System builders; remove |
| terminal unsignedFrame,signedFrame | L | opaque invoke/invoke_signed success guards a non-writable-key frame; remove source guard and retain only actual physical frame |
| terminal createFrame | P | supplied createExecute success guards a non-writable-key frame (no emitted function in this definition); specialize actual occurrence, retain physical frame |
| terminal verifierBoundary | L | emitted invoke_for_return_data equals supplied invoke, return-data history contract; remove |
| terminal verifierFrame | P | post-state frame on accounts not writable; specialize physical frame |
| terminal boundary | L | emitted signed two-copy wrapper equals execute; remove |
| terminal frame | P | unrelated/unwritable pool signed invocation frame, specialize actual physical frame |
| terminal systemRow,tokenRow | L | poolSystem contains SDK System-id, emitted System-builder equations and invoke success guards; poolTokenTransferChecked contains Token-id/parser/clean-domain and invoke-success guards. Physical systemFields5/transferBytes4 consequences are specialized once and retained only as frames/domain |
| terminal copySuccess | L | emitted signed two-copy success -> emitted invoke_signed success; remove |
| terminal writeBoundary | L | emitted successful write at bounds gives raw byte splice + unrelated frame. Layer 2 retains physical selected frame, needs no opaque write call |
| terminal borrow | L | old global key-indexed poolTryBorrowDataBytes(root.pre). Replace in ONE execution by PoolBorrowCarried + EntryData + actual successful reads/provenance, never repeated across sequence |
| terminal accounts,data,slot,rent,runtime,after,out,system | P parameters | source environment carriers; not retained as sequence hypotheses |
| terminal systemId,tokenId | L | emitted constants' successful identities; remove |
| terminal entryOwner | P | selected entry owner, as above; EntryData/EntryLamports are source-only physical entry links |
| terminal poolDistinct,systemDistinct | N | Layer 1 source discriminator facts |
| terminal runtimeFaithful31,h | L | root success + run success imply final fold endpoint; source equation h is exact successful run. Derive physical reached nodes/endpoint/threading for ONE execution |
| handler u,s,v,w | P parameters | remove supplied interpretations from Layer 2 |
| handler spl | L | poolAmount12 guards contain Initial11 source identity/parser facts; only actual byte/domain consequence retained |
| handler foreign,writeFrame | P | poolForeign12 and poolFrame12 physical projections, as above |
| handler builders,eqRow,systemId | L | eight builder conjuncts, equality and System-id source rows, as above |
| handler system,accounts,data,kind,out | P parameters | one-execution carriers/classifier; no success follows from names |
| handler poolDistinct,systemDistinct,otherHandlers | N | one-execution routing (kind!=terminal) |
| handler entryOwner | P | selected entry owner, source-only at this layer |
| handler runtimeFaithfulPool6,computed,source | L | processTrace5 source success plus endpoint runtime row; SourceLog alternatives initialize/checkpoint/deposit carry their exact computed run equations (terminal alternative excluded by otherHandlers). Physical output must be derived once |
| nonPool program,different | P | physical current-program input and program!=Pool domain; root may contain nested Pool attempts |
| nonPool spl : custodySplit11 | L | Initial11 guarded per-event Token packing/live/freeze-or-owner-signer alternative; use locally to derive physical scope/domain |
| nonPool runtime : custodySplit11 | L | canonical guarded foreign owner/data frame and pda signer -> Pool ancestor; local provenance duty |
| nonPool origins : nonPoolOrigins11 | L | canonical + nonPool root + actual PDA signer -> exists origin with global nested height equations, processTrace5 answer/log equation and nonempty log; remove global heights; direct Nested4 physical rejection instead |
| nonPool ordinary | P | forall event ordinaryVaultAuthority=true (non-multisig branch), local custody scope |
| nonPool thread : Thread11 | P | [] before=after; cons physical before=event.before and rest threads event.after to final; physical events/root endpoint linkage retained by actual tree |

#### RawRules16 and its contained contracts

| Branch / every conjunct | Class | Expanded content / replacement |
|---|---|---|
| atom rawForeignWrite16 current token b a | P | forall key, before.owner=token and current!=token -> after.data=before.data; Frames4 |
| atom owner-change clause | P | changed owner -> exists writable, RuntimeOwnerChange8 current oldOwner writable oldData; requires owning program/writable/empty-data condition, used for Layer 1 custody only |
| seq | P | both children's rules; explicit Endpoints4 additionally retains Raw6 threading |
| call ordinary | P | successful Token call -> OrdinaryAuthority16 token pda b, i.e. PDA account not Token-owned or length!=355 |
| call TokenCustody16 / rawCustody16 | L | canonical + Initial11 + success + live/custody/ordinary -> PackedEffect11 and live OR PDA signer. PackedEffect11 keeps owner and symbolic 64-byte head, 8-byte old/new amounts, 36-byte delegate, state byte, 56-byte tail. Local custody/width projection |
| call TokenAuthority16 / rawAuthority16 | L | canonical + Initial11 + successful Token + custody/ordinary/NonNative + decoded positive raw debit -> PDA signer. Combined with origin/nested rejection, creates Scope4's zero foreign raw debit |
| call rawOrigin16 | P | PDA signer -> Pool in ALL ancestors, including forwarded privilege; no global external function |
| call nested witness | L | ix.program_id=pool -> exists height,top, runtime_stack_height_v1=ok height AND TRANSACTION_LEVEL_STACK_HEIGHT=ok top AND height!=top AND RuntimePoolNestedOutcome15. Last contract says matching non-top source log cannot be successful, uses processTrace5 and process_instruction equality. Replace whole link by direct physical nested call flag=false (Nested4), no global height at all |
| call bodyRules | P | surviving non-Token/non-Pool scopes recurse with actual ancestry appended; retained physical recursion |

### New hypotheses, individually

All plain carrier binders are mathematical parameters, not trusted facts.

| Premise | Class | Named source / why needed |
|---|---|---|
| initial width=165 | P | old post-initialization legacy domain; gives genuine Some base, never deletion-as-zero |
| postInitialization | P | old exact physical initial image |
| Transactions13 | P | old consecutive physical transaction threading |
| positional Forall₂ | P | same number/order of physical transactions and effective receipt lists |
| preprocessing selected-data equality | P | selected Token account frame from old preprocess13; fees/nonce handled once in Layer 1 |
| committed branch roots equality, Thread21, RootSuccess | P | old actual-root/ordered endpoint package |
| committed receipt equality | P | complete physical Token scopes once, exact ancestry and positional observations |
| Endpoints4 | P | every sequence adjacency and expanded successful call body endpoint; no emitted function |
| Frames4 | P | direct selected data frame at actual surviving atoms, independent of claimed balances |
| Nested4 | P | actual nested Pool attempts rejected; failed scope effective rollback remains Execution21's definition |
| TokenEffects4 | P | actual call's NonNative input, surviving post width, decoder result and RawEffect3; not any aggregate accounting equation |
| Scope4 | P | source-allowed Pool op classification; zero foreign raw debit from local custody/signer-origin exclusion. Proving this from emitted code is explicitly OPEN |
| failed branch rss=[] | P | effective transaction flow empty; Transaction21.after selects before for failure; physical runtime realization still Layer 1/join duty |

No EntryData/EntryLamports or ...At copy is needed in the sequence statement:
there are no carried reads or copied-value consumers in its arithmetic. Their
one-entry derivation belongs to Layer 1; importing a type does not discharge it.

### Planned Layer 1 obligations (not proofs, not adopted joins)

For ONE execution only, with its own SDK/borrow/copy/height interpretation:

1. Emitted handler success, exact instrumentation success, source/root identity,
   carried borrow + EntryData/EntryLamports and selected-copy ...At contracts,
   actual inputs/metas/seeds and runtime endpoint contract imply that execution's
   Endpoints4, Frames4, complete physical receipt list and source Scope4 Pool
   classification. `computed_source16`, terminal_shape16/deposit_shape16 and
   source write-exclusion lemmas provide pieces; old pool_root_accounting16 is
   suspended and is NOT a discharge. RuntimeFaithful31/Pool6 are endpoint
   hypotheses, not proofs of them. The ...At migration remains open.
2. For this one reached successful Token call with ix.program_id=token,
   NonNative3 token (b key), SPL-LEGACY-EXEC21 at this call and exact physical
   pre/post linkage imply exists op, instructionOp3(ix,ancestors)=some op and
   RawEffect3 op key (b key) (a key), with surviving post width165. The physical
   consequent is amountEffectAt; no emitted SPL implementation proof is
   present. `effect_ledger3`, `pool_ledger16`, `unsigned_ledger16` consume it;
   they do not discharge the SDK contract.
3. For this single foreign Token occurrence, Initial11/canonical/clean custody,
   ordinary authority, rawAuthority16, rawOrigin16 and actual nested rejection
   imply (movement3 key op).2=0. The pointwise authority/origin logic inside
   nonPool_accounting16 is reusable; that whole theorem is suspended because
   RawRules16 stores a global-height link. No existing theorem discharges the
   new physical statement outright.
4. For this ONE nested Pool attempt at observed depth!=top, its local height
   interpretation and pinned process_instruction gate imply success=false and
   effective post=pre. nested_not_success15/nested_no_success_log15 and
   nested_effective_identity15 give conditional one-snapshot pieces; the
   source/environment and runtime outcome link remains open. Do not link a
   second occurrence to that same pure emitted height function.
5. For this ONE transaction, actual preprocessing on a Token-owned selected
   account implies entry.data=before.data; its successful ordered root list is
   complete and threaded, or failure selects before and yields empty effective
   receipts. preprocessing_amount16/preprocessing_split13 provide conditional
   projections; failed_transaction_amount17 gives the separate conditional
   rollback amount fact. None proves the per-execution runtime join.

These obligations are intentionally not described as existing whole-refinement
proofs. A final complete E obligation list is withheld if B stops this round.


### B: exact STOP and its limits

B's required fixture includes a deposit and a withdrawal, with a changed
physical vault amount at each, and the actual encoded Token transfer effect.
Even ONE such physical transfer implies:

```lean
∃ x y : solana_pubkey.Pubkey, x ≠ y
```

`AspisVaultPhysicalPreflight4.lean:22`,
`changing_transfer_requires_distinct4`, proves in full:

```lean
∀ (src dst key : solana_pubkey.Pubkey) (n : Nat)
  (before after : account_write.AccountCopyV1),
  RawEffect3 (.transfer src dst n) key before after →
  vaultAmount1 after ≠ vaultAmount1 before → src ≠ dst
```

The proof **applies** old `zero_movement_observation4`; self-transfer's zero
movement preserves the observation. It introduces no fresh arithmetic
assumption. `ChangingTransfer4` (:15) existentially quantifies all these
values and conjoins raw effect and changed observation.
`changing_witness_requires_two_keys4` (:34) proves
`ChangingTransfer4 → ∃ x y : Pubkey, x ≠ y`.
`singleton_carrier_stop4` (:42) proves
`(∀ x y : Pubkey, x=y) → ¬ChangingTransfer4`.

The **interface finding, by source inspection**, is that current X21 declares
`axiom solana_pubkey.Pubkey : Type` (AspisShared/TypesExternal.lean:27).
`new_from_array`, `from_str_const`, `to_bytes` are opaque functions; their
success/inverse laws are not definitional. The existing
`AspisContracts.SdkTypeModels.poolPubkeyBytes` is a **contract hypothesis**:
its second conjunct says every byte array has a successful construction and
round-trip observation. It is not a proved representation of the key type.
`poolPubkeyEq` only relates the opaque equality function to logical equality;
it would not establish two distinct values even if supplied. No source in
the retained physical statement proves Pubkey has at least two elements.
The bare relevant declarations admit a singleton interpretation. A real
32-byte Pubkey carrier has many distinct values, but that property has not
been supplied as a theorem in this opaque interface.

This is **not** an unconditional proof of `¬ChangingTransfer4` for the actual
opaque type. The compiled singleton result is conditional and is classified
as a diagnostic only. It identifies the exact missing representational fact;
no claim is made that Solana keys, transfers or conservation are false.
The earlier round-3 fixture explicitly assumed `src ≠ dst`; importing or
applying it would keep that hypothesis. This round explicitly forbids that
relative satisfier. Removing opaque external functions from the premises
does not, by itself, make an opaque TYPE constructively rich enough for an
unconditional concrete witness. I have not introduced a cardinality axiom,
assumed a successful key constructor, or relabelled symbolic distinct-key
parameters as an unconditional concrete execution.

STOP at B: no joint conjunction for the initialization/deposit/transfer/
withdrawal/foreign-nested/failed sequence is established. The minimal
changing-transfer subcase already needs a key-cardinality fact beyond the
permitted premise-free interface. The problem is not an emitted function
that the sequence induction needs (none is retained); it is the concrete
satisfier carrier. Resolving it requires a proved concrete physical key
representation/transport, or explicitly allowing the existing key-value
contract/physical key distinction in the satisfier. Neither change is made
silently here. The latter would fail this round's unconditional requirement;
the former changes the carrier and needs an explicit before/after interface.

**Hypotheses of the diagnostics:** src/dst/key/n/before/after are arbitrary
mathematical parameters; raw and changed are the tested necessary physical
fixture subcase, not positive sequence premises. witness is that existential
subcase. singleton is the countermodel's explicit equality property, never
an assertion about the real Pubkey type. No PlatformWord64, SDK success,
borrow/copy/link/height/Clock/process_instruction hypothesis is used.

### C, D, E: withheld behind B

No single-premise conclusion violators were compiled, including the requested
excess-withdrawal, foreign-debit and successful-nested-Pool cases. No proof of
Layer2Statement4 was attempted. No computed solvency conclusion for the
required joint sequence exists. These are uncompleted requirements, not
vacuous passes or claims that the omitted premises lack teeth.

The planned one-execution obligations and the existing local pieces are
listed above. No Layer 1 proof or join is proved; no suspended round-16 theorem
is counted as discharging a new obligation. In particular, the full E
one-execution implication list and discharge audit are not claimed complete.
The physical lemmas pool_ledger16/unsigned_ledger16, movement_accounting4,
effect_ledger3 and telescope17 were inspected for future application; only
zero_movement_observation4 was applied in this round's proof. No unchanged
module was recompiled.

### Validation and resources

[COMPILES.json](BORROW-FIX-ROUND4-20261118-evidence/COMPILES.json) retains both
attempts: exact argv, git revision, source SHA256, full LEAN_PATH, exit, wall,
RSS, swap, cgroup limits/peak/events, admission and all #print axioms output.
[collect.py](BORROW-FIX-ROUND4-20261118-evidence/collect.py) is the collection
script. Both first attempts passed; no compile was repeated.

| Target | Receipt | Revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---|---:|---:|---:|---:|
| AspisVaultPhysicalStatement4 | W/receipts/BFIX4-statement-01 | e45b8db9db7 | 0 | 3.42 s | 4,650,024 | 0 |
| AspisVaultPhysicalPreflight4 | W/receipts/BFIX4-preflight-01 | aba02137bce | 0 | 2.57 s | 4,655,368 | 0 |

Each launch checked W/p0/HOLD absent immediately before the unchanged runner:
`FV_CAP_G=8 bash $W/fv_slot.sh BFIX4-... 300 bash $W/p0/bfix/scripts/run.sh MODULE`.
Lean 4.36.0-rc2: `-j1 -M7000 -DElab.async=false`; memory.high 6 GiB,
memory.max 8 GiB, memory.swap.max 0. One lane scope at a time. Writes under
W/p0/bfix only, apart from fv_slot's required receipt infrastructure. No
missing object was encountered, no object rebuilt, no cache copied and no
reference link changed. Runner and existing 62 reference links reused from
round 1. Own objs-x21 is first; then state-rekey/rekey/vault/vcons/sraw X21
read-only overlays and committed X21 joint path (SHA256
f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d).

Installed pin 25693841f3e Pool Funs/Types hashes were checked again:
610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc /
1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8.
Host lane footprint 2.0 MiB; host free 193 GiB at check. Mac df was checked
before each commit, 164 GiB free, above the 5 GiB STOP threshold. No full
manifest/runtime/Aeneas/Rust/SBF/deployment job was run. No limits were raised.

[AXIOMS.md](BORROW-FIX-ROUND4-20261118-evidence/AXIOMS.md) lists all external
constants. Layer2Statement4's executed audit contains only propext,
Classical.choice, Quot.sound and emitted TYPE constants Pubkey (SdkTypeModels),
Rc/RefCell (S2TrustedSdkBorrow). This is the **statement's** audit, not a final
theorem audit. All three diagnostic proofs have only the three logical axioms
plus Pubkey. No emitted opaque FUNCTION, new axiom, sorryAx or reduction
shortcut appears. There is no final solvency theorem for which to claim D's
required audit.

**Out of scope:** Layer 1 proofs; the per-execution join statement (the lead
is taking the proposal to the owner); STATE-RAW, VAULT-CONFIG, P1-ACC consumers;
deployment observations. No suspension is lifted. Next concrete deliverable:
resolve the concrete physical key-carrier witness interface, then the complete
unconditional B conjunction, C teeth, D physical induction and final E audit,
in that order. The release target is unchanged.

Status: target not yet established.


Round-4 landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`
at `f088d20e687` exited **0** in 0.74 s.
[LANDING.json](BORROW-FIX-ROUND4-20261118-evidence/LANDING.json) retains exact
revisions, script SHA256 and output. Two of two committed Lean sources have
exact-source clean X21 receipts. No unsound constructs, raised limits,
oversized blobs, attribution or successful incomplete-proof entries were
found. The sole modified pre-round file is this explicitly requested append.
The successful statement compile is NOT counted as a solvency theorem.
Subsequent changes add only this landing receipt/record; no Lean or dependency
source changed, so no compile or landing review was repeated.

## Owner decision and lead review of round 4 (soundness lead, session zk-a9, 18 November 2026)

OWNER DECISION. The Layer 1 / Layer 2 / join arrangement is no longer a proposal. On 18 November 2026 the owner chose
"option 1" (OWNER-DECISIONS-20261118.md item 8, future-version 1ca5f71a792): per-execution theorems about the emitted
code, sequence theorems over physical facts, and a written per-execution join in the adopted compiler, translation
and runtime class; the translation is not changed. The single-theorem form of the sequence results is withdrawn.
Round 4 was written before the decision and rightly calls the arrangement a proposal; later rounds cite item 8.
The join statement is being drafted by the lead and reviewed by the landing lead; it is not yet a record.

Round 4: accepted as a partial result with a STOP at (B). Two modules clean in X21.
- Done: the physical Layer 2 statement Layer2Statement4 (same conclusion as committed_sequence_solvency17: genuine
  some-amount endpoints and the inequality), with premises Transactions13 threading and a per-transaction
  PhysicalTransaction4, and the census of every old premise. The statement compiles with no emitted opaque
  FUNCTION among its axioms.
- The STOP: the lead's brief required an UNCONDITIONAL joint satisfier. A changing transfer needs two distinct
  account keys, and the emitted Pubkey type is opaque, so no two keys can be proved distinct without a hypothesis.
  The worker compiled that preflight and stopped rather than add the hypothesis. (C), (D) and (E) are not done.
  No Layer 2 solvency theorem is claimed.
Lead ruling for round 5. The satisfier may assume that the finitely many keys it names are pairwise distinct, and
nothing else. That is a statement about the carrier, not about any execution; it is to be listed as a
satisfier-only assumption. It does not weaken the check that mattered: no emitted function may appear in a premise.
Lead correction of the brief, from the join statement review (landing lead, checked by the lead against the Solana
SDK documentation of invoke: if the callee returns an error the transaction immediately fails and control does not
return to the caller): a successful outer call containing a rejected nested child is not the shape of a real
execution. Round 3's top_nested_satisfier3 stays valid as a model object but is not a real-shaped satisfier. In
round 5 the real-shaped sequence has a transaction that FAILS AS A WHOLE (for instance because a nested Pool attempt
is rejected) and changes nothing; it has no successful transaction with a failed call inside.
No suspension is lifted.
Status: target not yet established.

## Round 5 — compiled STOP: failed-transaction rollback premise missing

18 November 2026. **The requested B–E deliverable is not complete.**
`Layer2Statement4` is false as written. This round compiles an instance of
**every premise together with the negation of its conclusion**, and applies
that instance to refute the unchanged statement. This is a Layer 2 interface
diagnostic, not an observation about execution of the pinned program.
The required success label is not earned. No suspension is lifted.

The arrangement is **ADOPTED**, per [OWNER-DECISIONS-20261118 item 8](../OWNER-DECISIONS-20261118.md#8-form-of-the-sequence-level-fund-safety-claim-option-1-the-layered-form-owner-18-november-about-1610-utc).
Read the complete repository AGENTS, round-4 record, both round-4 Lean files,
round-4 census, the round-3 lead review and the binding owner decision/lead
review at the end of round 4. Fetched and merged origin/future-version FIRST,
merge `8090fdb80f53879e1098a061827f1e37552af58b`. Mac free space was 164 GiB
before that merge commit and before each later commit. Sparse checkout was
not widened. Existing Lean, emission, Rust, Aeneas and model files were not
changed. This record is the specifically requested append-only exception.
No wallet or key operation occurred.

### Exact finding and correction of the round-4 census

Round 4's census says “Transaction21.after selects before for failure”. That
sentence is **incorrect**, both in the record and in its immutable CENSUS.md.
The actual definition (`AspisTransactionRealisation21.lean:64`) is:

```lean
def Transaction21.after (t : Transaction21) : PhysicalAccountState :=
  if t.committed then t.tentative else t.rolledBack
```

`rolledBack` is an independent physical-state field. The failed branch of
`PhysicalTransaction4` only requires `rss = []`. Its entry frame constrains
`entry`, not `rolledBack`. `Transactions13` threads the actual `after`, so it
does not fill the gap. Nested invocation rollback in `Execution21.post` is a
different definition and cannot supply transaction rollback.

The compiled counterexample has one failed transaction with no instructions,
pre/entry/tentative amounts all 1, rollback amount 0, and empty effective
receipts. Every account image is explicitly constructed with width 165.
All four top-level premises hold, including physical threading and positional
evidence, but the conclusion is `1 + 0 ≤ 0 + 0`. The universal statement
covers this object: there is no failed-root-shape or rollback constraint
excluding it. It is deliberately not claimed to be a real validator execution
or B's requested joint real-shaped satisfier. It tests the quantified domain
of the retained statement, as AGENTS section 3 requires.

### Full statements and hypotheses

[STATEMENTS.md](BORROW-FIX-ROUND5-20261118-evidence/STATEMENTS.md) contains the
complete new source, every definition/binder, file:line and source SHA256.
[SOURCE-INPUTS.md](BORROW-FIX-ROUND5-20261118-evidence/SOURCE-INPUTS.md) retains
the complete immutable Layer2Statement4 and its physical definitions, transaction
carrier/after, threading, RuntimeAtomic6 and the old failed-transaction theorem.
No hidden structure or contract supplies the result.

The new statements, with all binders, are:

```lean
amount5 (token : solana_pubkey.Pubkey) (n : U8) :
  vaultAmount1 (account5 token n) = some n.val

failed_rollback_counterexample5 (pool token key : solana_pubkey.Pubkey) :
  let initial := account5 token 1#u8
  let before := state5 token 1#u8
  let after := state5 token 0#u8
  let ts := [failed5 token]
  let observations : Observations1 := [[]]
  initial.copied_data.deref.val.length = 165 ∧
  before key = initial ∧ Transactions13 ts before after ∧
  List.Forall₂ (PhysicalTransaction4 pool token key) ts observations ∧
  ¬ SolvencyConclusion4 pool token key observations before after

layer2_statement_false5 (pool token key : solana_pubkey.Pubkey) :
  ¬ Layer2Statement4
```

These live in `AspisRefine.BorrowFix5` in
`AspisVaultPhysicalRollbackStop5.lean:27`, `:34` and `:59` respectively.
`amount5` **applies** `token_byte_amount3`; the counterexample applies that
same physical byte lemma for the initial width and `amount5` for both amount
observations. The statement refutation **applies** the counterexample. No
source theorem with emitted-function hypotheses is repackaged as physical.

| Every binder/hypothesis | Class | Meaning / justification |
|---|---|---|
| pool, token, key | P parameters | arbitrary emitted TYPE values, no identity, distinction or successful constructor assumed |
| n in amount5 | P parameter | arbitrary U8; token_byte_amount3 handles its representation |
| initial/before/after/ts/observations | definitions | explicit physical objects, not existence or behaviour hypotheses |
| width, initial equality, threading, positional physical evidence | P proved outputs | exactly the four Layer2Statement4 antecedents; none is assumed by the diagnostic |
| ha, hb, inequality inside negation proof | reductio only | existential conclusion being refuted, not execution premises |
| claimed inside layer2_statement_false5 | reductio only | the entire statement being refuted, not a retained trust assumption |
| pairwise distinction of finitely named keys | satisfier-only permission, UNUSED | ruling accepted; this diagnostic needs no distinction at all |

There is no PlatformWord64, source success, emitted function, arithmetic
effect, SDK/borrow/copy/height contract or new behavioural hypothesis.
The classification of all original physical premises remains round 4's
census, with the failed-branch description corrected above. In this failed
instance none of the committed-branch roots, frame, endpoint, nested,
TokenEffects or Scope obligations is activated.

### Before/after audit and precise STOP

Before and after this round, the complete retained target remains:

```lean
∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  (ts : List ObservedTransaction13) (observations : Observations1)
  (before after : PhysicalAccountState),
  initial.copied_data.deref.val.length = 165 →
  before key = initial → Transactions13 ts before after →
  List.Forall₂ (PhysicalTransaction4 pool token key) ts observations →
  ∃ aBase aEnd : Nat,
    vaultAmount1 (before key) = some aBase ∧
    vaultAmount1 (after key) = some aEnd ∧
    aBase + sequenceSum17 (deposits16 pool token key) observations ≤
      aEnd + sequenceSum17 (debits16 pool token key) observations
```

No quantifier, carrier, observer, sum, conclusion or premise was changed.
No replacement statement is installed and no premise-removal claim is made.
Instead the diagnostic establishes its negation for arbitrary named keys.

**STOP at D's failed-transaction step:** no available premise implies a
physical frame from `t.before key` to `t.rolledBack key`. The exact missing
physical fact sufficient for this step is:

```lean
t.committed = false →
  (t.rolledBack key).copied_data = (t.before key).copied_data
```

This is a selected-account byte frame, not an assumed solvency equation.
A prospective revised failed branch would read, in full,
`rss = [] ∧ (t.1.rolledBack key).copied_data = (t.1.before key).copied_data`,
under the existing `if ... then ... else ...`. This would strengthen only the
failed-transaction antecedent, preserving all quantifiers, carriers and the
conclusion. It is a proposed repair, **not adopted or proved here**. The brief
requires stopping on a false stated obligation and permits a statement change
only if B shows one necessary; this diagnostic does not silently reinterpret
that permission as a successful completion of B.

Old `failed_transaction_amount17` is not applicable without its explicit
`AspisContracts.RuntimeAtomic6 t` hypothesis. Its full definition is
`t.committed = false → t.after = t.before`; it is stronger than the selected
byte frame and was not among Layer2Statement4's premises. The one-execution
runtime rollback/selected-vault frame must be produced at Layer 1/join before
it can be supplied physically at Layer 2. It is not proved by the emitted
Pool error result alone, and no such rejection fact is imported here.

### B, C and E status

B's complete initialization/deposit/changing-transfer/withdrawal/whole-failed-
transaction/untouched-foreign conjunction is **not established**. No computed
conclusion from a proved D exists. The pairwise-key ruling removes round 4's
carrier obstruction, but cannot repair this independent false universal
statement. No successful outer transaction containing a failed callee is
constructed or credited as real-shaped.

C's per-premise teeth, including the excess-withdrawal, foreign-debit and
successful nested-Pool fixtures, are **not completed**. The new diagnostic is
stronger in a different direction: it violates the conclusion while violating
**none** of the premises. It is not misreported as one of those teeth tests.

E's full per-handler one-execution statements/discharge/external list is
**not completed** after the mandatory false-obligation STOP. No existing
single-execution theorem is claimed to discharge the missing rollback frame.
The accepted-direction Layer 1 obligation remains: **a successful Pool
execution observed the transaction-level stack height**. It is an obligation
for one execution in its own environment, not an emitted rejection fact and
not a sequence premise. No Layer 1 proof is attempted this round.

**Out of scope:** Layer 1 proofs; the join statement; STATE-RAW, VAULT-CONFIG
and P1-ACC consumers; deployment observations. Layer 1 and the join remain
open, and all prior suspensions remain in force. Next concrete deliverable:
repair the failed-transaction physical interface explicitly, then finish the
real-shaped B conjunction, C teeth, physical D induction and full E audit.

### Validation and resources

[COMPILES.json](BORROW-FIX-ROUND5-20261118-evidence/COMPILES.json) retains exact
commands, complete LEAN_PATH, source hashes, git revisions, stdout/stderr,
exit/wall/RSS/swap, cgroup limits/peak/events and admission receipts.
[collect.py](BORROW-FIX-ROUND5-20261118-evidence/collect.py) produced the bundle.

| Target | Receipt | Git revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---|---:|---:|---:|---:|
| AspisVaultPhysicalRollbackStop5 | W/receipts/BFIX5-rollback-01 | e12677be294d4fe26aa26a435b924ca18a8b926e | 1 | 2.87 s | 4,654,364 | 0 |
| AspisVaultPhysicalRollbackStop5 | W/receipts/BFIX5-rollback-02 | 4f1f1e0df84098e3ffe30abe55126ce2d6b7962e | 0 | 2.13 s | 4,663,620 | 0 |

Attempt 01 failed solely because `simp` had closed the empty-Slice bound goal
before a following `scalar_tac` (“No goals to be solved”). That trailing
tactic was removed; the theorem proof was not weakened. Attempt 02 compiled
the changed committed source. No unchanged compile was rerun. Source hashes
and the exact failed diagnostic are retained in the receipts and git history.

Both launches checked W/p0/HOLD absent immediately before
`FV_CAP_G=8 bash $W/fv_slot.sh BFIX5-rollback-NN 300 bash $W/p0/bfix/scripts/run.sh AspisVaultPhysicalRollbackStop5`.
The unchanged runner uses `-j1 -M7000 -DElab.async=false`, 6 GiB memory.high,
8 GiB memory.max and zero swap. Own `objs-x21` is first, then the existing
read-only state-rekey/rekey/vault/vcons/sraw overlays and committed X21 joint
path. Pin `25693841f3e` Pool Funs/Types hashes were rechecked as
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` /
`1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.
All unchanged dependency receipts, runner and reference links were reused.
No missing object, dependency rebuild, copied cache, concurrent lane scope,
large arithmetic gate, full replay or limit increase occurred. Host writes
were confined to W/p0/bfix apart from the required fv_slot receipts. Lane
footprint 2.1 MiB, host free 191 GiB. Mac df checks remained above 5 GiB.

[AXIOMS.md](BORROW-FIX-ROUND5-20261118-evidence/AXIOMS.md) lists the executed
proof audits: propext, Classical.choice, Quot.sound and only emitted TYPE
constants Pubkey (SdkTypeModels), Rc/RefCell (S2TrustedSdkBorrow). No emitted
opaque FUNCTION, new axiom, sorryAx or reduction shortcut appears. These are
counterexample/refutation audits, not the requested positive theorem audit.

Status: target not yet established.

Round-5 landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`
at `b56f4f4b2774f827d6c732a6b698f3c7cd12532b` against
`a03e93b95807ffa89e44152cd851bd587ef76d8a` exited **0** in 0.64 s.
[LANDING.json](BORROW-FIX-ROUND5-20261118-evidence/LANDING.json) retains exact
revisions, script SHA256 and stdout/stderr. One of one new committed Lean
sources has an exact-source clean X21 receipt. No unsound construct, raised
limit, oversized blob, attribution or successful incomplete-proof entry was
found. The only changed pre-round file is this requested append. Subsequent
changes add only this review receipt/record; no Lean or dependency changed,
so no compile or landing review is repeated. This successful landing check
does not turn the false Layer2Statement4 into a proved solvency theorem.

## Lead review of round 5: the statement was false, found by the satisfier-first order (soundness lead, session zk-a9, 18 November 2026)

Accepted as a compiled STOP. One module clean in X21 (AspisVaultPhysicalRollbackStop5.lean).
Finding: Layer2Statement4 is false as written. A failed transaction's after-state is its rolledBack field, an
independent state; nothing in the round-4 premises ties rolledBack to the state before the transaction. One failed
transaction with before-amount 1 and rolledBack-amount 0 satisfies every premise and makes the conclusion 1 <= 0.
Round 4's census said the after-state of a failed transaction "selects before"; that sentence was wrong and is
corrected in the round-5 record.
What is missing is the adopted row RuntimeAtomic6 (OWNER-DECISIONS-20261118.md item 3: a failed transaction changes
no account), as a PHYSICAL premise on each failed transaction: its rolledBack state equals its before state. It was
a premise of the old theorems and was lost in the restatement. No theorem had been proved from the false
statement; this is the reason the satisfier comes first.
Also adopted since round 4: RuntimeErrorAborts (OWNER-DECISIONS-20261118.md item 9, future-version a03e93b9580): when
a called program fails, the whole transaction fails and the caller does not continue. A real committed transaction
therefore contains no failed call inside a successful one.
Lead ruling for round 6, to stop losing rounds to single missing premises: where the statement lacks a premise
that is a physical statement backed by an ADOPTED row, add it, record the before/after with the row quoted, and
CONTINUE. STOP only where the needed fact is not backed by an adopted row, or would bring an emitted function into
a premise, or where a premise cannot be met by the real-shaped sequence.
No suspension is lifted. Status: target not yet established.


## Round 6 — corrected rollback; compiled carrier STOP at the real-shaped satisfier

| Every added/corrected physical premise | Before → after; authority |
|---|---|
| Failed selected-vault data frame (P) | Round 4 had only rss=[]; 9327060cddb added the WRONG rolledBack=before. The new PhysicalTransaction requires only failed ⇒ (rolledBack key).copied_data=(before key).copied_data. Justification: “the rollback relation of the old theorems (TransactionRealisation21's rollback component) projected on the selected account; consequence of the corrected atomicity row the lead is putting to the owner (a failed transaction changes no account except the fee payer's lamports and a durable nonce account, both System-owned)”. During this round, that correction was ADOPTED as OWNER-DECISIONS-20261118 item 10 and merged at 6f5b09eaf908b31079117ca987d6953276b6ddb7. Its exact owner text is quoted below. |
| Committed call-success flags (P) | Round 4 did not constrain success flags throughout committed trees. New: committed ⇒ every instruction satisfies AllCallsSucceeded, recursively through atom/seq/call. Item 9 RuntimeErrorAborts: “if an invoked program ends in an error, the transaction fails; control does not return to the calling program.” |

18 November 2026. **The requested ONE B–E deliverable is not complete.**
The corrected statement, fee-paying failure subcase, key bridge and carrier
preflight compile. There is no Layer 2 solvency proof or complete joint
real-shaped satisfier. No suspension is lifted; the requested positive result
label is not earned.

The layered arrangement is **ADOPTED**, [OWNER-DECISIONS-20261118 item 8](../OWNER-DECISIONS-20261118.md).
The whole-state statement in `AspisVaultPhysicalStatement6.lean` at
`9327060cddb` is **SUPERSEDED** and was not edited by this correction.
`AspisVaultPhysicalFixtures6.lean` is historical preliminary work against that
statement, not evidence of the corrected joint satisfier. The correction
uses new files `AspisVaultPhysicalCorrected6.lean` and
`AspisVaultPhysicalWitnessTools6.lean`; no RuntimeAtomic6 application occurs.

### A' and A'': statement and complete premise specification

[PREMISES.md](BORROW-FIX-ROUND6-20261118-evidence/PREMISES.md) is the two-column
specification made BEFORE proving anything: every binder and expanded old
bundle field against its replacement or reason for dropping. It preserves
constructor alternatives and the SystemBuilders conjunction. It corrects
round 4's false “after selects before” sentence. [SOURCE-INPUTS.md](BORROW-FIX-ROUND6-20261118-evidence/SOURCE-INPUTS.md)
retains complete definition inputs checked in this round; the old round-4
census remains immutable. No old emitted-link premise is claimed discharged
by the new physical assumption. Removing it from Layer 2 moves its derivation
to Layer 1 and the join.

The full new sources, every theorem binder, line number, source hash and
statement are in [STATEMENTS.md](BORROW-FIX-ROUND6-20261118-evidence/STATEMENTS.md).
In namespace `AspisRefine.BorrowFix6Corrected`, the corrected statement is:

```lean
∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  (ts : List ObservedTransaction13) (observations : Observations1)
  (before after : PhysicalAccountState),
  initial.copied_data.deref.val.length = 165 →
  before key = initial → Transactions13 ts before after →
  List.Forall₂ (PhysicalTransaction pool token key) ts observations →
  SolvencyConclusion4 pool token key observations before after
```

`PhysicalTransaction` is exactly PhysicalTransaction4 AND the selected failed
data frame AND the recursive committed-call-success clause in the table above.
`SolvencyConclusion4` is unchanged:

```lean
∃ aBase aEnd : Nat,
  vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
  aBase + sequenceSum17 (deposits16 pool token key) observations ≤
    aEnd + sequenceSum17 (debits16 pool token key) observations
```

Before/after: the corrected round-6 statement has the SAME quantifiers,
physical carriers and conclusion as round 4. Only its per-transaction
antecedent is strengthened as declared. Compared with stopped 9327060cddb,
the whole-state failed equality is replaced by selected data equality; this
admits fee effects. Compared with committed_sequence_solvency17, the former
source/SDK hypotheses are replaced by occurrence physical facts, system/mint/
pda parameters are unnecessary at Layer 2, and failures are added to the
quantified domain. This is a different antecedent, not a claimed implication
between old and new premise packages.

Every branch was re-read against Transaction21, Transactions13,
Execution21.pre/post, Thread21, scopedReceipts16, vaultAmount1,
TokenEffects4/RawEffect3 and the sum definitions. The field-by-field audit is
in PREMISES.md. No other conclusion-dependent selected endpoint is left
unconstrained. Deliberately unconstrained fields include unrelated account
images, lamports/owners except in the concrete fee subcase, attempted failed
logs/trees, successful Token implementation-body endpoint linkage (the call
is summarized once), AccountInfo slices and signer lists. Layer 2 does not
certify that arbitrary choices of those fields are real validator executions.
That last distinction is precisely why empty account slices cannot discharge B.

Owner item 10 now says: “A failed transaction changes nothing, except that the
fee is still taken from the account that pays it, and, if the transaction used
a durable nonce, that nonce account is advanced. No other account changes, and
no account changes owner. (The fee payer and a nonce account are always
System-owned accounts.)” RuntimeAtomic6 as written is superseded; it is neither
restated nor used here.

`rollback_excludes_round5` proves for arbitrary pool/token/key:
`¬ PhysicalTransaction pool token key (failed5 token) []`. Its proof applies
`amount5` (and hence the existing token-byte lemma), projecting the new DATA
equality to the contradictory amount observations some 0 = some 1.

`fee_failure_satisfies6` constructs a whole failed transaction with an outer
failed foreign call and a failed nested Pool call. Its fee payer is System-owned,
its lamports go from 2 to 1, every different key is unchanged, and the
rolledBack state is provably NOT before. It proves the corrected per-transaction
premise, including both entry and rollback DATA frames. It assumes only
`key ≠ payer` in addition to arbitrary carrier parameters; the generic key
bridge supplies such distinctions from the allowed SDK contract. No emitted
call outcome or arithmetic effect is a hypothesis. This is the requested A'
rollback subcase, NOT a complete B witness. Its preliminary call AccountInfos
are empty and it is not passed off as a source-realized nested attempt.

### B: key bridge complete; real-shaped account-carrier STOP

`keys_of_arrays6` proves in full:

```lean
{n : Nat} → (bytes : Fin n → Array U8 32#usize) →
Function.Injective bytes → AspisContracts.SdkTypeModels.poolPubkeyBytes →
∃ keys : Fin n → solana_pubkey.Pubkey, Function.Injective keys ∧
  ∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i)
```

The proof chooses the contract's successful constructor/observation witnesses
and applies Result.ok_injective to equal-key observations. It does not assume
constructor success separately. `key_arrays_distinct6` proves seven constant-byte
arrays are distinct; `seven_keys6` concludes the existence of seven pairwise
distinct keys with **poolPubkeyBytes as its ONLY hypothesis**. This contract is
an argument-determined SDK carrier fact, satisfier-only, never a premise of
Layer2Statement.

The remaining STOP is a different carrier, not key distinction and not
arithmetic. A real deposit/withdrawal CPI at the pinned settlement boundaries
has five AccountInfo entries (four metas plus the Token program account), as
read at Pool Funs lines 19439 and 25730 and retained in the round-2 preflight.
Every AccountInfo has mandatory fields:

```lean
lamports : alloc.rc.Rc (core.cell.RefCell U64)
data : alloc.rc.Rc (core.cell.RefCell (Slice U8))
```

The X21 TypesExternal declares Rc and RefCell as opaque TYPE constructors;
it provides no constructor/inhabitation theorem. The sole allowed satisfier
contract poolPubkeyBytes constrains Pubkey/new_from_array/to_bytes only.
EntryData/EntryLamports quantify OVER supplied accounts; PoolBorrowCarried
constrains successful reads OF supplied accounts; none constructs an account
cell. S2Entry.domain likewise takes an existing AccountInfo argument. An opaque
Result-returning operation supplies no successful witness by itself.

The compiled minimal diagnostic is:

```lean
FiveInfos6 := ∃ infos : Slice solana_account_info.AccountInfo, infos.val.length = 5
five_infos_require_cells6 : FiveInfos6 →
  Nonempty (alloc.rc.Rc (core.cell.RefCell U64)) ∧
  Nonempty (alloc.rc.Rc (core.cell.RefCell (Slice U8)))
empty_cells_stop6 :
  (∀ x : alloc.rc.Rc (core.cell.RefCell U64), False) → ¬ FiveInfos6
```

`empty_cells_stop6` tests the empty-type interpretation; it is NOT a statement
that real Solana cells are empty, nor an unconditional negation of FiveInfos6.
The missing derivation is inhabitation of the two cell carriers from the ONLY
permitted SDK premise. The key contract has no such content; a model with the
ordinary 32-byte key carrier and an empty Rc carrier satisfies that key
contract. All AccountInfo-argument opaque functions then have empty domains;
no SDK or runtime row listed in the brief forces a concrete cell to exist.
This is a representational obstruction to constructing B under its hypothesis
restriction, not evidence that real transactions are impossible.

The preliminary transfer/quiet/failed helpers prove their physical conjunctions
on empty AccountInfo slices. Those helpers are useful local fixtures but are
NOT B: replacing the required real-shaped nonempty invocation slices by empty
ones would silently weaken the requested satisfier. No extra cell parameter,
Nonempty instance, borrow success or invented SDK construction axiom was added.
The ruling permits stopping where a needed fact is unavailable from an
adopted row or the real-shaped witness cannot be constructed. This is that
STOP. Next concrete deliverable: authorize/provide the existing-cell carrier
witness (or a concrete physical AccountInfo carrier/transport), then construct
the full sequence and finish C/D/E. The Layer 2 theorem need not acquire this
carrier hypothesis.

### Every hypothesis and its class

| Hypothesis/binder | Class and justification |
|---|---|
| pool/token/key, initial, lists and physical endpoints | P parameters; no source success follows from them |
| initial width, before key=initial, Transactions13, positional PhysicalTransaction | P Layer 2 antecedents; complete expansion in PREMISES.md |
| per-call domain, width, raw effect and distinctness in transfer helper | P local helper inputs, NOT assumptions of a completed B; B must construct them |
| program≠pool/token in quiet helper | P local routing inputs, discharged from distinct keys when instantiated |
| bytes, n, injectivity in generic key bridge | carrier parameters/domain, not a sequence assumption |
| poolPubkeyBytes in key bridge/seven_keys6 | L argument-determined adopted SdkTypeModels contract; ONLY positive carrier-existence hypothesis; satisfier-only |
| key≠payer in fee_failure_satisfies6 | carrier distinction permitted for satisfier subcases, discharged by seven_keys6 when selected |
| FiveInfos6 argument | diagnostic tested shape; not a successful emitted call or assumed arithmetic |
| empty in empty_cells_stop6 | diagnostic hypothetical empty-type interpretation, NOT a fact about real SDK cells |
| temporary equalities/conclusion witnesses under negation | reductio-local binders only |

No PlatformWord64, source run success, invocation success, amount equation,
height observation, borrowed-read success or copy boundary is a hypothesis of
Layer2Statement or seven_keys6. Physical transfer helper effect equations are
explicit local inputs, never credited as the requested complete satisfier.

### C, D and E remain open after B STOP

No complete per-premise teeth suite is claimed. In particular the excess-
withdrawal, foreign-debit and successful-nested-Pool single-premise conclusion
violators were not completed. The compiled rollback diagnostic is only A's
counterexample exclusion, not that suite. No physical induction proof of
Layer2Statement exists here and no conclusion for B was computed from D.
No old source theorem with contradictory global emitted-function hypotheses
was applied to manufacture a physical sequence proof.

The full Layer 1 obligation/discharge/external inventory E is not completed.
Deposit, transfer, withdrawal, initialise, checkpoint and Pool-error physical
outputs remain to be matched to single-execution theorems with their corrected
carried-read/copy premises. The accepted-direction obligation is retained:
**a successful Pool execution observed the transaction-level stack height**.
No rejection fact is drawn from the emission in this round. Layer 1 proofs;
the join statement; STATE-RAW, VAULT-CONFIG and P1-ACC consumers; deployment
observations are **out of scope**. Layer 1 and the join remain open. The
original release target and all suspensions are unchanged.

### Validation, resources and recovery

[COMPILES.json](BORROW-FIX-ROUND6-20261118-evidence/COMPILES.json) retains exact
commands/argv, source SHA256, **git revision** fields, full LEAN_PATH,
exit/wall/RSS/swap, stdout/stderr, cgroup admission/limits/events and peaks.
[collect.py](BORROW-FIX-ROUND6-20261118-evidence/collect.py) is the collector.
Historical BFIX6 attempts are preserved separately from the corrected BFIX6C
attempts; a historical successful compile does not validate the superseded
whole-state premise.

| Target | Receipt in W/receipts | Git revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---|---:|---:|---:|---:|
| AspisVaultPhysicalCorrected6 | BFIX6C-statement-01 | ebfb9a62446dc0adafea74e967f91ed965953187 | 0 | 0:03.98 | 4,656,612 | 0 |
| AspisVaultPhysicalWitnessTools6 | BFIX6C-tools-01 | c6776ea95e0386adb23e0e9a578daa1badeec4bb | 1 | 0:06.55 | 4,671,108 | 0 |
| AspisVaultPhysicalWitnessTools6 | BFIX6C-tools-02 | 6954ea87a2a87dc251fc48e5eff3de99ae13a221 | 0 | 0:02.45 | 4,683,892 | 0 |

The corrected statement and witness tools each have an exact-source clean
X21 receipt. Tools attempt 01 failed on an invalid simp argument naming a
numeral-valued expression; the bound proof was replaced by `change i.val < 256;
omega`, and the source changed before attempt 02. No unchanged compilation
was repeated. No missing-object failure occurred; nothing was rebuilt.

Every launch checked W/p0/HOLD absent, used the unchanged runner with
`lean -j1 -M7000 -DElab.async=false`, and went through `FV_CAP_G=8 fv_slot.sh`:
MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. One corrected-run scope at
a time. Own objs-x21 first, then unchanged read-only state-rekey/rekey/vault/
vcons/sraw overlays and committed X21 joint LEAN_PATH. Runner and 62 reference
links from round 1 were reused. Pin 25693841f3e installed Pool Funs/Types were
rechecked at SHA256 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc /
1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8.
Host footprint 2.9 MiB, host free 190 GiB. Mac df was checked before every
commit performed by this correction, including merges: 164 GiB free. Writes
on the host stayed under W/p0/bfix except required fv_slot receipts. No wallet,
key, runtime, Rust, Aeneas, SBF, package replay or deployment action occurred.

[AXIOMS.md](BORROW-FIX-ROUND6-20261118-evidence/AXIOMS.md) retains executed
#print axioms output. Corrected Layer2Statement and physical helper proofs use
only propext, Classical.choice, Quot.sound and emitted TYPES Pubkey
(SdkTypeModels), Rc/RefCell (S2TrustedSdkBorrow). No emitted opaque FUNCTION
occurs in the Layer 2 statement audit. The carrier bridge and seven_keys6
also mention Pubkey.new_from_array and Pubkey.to_bytes (SdkTypeModels), exactly
as the permitted satisfier-only contract requires. No new axiom, sorryAx,
ofReduceBool or native_decide occurs. This audits a statement and local
lemmas, NOT a proved Layer 2 solvency theorem.

During recovery, another writer made f5d7da6dd80 and 92742361cf0 on this shared
branch while this correction was preparing files. They modified only the
historical Fixtures6 file; this correction left that file unchanged and
recorded those commits/receipts as inherited work, without relying on its
whole-state statement. Concurrent-write detection was reported to the user.
The corrected sources have distinct filenames and exact hashed receipts.
A final fetch/merge incorporated the now-adopted atomicity correction item 10
and unrelated RR145 files. The corrected Lean dependency closure did not
change, so no unchanged compile was repeated.

Status: target not yet established.

Round-6 landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`
at `a9ce8c82ee0` against `bebf747e077` exited **0** (tool wall 0.62 s).
[LANDING.json](BORROW-FIX-ROUND6-20261118-evidence/LANDING.json) records exact
revisions, tool hash and observed output summary. Four of four added Lean
sources have exact-source clean X21 receipts, including the two retained
historical sources; that count does not validate their superseded statement.
No unsound construct, raised limit, oversized blob, attribution or successful
incomplete-proof entry was found. The only modified pre-round file is this
requested append. Subsequent changes are evidence/record only; no compile or
landing review was repeated. No suspension is lifted.

## Lead review of round 6 (soundness lead, session zk-a9, 18 November 2026)

Accepted as a partial result with a STOP at (B). The corrected statement and its tools compile in X21.
Done, and read by the lead: the corrected Layer 2 statement (AspisVaultPhysicalCorrected6.lean) with two premises
added to round 4's: for a failed transaction, the selected vault account's data is unchanged; for a committed
transaction, every call in its tree succeeded. The two-column premise table (BORROW-FIX-ROUND6-20261118-evidence/
PREMISES.md) was made before any proof. Round 5's counterexample violates the new premise; a failed transaction
that charges a fee to another account satisfies it. The distinct-keys bridge from poolPubkeyBytes is proved.
Authority for the two added premises, now on record (cite these, not the wording used while the round ran):
- the failed-transaction premise is a consequence of the CORRECTED failed-transaction row,
  OWNER-DECISIONS-20261118.md item 10 (future-version bebf747e077): a failed transaction changes nothing except that
  the fee is still taken from the account that pays it and a durable nonce, if used, is advanced; no other account
  changes and no account changes owner. The old RuntimeAtomic6 is superseded and is not used;
- the all-calls-succeeded premise is RuntimeErrorAborts, item 9 (future-version a03e93b9580).
The join statement is now a record: docs/research/future-version/JOIN-STATEMENT-20261118.md (future-version
7cba8ba3e1b). The file AspisVaultPhysicalStatement6.lean at 9327060cddb (whole-state equality) is SUPERSEDED and
must not be cited; it came from the lead's first, wrong, round-6 brief.
The STOP: a real-shaped call node carries a non-empty slice of AccountInfo values, and AccountInfo contains the
opaque Rc / RefCell carriers, of which no value can be constructed. poolPubkeyBytes gives keys, not handles. The
worker rightly refused to present empty slices as a real-shaped deposit, transfer or withdrawal.
Lead ruling for round 7. Do not construct account handles. The satisfier QUANTIFIES over them: for every choice of
the account-info slices that appear in its call nodes, the premises hold. Add a hypothesis on the supplied slices
only where a premise of the statement actually reads them (their length, or the keys at given indices), and list
each such hypothesis with the premise that needs it. A statement that holds for every supplied slice holds for
the real ones; it assumes nothing about any execution. That an AccountInfo value exists at all is inhabitation of
an opaque emitted type, which Lean cannot prove and which the S2-ENTRY text describes in prose; record it as that
and nothing more.
(C), (D) and (E) are not done. No Layer 2 theorem is claimed. No suspension is lifted.
Status: target not yet established.

## Round 7 — corrected VAULT-CONS Layer 2, joint satisfier, teeth, proof and Layer 1 list

18 November 2026. **Layer 2 theorem proved from physical premises with a real-shaped satisfier; Layer 1 open.**
No suspension is lifted. Status: target not yet established.

This is one B–E deliverable for **BorrowFix6Corrected**, not a restoration of
any old source-to-security result. The statement is unchanged. Full exact
source/statements/binders/line numbers are in
[STATEMENTS.md](BORROW-FIX-ROUND7-20261118-evidence/STATEMENTS.md); its inherited
physical definitions and premise census are in
[PREMISES.md](BORROW-FIX-ROUND7-20261118-evidence/PREMISES.md).
[E: LAYER1.md](BORROW-FIX-ROUND7-20261118-evidence/LAYER1.md) lists the full
one-execution outputs, source/row inputs, existing helpers, missing corrected
discharges, once-per-execution externals and each handler's section-6 duties.
It proves none of those obligations and claims no complete section-6 check.

### Authority and exact before/after

Read the repository AGENTS.md in full, the round-6 record/ruling, corrected
statement, witness tools and premise census, owner items 9/10, and the join
record (including §§2,5,6,7,8). The initial lead merge was 55f39aa49db9;
a final lead merge incorporated unrelated RR146/HW-SPEC records, without a
change to this proof's dependency closure. No unchanged compile was rerun.

The failed-data premise's authority is **OWNER-DECISIONS-20261118 item 10**,
future-version bebf747e077, not the superseded item-3 whole-state wording:
“A failed transaction changes nothing, except that the fee is still taken
from the account that pays it, and, if the transaction used a durable nonce,
that nonce account is advanced. No other account changes, and no account
changes owner. (The fee payer and a nonce account are always System-owned
accounts.)” The committed recursive success premise's authority is
**RuntimeErrorAborts, item 9**, future-version a03e93b9580: “if an invoked
program ends in an error, the transaction fails; control does not return to
the calling program.” RuntimeAtomic6 is not applied or installed anew.

Before (corrected round 6): the following Prop was defined but unproved.
After: `AspisRefine.BorrowFix7Proof.layer2_proved7` proves exactly that Prop:

```lean
∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  (ts : List ObservedTransaction13) (observations : Observations1)
  (before after : PhysicalAccountState),
  initial.copied_data.deref.val.length = 165 →
  before key = initial → Transactions13 ts before after →
  List.Forall₂ (BorrowFix6Corrected.PhysicalTransaction pool token key) ts observations →
  ∃ aBase aEnd : Nat,
    vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
    aBase + sequenceSum17 (deposits16 pool token key) observations ≤
      aEnd + sequenceSum17 (debits16 pool token key) observations
```

There is **no change** to quantifiers, carriers, domain, failure treatment,
receipt decoder/sums or conclusion. No premise was added this round. D's
stronger intermediate statements can omit RootSuccess and AllCallsSucceeded
for arithmetic; the principal theorem retains both exactly as requested.
The standing ruling was not needed to strengthen the statement again.

Before B: round 6 tried to construct five AccountInfos, requiring opaque
Rc/RefCell inhabitants. After B: **every supplied call-node slice is universally
quantified**. No AccountInfo is constructed and no Nonempty instance is added.
None of the retained physical premises reads a slice's length or keys, so
there is **no hypothesis whatsoever on any supplied slice**. This changes B's
carrier quantification, not the Layer 2 statement or the physical state carrier.
Actual handle inhabitation is the opaque emitted-type fact described by
S2-ENTRY's prose; no Lean inhabitation theorem is claimed.

### B — final joint satisfier and its computed conclusion

The final witness is in `AspisVaultPhysicalRealShape7.lean`, with
`real_satisfier7`, `real_joint_premises7`, `real_conclusion7`, `real_totals7`.
The earlier Satisfier7/Conclusion7 and FreshSatisfier7 are compiled precursor
lemmas; the final witness includes the separate verifier CPI and separates
mint and signer key roles. Only the final real-shaped sequence is credited as B.

Its complete carrier/external statement is:

```lean
AspisContracts.SdkTypeModels.poolPubkeyBytes →
∃ ks : Fin 12 → solana_pubkey.Pubkey, Function.Injective ks ∧
  ∀ infos : Fin 10 → Slice solana_account_info.AccountInfo,
    (freshStates7 (firstSeven7 ks) 0 (ks 2)).copied_data.deref.val.length = 165 ∧
    Transactions13 (realTransactions7 ks infos)
      (freshStates7 (firstSeven7 ks) 0) (freshStates7 (firstSeven7 ks) 4) ∧
    List.Forall₂ (BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2))
      (realTransactions7 ks infos) (realObservations7 ks infos)
```

The initial-image equality omitted as a separate conjunct here is `rfl`:
initial is exactly `freshStates7 (firstSeven7 ks) 0 (ks 2)`. D is applied with
that image explicitly. Twelve constant-byte arrays are proved distinct;
`keys_of_arrays6` is applied to obtain the distinct keys using only the allowed
SDK bytes row. Named roles are Pool 0, Token 1, vault 2, deposit source 3,
destination 4, System 5, fee payer 6, verifier 7, mint 8, vault signer 9,
deposit signer 10 (11 is spare). No opaque source/CPI success or arithmetic
effect is assumed. The finite physical byte images and their RawEffect3 facts
are proved; the generated AccountInfo values remain universally supplied.

| Position after initialization | Vault amount | Physical shape and effective accounting |
|---|---:|---|
| Base | 0 | Initialized non-native 165-byte image; initial=b(key) |
| Deposit | 3 | Successful top-level Pool; TransferChecked source→vault, encoded 3; D=3 |
| Shielded transfer | 2 | Successful top-level Pool; distinct verifier CPI with unchanged physical endpoints, then outward TransferChecked encoded 1; W=1 |
| Withdrawal | 1 | Successful top-level Pool; outward TransferChecked encoded 1; W=1 |
| Whole failed transaction | 1 | Failed outer foreign call with a failed nested Pool attempt; effective receipts []; System-owned payer lamports 2→1; every other account unchanged |
| Successful foreign transaction | 1 | Foreign/System call with identical complete physical before/after; no vault effect or Token receipts |

The source/destination balances in the constructed stages change consistently:
(0,3,0) → (3,0,0) → (2,0,1) → (1,0,2), ordered as
(vault,source,destination). Fee charging changes only the payer's lamports;
the original `fresh_joint_premises7` applied at `firstSeven7 ks` and
`firstNine7 infos` proves that decrease, the complete other-key frame, and the
amount vector `[0,3,2,1,1]`. The final witness retains those exact failure and
quiet endpoints. System ownership of the payer is the `stage7` constructor's
copied_owner field, not an assumed source call result.

Every committed instruction has AllCallsSucceeded, every Pool success is at
the top level, and the failed nested attempt belongs to a transaction that
fails as a whole. No committed transaction contains a failed call. The verifier
is a separate physical invocation; no claim of an emitted verifier computation
or return-data refinement is assumed to manufacture B.

`real_joint_premises7` proves the WHOLE premise conjunction. Then
`real_conclusion7` applies D once to it. `real_totals7` computes the unchanged
D/W observers as 3 and 2, while the endpoint amount lemmas give 0 and 1:
**0 + 3 ≤ 1 + 2**. These are physical occurrence fixtures, not Layer 1 source
success theorems or deployment observations; actual source/log realization is
exactly the open duty E lists, with the adopted join applied separately.

### C — every expanded premise, with conclusion-sensitive teeth

`Clause7` indexes the sixteen expanded antecedent clauses. `retain7 dropped c p`
is `dropped=c ∨ p`; `premisesExcept7` reproduces the complete antecedent with
only that selected clause omitted. `Tooth7` is the existential sequence whose
remaining clauses all hold and whose unchanged SolvencyConclusion4 fails.
Thus each listed tooth preserves **every other clause**, not just a plausible
subset. Restoring the omitted clause would contradict D, so it is actually
false in the exhibited sequence. Full witnesses/byte equations/parameters are
compiled, retained verbatim in STATEMENTS.md, and audited in AXIOMS.md.

| Antecedent clause | Compiled tooth, or compiled no-single-violator result |
|---|---|
| initial width=165 | tooth_width7: empty initial/before data, empty sequence; no genuine amount observation |
| before(key)=initial | tooth_initial7: valid-width initial, unrelated empty before data |
| Transactions13 | tooth_thread7: empty transaction list, before amount 1 and after 0 |
| positional Forall₂ | tooth_positional7: observation of a deposit without its transaction |
| entry selected data frame | tooth_entry7: before 1, entry/tentative 0; no instructions |
| instructions=map fst observed roots | tooth_roots7: genuine deposit root observed, empty actual instructions and unchanged transaction endpoints |
| root Thread21 | tooth_rootThread7: empty roots but different entry/tentative amounts |
| effective receipt equality (committed, or [] on failure) | tooth_receipts7: genuine one-unit withdrawal, receipt omitted; the failed branch is the same indexed clause |
| RootSuccess | no_single_rootSuccess7: no single-premise violator exists; the tree induction and ordered root proof work for atom/seq/failed roots too |
| Endpoints4 | tooth_endpoints7: foreign 1→0 call has an unchanged body whose endpoint is not the call's endpoint |
| Frames4 | tooth_frames7: foreign 1→0 direct write, with correct endpoint linkage |
| Nested4 | tooth_nested7: successful nested Pool 1→0 scope; all success flags and every other clause hold |
| TokenEffects4 | tooth_excess_withdrawal7: physical 2→0 debit, encoded/accounted withdrawal only 1 |
| Scope4 | tooth_foreign_debit7: foreign Token transfer debits 1 exactly, with no Pool ancestry and no recorded W |
| failed selected data rollback | tooth_rollback7: whole failed transaction changes selected data 1→0; reuses round-5's physical bytes, not RuntimeAtomic6 |
| committed AllCallsSucceeded | no_single_allSuccess7: no single-premise conclusion violator exists; failed calls already have effective pre-state and no receipts |

`committed_failed_child7` also compiles the minimum requested failed-child
case: every other transaction clause holds, AllCallsSucceeded is false, and
the amount conclusion holds. It cannot be turned into a single-premise
conclusion violator: no_single_allSuccess7 proves why. It is a negative physical
fixture, not a real committed execution. Neither redundant clause is removed
from BorrowFix6Corrected.

### D — physical proof and exact trust boundary

`layer2_proved7` is a **Layer 2 mathematical theorem**, not a single-execution
refinement or composed/frozen-release security theorem. It uses:

1. `pool_ledger16` / `unsigned_ledger16` **by application**, with their physical
   decoder/RawEffect3/scope premises; no old global emitted-function contract.
2. Physical tree induction: direct data frames; actual seq adjacency;
   successful Token scope summarized once; non-Token body endpoints;
   failed effective calls; Nested4 excludes a surviving nested Pool scope.
3. Ordered instruction, transaction and sequence induction, propagating exact
   165-byte width and telescoping amounts. Selected preprocessing/failed data
   frames permit fees and nonce effects elsewhere. The nonnegative explicit
   external credit sum gives the final inequality without truncated subtraction.

The full **executed** audit is in
[AXIOMS.md](BORROW-FIX-ROUND7-20261118-evidence/AXIOMS.md).
D and the physical proofs contain only `propext`, `Classical.choice`,
`Quot.sound`, and emitted TYPE constants `solana_pubkey.Pubkey`
(SdkTypeModels), `AspisX2.alloc.rc.Rc`, `AspisX2.core.cell.RefCell`
(S2TrustedSdkBorrow). **No emitted opaque FUNCTION constant occurs in D's
#print axioms, nor in any Layer 2 premise.** The satisfier's SDK key bridge
additionally uses only `AspisX2.solana_pubkey.Pubkey.new_from_array` and
`.to_bytes`, exactly the permitted argument-determined poolPubkeyBytes row.
No new axiom, sorryAx, ofReduceBool, native_decide or admitted proof occurs
in a successful final compile/audit.

### Every hypothesis and its class

The exact per-theorem binders are in STATEMENTS.md; these classes cover every
one, including the local/negative helpers. No bundle is credited as discharged
merely because it was renamed.

| Binder/hypothesis family | Class and justification/discharge |
|---|---|
| keys, initial image, states, transactions, observations, tree nodes, instructions, slices, bytes, indices, n | P carriers/parameters, including universally supplied opaque-type slices; no existence or source success follows merely from a type |
| D's width, initial equality, Transactions13, positional PhysicalTransaction | P physical antecedents; expanded completely in PREMISES.md; not assumed for B, which proves them |
| Endpoints4, Frames4, Nested4, TokenEffects4, Scope4, selected rollback in induction helpers | P occurrence-local input facts, subclauses of D; no source or arithmetic conclusion carried in a structure |
| per-Token NonNative/width/decoder/RawEffect3 and scope in local arithmetic helpers | P selected primitive effects/physical domain, derived in B from finite images, not external assumptions there |
| local transfer eqn/moves, numeric_bad7 amount/flow witnesses and strict Nat inequality | P helper inputs; each negative fixture computes them, not hypotheses of D/B's final statements |
| pool≠token, foreign/verifier≠Pool/Token, source≠destination, ks injectivity | P carrier/routing distinctions; named-key distinctions discharged from the finite-array bridge under the sole allowed SDK row |
| poolPubkeyBytes | L adopted argument-determined SdkTypeModels contract; satisfier-only, no occurrence/environment/height/success/arithmetic content; absent from D |
| full_implies_except/root_except_of_full source physical evidence | P local logical projection, not an assumption of a final tooth |
| premises of no_single_rootSuccess7/no_single_allSuccess7 | P explicitly weakened physical statements to establish redundancy; main theorem unchanged |
| witness equalities, contradiction observations, memberships, constructor equalities in proofs | Proof-local derived facts or reductio binders, not extra operational assumptions |

No PlatformWord64, emitted invocation success, source-handler success,
borrow-success equation, copy outcome, global stack-height value, or
whole-sequence conservation relation is a premise of B or D.

### E and exclusions

LAYER1.md covers deposit, shielded transfer, withdrawal, initialize (fresh-base
and existing-vault branches), checkpoint, and a Pool execution ending in error.
It explicitly includes **a successful Pool execution observed the
transaction-level stack height**, in the accepted direction. It takes no
rejection fact from the emission. Existing single-execution helper coverage is
named precisely; no old global-borrow/copy theorem is presented as a discharge
of a corrected whole-handler target. The complete carried/copy compositions,
Layer 1 satisfiers, and full six-hazard/error-prefix checks remain OPEN.

Out of scope: **Layer 1 proofs; STATE-RAW, VAULT-CONFIG and P1-ACC consumers;
installing the corrected failed-transaction relation as a contract file;
deployment observations.** AspisStateRuntime6.lean, Rust, emission, model,
Aeneas and all old Lean files are untouched. Apart from this expressly requested
append, authored changes are new files. Imported lead changes are their merge,
not edits attributed to this lane.

### Exact validation and reuse

[COMPILES.json](BORROW-FIX-ROUND7-20261118-evidence/COMPILES.json) retains EVERY
attempt's argv/command with documented public path substitutions, source SHA256, **git revision** field, LEAN_PATH,
exit status, wall time, peak RSS, swap, cgroup admission/limits/events and full
stdout/stderr. `collect.py` collects receipts without recompiling. Final targets:

| Final source target | Receipt under W/receipts | Git revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---|---:|---:|---:|---:|
| AspisVaultPhysicalAudit7 | BFIX7-audit-01 | ad87e6d51302a428bc41cf69cf406dc8e3456b44 | 0 | 0:06.60 | 4,669,724 | 0 |
| AspisVaultPhysicalBoundaryTeeth7 | BFIX7-boundaryteeth-02 | 8ed2b130030b0c79f016de87aa6a9aa5b1a89e82 | 0 | 0:10.62 | 4,650,680 | 0 |
| AspisVaultPhysicalConclusion7 | BFIX7-conclusion-03 | 8ed2b130030b0c79f016de87aa6a9aa5b1a89e82 | 0 | 0:06.34 | 4,659,816 | 0 |
| AspisVaultPhysicalFlowTeeth7 | BFIX7-flowteeth-02 | ac949909cadda5b9457837dce25e6d7e8c491718 | 0 | 0:07.69 | 4,671,644 | 0 |
| AspisVaultPhysicalFreshSatisfier7 | BFIX7-fresh-01 | 3448001caf6750473956a1f145fe8f92c5815fc8 | 0 | 0:08.75 | 4,691,948 | 0 |
| AspisVaultPhysicalProof7 | BFIX7-proof-03 | 38f493600189cbfedaf835b4c58e9681f0d4e6d8 | 0 | 0:08.60 | 4,669,452 | 0 |
| AspisVaultPhysicalRealShape7 | BFIX7-realshape-03 | 00cdbc7d1b5c2f5a5760c4f5687681e286f668ea | 0 | 0:07.71 | 4,681,508 | 0 |
| AspisVaultPhysicalSatisfier7 | BFIX7-satisfier-04 | 578f48502acc1aaea8fe13cbd08e5b18c620a222 | 0 | 0:13.51 | 4,661,252 | 0 |
| AspisVaultPhysicalTeeth7 | BFIX7-teeth-03 | 61c9431ded5cd992deab6bc84301ea74946ebb42 | 0 | 0:07.95 | 4,684,788 | 0 |

Earlier failed attempts are preserved in COMPILES.json, including their exact
source hashes and diagnostics. They were local elaboration errors: finite-state
reductions; explicit Bool-false simplification; Forall₂.imp argument binders;
List.append name resolution; the reserved `omit` token; explicit byte-image
base/deref terms; and a decoder rewrite stated at the wrong ancestry. Each
failure was followed by a source change before its next compile. The final
boundary-teeth extension added the RootSuccess redundancy proof; final witness
extensions added zero-base arithmetic, the verifier scope and distinct mint/
signer roles. Successful precursor compiles were reused, not rerun unchanged.
No memory kill, missing-object failure or dependency rebuild occurred.

Every compile checked W/p0/HOLD absent immediately before launch, reused the
unchanged lane runner, and used
`FV_CAP_G=8 bash $W/fv_slot.sh <new-attempt> 300 bash $W/p0/bfix/scripts/run.sh <module>`
with `lean -j1 -M7000 -DElab.async=false`. The scopes have MemoryHigh=6 GiB,
MemoryMax=8 GiB, MemorySwapMax=0; one lane scope at a time. All exact cgroup
admission and reservation evidence is retained in each receipt. Work stayed
well below the review thresholds; no large arithmetic/release gate or package
replay ran. The final audit is the focused import/axiom closure, not a claimed
whole-repository regression. All existing dependency objects were referenced
through LEAN_PATH, with W/p0/bfix/objs-x21 first, then the unchanged read-only
state-rekey/rekey/vault/vcons/sraw overlays and committed env/x21 joint path.
No retired overlay, copied object tree, rebuilt external or new toolchain was used.

Pin 25693841f3e installed Pool Funs/Types were rechecked as SHA256
610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc /
1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8.
The compile/audit source revision fields are git revisions, separately from
source SHA256. The final merge 9ae84cb1375c incorporated lead c99b1843066f;
its unrelated additions did not alter this dependency closure, so it justified
no unchanged compile. Host footprint was measured at 6.5 MiB before the final
small witness additions, with 187 GiB free; this remains far below 3 GB.
Mac `df -h /Users/BUILD_USER` was checked before every commit and both merges,
remaining 163–164 GiB free. Host writes stayed in W/p0/bfix except the mandatory
fv_slot receipt directory. No wallet/key, chain transaction, deployment,
Rust/emission/Aeneas/model change, index.lock removal or other-lane process
operation occurred.

Landing review and its exact head/base/tool hash/output are recorded separately
below after the record commit. No suspension is lifted.

Status: target not yet established.

Landing attempt at 8a5b7c4e911 against c99b1843066f exited 3: the updated
landing tool refused personal build identifiers in raw receipt paths. All nine
X21 compile and soundness checks passed. This was corrected by public
BUILD_USER/BUILD_HOST/W path substitutions, with SHA256 hashes of every original
receipt file retained for the untouched host originals. No Lean source,
source hash, git revision or compile metric changed; no compile was repeated.
[LANDING-REJECTED.json](BORROW-FIX-ROUND7-20261118-evidence/LANDING-REJECTED.json)
retains the rejected review with its public-path substitutions.

Round-7 landing review: `python3 -I /Users/BUILD_USER/aspis-lead-infra/review_landing.py HEAD origin/future-version`
at `06bbb265f5bf6d7f5b35364ff5e60ce7b6fa180b` against `c99b1843066ff3daff8211dda6051b3fc5871b89` exited **0**
in 2.04 s. [LANDING.json](BORROW-FIX-ROUND7-20261118-evidence/LANDING.json)
retains the exact head/base/tool hash and observed output with public-path
substitutions. All **9 of 9** final Lean sources have exact-source clean X21
receipts; no unsound construct, raised limit, oversized blob, attribution,
personal identifier, or exit-0 incomplete proof was found. The only modified
pre-round file is this requested append. Subsequent changes add only this
landing receipt/record; no Lean or dependency changed, so no compile or
unchanged landing review is repeated. No suspension is lifted.

**Layer 2 theorem proved from physical premises with a real-shaped satisfier; Layer 1 open.**
Status: target not yet established.

## Lead review of round 7: the Layer 2 solvency theorem is proved (soundness lead, session zk-a9, 18 November 2026)

Accepted. Nine modules clean in X21; the landing check passes, including the new rule against host identifiers.
Read in full by the lead: layer2_proved7 and its axioms; real_satisfier7, real_joint_premises7, real_totals7 and the
definitions of the real-shaped sequence; the list of teeth; the opening of the Layer 1 obligation list.
What is established:
- layer2_proved7 (AspisVaultPhysicalProof7.lean) proves the corrected statement of round 6 (BorrowFix6Corrected.
  Layer2Statement): for every pool, token and vault key, every initial 165-byte vault image, every list of observed
  transactions threaded from before to after whose transactions each satisfy PhysicalTransaction, there are genuine
  vault amounts aBase and aEnd with aBase + deposits <= aEnd + debits. Its axioms are propext, Classical.choice,
  Quot.sound and three emitted TYPE constants (Pubkey, Rc, RefCell). No emitted opaque FUNCTION appears.
- real_satisfier7 (AspisVaultPhysicalRealShape7.lean): under the single hypothesis poolPubkeyBytes (an adopted row
  about an argument-determined external), there are twelve pairwise distinct keys such that, for EVERY choice of
  the ten account-info slices in the call nodes, the whole premise conjunction holds for a five-transaction
  sequence: three committed Pool transactions that move the vault (a deposit of 3 and two debits of 1; one of
  them with a second call inside the Pool's execution), one transaction that fails as a whole and takes a fee from
  a System-owned payer, and one committed foreign transaction that leaves the vault alone. The theorem then gives
  0 + 3 <= 1 + 2. No hypothesis is placed on any supplied slice.
- Teeth: for each clause of the antecedent either a compiled sequence that breaks the conclusion and that clause
  alone, or a compiled proof that no single-clause violator exists (RootSuccess, and the all-calls-succeeded
  clause, whose content is already carried by the effective-state clauses).
- The Layer 1 obligation list (BORROW-FIX-ROUND7-20261118-evidence/LAYER1.md): none proved.
What this is and is not (AGENTS.md security section 3):
- It is a mathematical theorem about sequences of physical occurrences. It is NOT a statement about the emitted
  Pool, the deployed program, or any real transaction. It becomes one only through the Layer 1 theorems for each
  kind of execution and the join statement (JOIN-STATEMENT-20261118.md), none of which exists yet for this result.
- The old committed_sequence_solvency17 remains superseded. VAULT-CONS solvency is NOT re-established and no
  suspension is lifted.
- The satisfier shows the premises are jointly satisfiable by a real-shaped sequence. It does not show that real
  executions satisfy them: that is exactly Layer 1.
- Note for readers of the statement: several clauses constrain a Pool call's body only when the call has no
  ancestors. In a committed transaction every call succeeded (item 9) and the nested clause forbids a successful
  nested Pool call, so that guard is never false there; the teeth tooth_nested7 and committed_failed_child7 are
  the compiled checks of those two premises. A later weakening of either premise would free nested bodies and must
  be re-examined against this note.
Round 8 ONE deliverable: the first Layer 1 theorem, for one kind of execution, with its one-execution satisfier and
its section-6 check.
Status: target not yet established.

## Lead note on round 8 (soundness lead, session zk-a9, 18 November 2026)

Round 8 delivered no Lean and no theorem; its record is BORROW-FIX-ROUND8-20261118.md (an incomplete-work handoff:
deposit selected, branch ExistingSamePage inspected in the installed X21 emission, section-6 source readings).
Nothing is credited from it except those readings, labelled as readings. The lead's brief asked for a whole
one-execution theorem, its satisfier, its section-6 check and its proof in one round; that was too much for one
pass, and the round rightly did not pretend otherwise.
Round 9 is cut down to what must exist first: (a) the small Layer 2 lemma the landing lead asked for (in a committed
transaction satisfying PhysicalTransaction every Pool scope is at the top level); (b) the Layer 1 statement for the
deposit, ExistingSamePage branch, written out in Lean as a proposition with every hypothesis explicit, NOT proved;
(c) the one-execution joint satisfier of that statement's hypotheses. The proof follows in later rounds, clause by
clause.
No suspension is lifted. Status: target not yet established.

## Lead review of round 9, and a correction of the lead's round-7 note (soundness lead, session zk-a9, 18 November 2026)

Round 9 (record: BORROW-FIX-ROUND9-20261118.md; AspisVaultPoolScope9.lean, clean in X21) delivered part (a) only, as a
counterexample plus the true lemma, and stopped. Parts (b) and (c) are not done.
What it shows:
- full_tree_claim_fails9: the lemma the lead asked for, "in a committed transaction satisfying PhysicalTransaction
  EVERY Pool scope in the call tree has no ancestors", is FALSE. The premises permit a Pool call inside the body of
  a Token call (Pool, then Token, then Pool): the nested clause, like the other four clauses, does not look inside
  a Token call's body.
- committed_guarded_top9: the true statement. Along the traversal that Endpoints4, Frames4, TokenEffects4 and Scope4
  actually use, which treats a Token call as a leaf, every Pool scope of a committed transaction is at the top
  level. Both premises are needed (without_nested9, without_all_success9).
CORRECTION of the lead's note in the round-7 review. That note said that in a committed transaction the "no
ancestors" guard "is never false". That is true only along the guarded traversal. It is false for the whole tree: a
Pool scope beneath a Token call is not excluded by the premises. The Layer 2 theorem is unaffected, and the reason
should be stated: a Token call's own before and after are constrained by the effect clause whatever its body
contains, so nothing inside a Token call's body can change the vault's accounting unseen. Whether a real Token call
can contain a Pool call at all is a fact about the Token program (the legacy program makes no cross-program calls),
which no premise states and which the theorem does not need. The request for the lemma came from the landing lead
and was right to make: the note was wrong and only the attempt to compile it showed that.
Round 10: parts (b) and (c) of round 9's brief, unchanged.
No suspension is lifted. Status: target not yet established.

## Lead review of round 10: the deposit Layer 1 statement, and a satisfier that is NOT yet complete (soundness lead, session zk-a9, 18 November 2026)

Accepted as a partial round. Ten new Lean files, clean in X21; the landing check passes. Read in full by the lead:
DepositLayer1Statement10 (AspisDepositLayer1Statement10.lean:171, sha256 686c6d9c6015640bf9012d81dc47c4e6e05590b91f0c05fe0b04dd8c1ff63c68) and the record's sections
(b) and (c).
Consumer, named first as the landing lead now requires: Layer 2 (layer2_proved7 : Layer2Statement, round 7) takes
PhysicalTransaction facts. The conclusion of DepositLayer1Statement10 is the six successful-root clauses of
PhysicalTransaction for this execution (RootSuccess, Endpoints4, Frames4, Nested4, TokenEffects4, Scope4), with those
definitions imported unchanged, plus the source-determined values Layer 2 shares (the whole Token instruction, the
ordered infos, the vault derivation). NOTHING CONSUMES IT YET: it is a proposition, not a theorem, and no compiled
statement yet takes it (as a hypothesis) to Layer 2's premises for a one-deposit transaction. That plug is owed.
What exists:
- The statement, for ONE ExistingSamePage deposit, with every hypothesis classed (argument-determined,
  environment-dependent, runtime identification, caller or branch precondition) and its adopted row quoted; each
  environment-dependent row taken once, for this invocation. It uses none of the superseded contracts
  (poolTryBorrowDataBytes, copyOneState, copyTwoData, poolArithmetic16, RuntimeAtomic6).
- one_execution_satisfier_except_handler10 (AspisDepositSatisfier10.lean:320, sha256 5c077426b4da28ddb3b69a85552db20445840e11acfe5c8b9210786c448a3a18): one
  real-width execution (eight supplied account infos, the five-info settlement list in the emitted order, the
  80-byte one-unit wire, vault amount 0 before and 1 after the Token call, an arbitrary background bank) satisfying
  every hypothesis EXCEPT the emitted handler's success equation, relative to a named list of SDK success
  observations.
What does NOT exist, and why the round is partial: the satisfier does not include HandlerSuccess10
(process_pair_forest_deposit_with_runtime_v1 ... = .ok (.Ok (), runtimeOut)). Until one execution satisfies the
WHOLE antecedent, the statement's hypotheses are not known to be jointly satisfiable, which is the same question
that the suspended results failed. The record is explicit that the source-guard implication in the satisfier may
be vacuous when no successful source snapshots exist. handler_of_subresults10 reduces the missing equation to five
emitted sub-results (load_deposit_inputs_v1, select_deposit_page_mode_v1, plan_deposit_transfer_v1,
settle_deposit_transfer_v1, write_deposit_accounts_v1); none of the five is proved for the witness.
No Layer 1 theorem is proved. No sequence result is reinstated. No suspension is lifted.
Status: target not yet established.


## Round 11

Layer 2 consumer plug compiled: `deposit_layer2_plug11` takes the unchanged
`DepositLayer1Statement10` as a hypothesis, its antecedent, and named
transaction assembly/preprocessing facts for a committed transaction whose
sole root is this deposit and whose full tree has one Pool invocation. It
concludes `PhysicalTransaction` and then the unchanged Layer 2 conclusion for
`[t]` through `layer2_proved7`. No statement-conclusion change is required in
this domain.

The whole-antecedent satisfier remains incomplete. No one of the five emitted
sub-results is proved. Work stops in `load_deposit_inputs_v1` at the symbolic
note-hash success/canonicality frontier; `PermutationSuccessGoal11` records
the exact missing emitted permutation lemma. Its statement, the defined
commitment/lane computations and two small shape facts compile; they do not
prove load or `HandlerSuccess10`. The remaining master/lane composition is
listed in the [round record](BORROW-FIX-ROUND11-20261118.md), alongside the
full plug statement and hypothesis/row inventory.

No Layer 1 clause is proved. No suspension is lifted.
Status: target not yet established.

landing check exits 0.

## Lead review of round 11: the plug to Layer 2 compiles; the satisfier is still incomplete (soundness lead, session zk-a9, 18 November 2026)

Accepted as a partial round. Two new Lean files, clean in X21; landing check exits 0. Read by the lead: the
signature of deposit_layer2_plug11 and the record's sections (1) and (2).
Consumer: Layer 2 (layer2_proved7). This round supplies the compiled plug:
deposit_layer2_plug11 (AspisDepositLayer2Plug11.lean:27, sha256
cb22ba1fcef0c17b6704cb65385b8fd1ded36c966a882091fd2de186dd2d13ab) takes DepositLayer1Statement10 AS A HYPOTHESIS, its
unchanged antecedent and nine individually named transaction-level facts (preprocessing, committed, root
enumeration, sole root, threading, receipt assembly, exactly one Pool invocation in the full tree, system and token
programs distinct), and concludes PhysicalTransaction for that transaction and, through layer2_proved7, the Layer 2
inequality for the one-transaction sequence. No clause mismatch was found; DepositLayer1Statement10's conclusion did
not need changing. Scope: a committed transaction with exactly ONE root instruction, the deposit. It says nothing
about transactions with other root instructions.
This is a conditional composition theorem. DepositLayer1Statement10 itself is still an unproved proposition.
Not done: the whole-antecedent satisfier. 0 of the 5 emitted sub-results are proved; work stopped at the first
(load_deposit_inputs_v1) because no success lemma exists for the emitted Pool hash: the permutation
(permute_optimized_untraced: 4 + 14 + 4 rounds on a 16-word state), hash_fields, the note commitment and the
20-level append. The exact missing pure fact is stated and typechecked as PermutationSuccessGoal11
(AspisDepositLoadFrontier11.lean, sha256 c0521fb0666136d2abef35cf50debb16d701f321fa221ddecb9f2454cebf3a53): for every
canonical 16-word state the emitted permutation returns a canonical state. It is an open proposition, not a theorem.
So the antecedent of the Layer 1 statement is STILL not known to be jointly satisfiable, and the question the
landing lead raised (whether the pure handler can succeed for any account-info tuple at all) is not yet tested:
the four sub-results where it would show (page selection, plan, settlement, writes) were not reached.
Lead's decision for the next two rounds: (round 12) test the environment part first, completing the satisfier
relative to the pure hash and tree success goals taken as NAMED CLOSED propositions (statements about pure emitted
functions on canonical inputs, with no account, borrow or runtime content); (round 13) prove those closed
propositions symbolically. A satisfier relative to them is not a satisfier until round 13 is done, and will not be
called one.
No Layer 1 theorem is proved. No suspension is lifted. Status: target not yet established.

## Round 12

Consumer: Layer 2 through `deposit_layer2_plug11`. Vacuity answer: **not decided**.
The round remains partial. The exact closed and row-relative computation targets,
including the unchanged permutation goal, compile with individual dependency
outputs. SDK-bearing mint/token/page targets are explicitly excluded from the
closed arithmetic inventory. No goal is proved or evaluated.

The master SDK-to-decoder boundary, a necessary master-read theorem, repeated-read
determinism and an independent ExistingSamePage write-stage helper compile in
X21. Source inspection finds that settlement parses the copy-return bytes and
that lane/page length reads precede writes. This is neither a joint successful
execution nor an equal-argument/different-result contradiction.

The open joint site is `load_deposit_inputs_v1`'s master borrow/read, self-binding
bytes and stored-bump PDA observations for the same tuple and carried cells.
The compiled master boundary is conditional on those observations. The five
sub-results are not joined for one execution; `HandlerSuccess10` and the whole
antecedent remain unproved. Exact statements, hypotheses, call-site table,
receipts and the remaining work are in
[BORROW-FIX-ROUND12-20261118.md](BORROW-FIX-ROUND12-20261118.md).

No Layer 1 clause is proved. No suspension is lifted.
Status: target not yet established.

landing check exits 0.

## Lead review of round 12 (partial): the goal inventory exists; the vacuity question is NOT decided; one contract proposition needs a ruling (soundness lead, session zk-a9, 18 November 2026)

Accepted as a partial round. Four modules, clean in X21; landing check exits 0.
Consumer: Layer 2, through deposit_layer2_plug11. Nothing new feeds it: no sub-result of the handler is proved for
a common execution, HandlerSuccess10 is unproved, and the antecedent of DepositLayer1Statement10 is still not known
to be jointly satisfiable.
What exists:
- The inventory of pure computation targets (AspisDepositClosedGoals12.lean, sha256 39434ca80984f74062724dfb4b971ffbc662a309dafaa70efeb8d0c90d41c9f9): sixteen
  targets, each with the list of opaque declarations its statement reaches. Ten are closed arithmetic targets
  (the permutation, already proved in the POOL-HASH lane; tree parent; single output and leaf digest; lane routing;
  tree append; prepare-append; the empty-roots table; digest encoding; root-append bytes; root location). Six are
  ROW-RELATIVE and are stated under their rows as explicit hypotheses: the hash and the note commitment (slice
  Chunks iterator at the field-word type), and four codecs (slice and array comparison). Three parser targets that
  reach SDK items are listed separately and excluded from the inventory.
- Environment facts, each local and conditional: the master account's decode from supplied SDK observations
  (master_image_boundary12), that a successful load needs a successful master borrow and read
  (load_requires_master_read12), that two successful borrows of the same info return equal bytes
  (repeated_read_equal12), and the write stage for the ExistingSamePage case from supplied observations
  (write_existing_two12).
The vacuity question (can the pure handler succeed for any account-info tuple): NOT DECIDED. By source inspection,
recorded as inspection and not as a theorem: after the Token call the emitted validator parses the copies returned
by value and does not borrow the source or vault again; the final lane and page reads precede the first write. No
pair of sites demanding different results from equal arguments was found. Neither a satisfier nor a contradiction
is compiled.
A point that needs a ruling before it is used: the new proposition poolChunksM31_12
(contracts/CoreSliceIteratorModel_poolChunksM31_12.lean, sha256 868b20d173f34bcc83b34ec1eeb8489ee52a92174d61bbc8ec1ef8fbc2cd86c7) is NOT the adopted byte-slice
projection with the element type changed. The adopted form (poolChunks10) says: IF chunks returns an iterator THEN
its view is (bytes, size), and IF next returns THEN the view advances as stated. The new form says that for a
positive size chunks DOES return an iterator and next DOES return, on every iterator. That is an added totality
clause. It is true of Rust (chunks panics only on size zero; next cannot fail and does not allocate), and some such
clause is necessary for any proof that the hash returns, since the iterator is opaque; but it is new content
relative to what was adopted, so under the landing lead's criterion it is a new row and goes to the owner. Until it
is adopted, HashFieldsGoal12 and NoteCommitmentGoal12, which take it as an explicit hypothesis, are statements
under an UNADOPTED proposition.
No Layer 1 theorem is proved. No suspension is lifted. Status: target not yet established.

## Round 13

Consumer: Layer 2, through `deposit_layer2_plug11`.
not decided
The first open sub-result is now selection, at `history.validate_root_page_bytes` on the candidate page. The exact missing lemma `PageImageDecodesGoal13` is stated in the [round record](BORROW-FIX-ROUND13-20261118.md); it is not added to Closed or Obs.

`load_relative13` proves the actual emitted load from named round-12 computation targets and seven primitive master/lane SDK observations. It reuses the master boundary and derives the lane's stored bump from the same decoded image. `load_and_writes_relative13` proves load and independent writes jointly for the same returned inputs and candidate filled-two header. The selection adapter compiles with explicitly local decoder precursors; those precursors remain unproved.

An independent finite check of the load assignments compiles, with exact Ref-guard and own-cell compatibility criteria. A supplied aliased-guard case fails that check. This is not a contradiction for every tuple and is not a handler UNSATISFIABILITY theorem. The final whole-handler Obs and `ObsConsistent13` are not complete. Plan, settlement, `HandlerSuccess10` and the whole antecedent remain open. The record distinguishes adopted projection rows from totality, including the separately named M31 Chunks premise, now adopted by owner decision item 11. Other return-totality premises are separately named without crediting a new adoption.

No Layer 1 clause is proved. No suspension is lifted.
Status: target not yet established.

landing check exits 0.

## Lead review of round 13 (partial): the first handler sub-result compiles relative to named targets; selection stops at the page codec (soundness lead, session zk-a9, 18 November 2026)

Accepted as a partial round. Five modules, clean in X21; landing check exits 0.
Consumer, named first: Layer 2 through deposit_layer2_plug11. Nothing new feeds it yet. Answer: NOT DECIDED.
What exists: load_relative13, the emitted load_deposit_inputs_v1 succeeds for one supplied tuple, relative to named
round-12 computation targets and seven primitive master/lane SDK observations; load_and_writes_relative13, the write
stage for the SAME returned inputs; finite consistency checks for the load's observations
(load_assignments_iff13: the seven load assignments are compatible exactly when the master and lane borrow guards
differ; aliased_load_assignments_fail13: they fail when those guards alias; load_cell_assignments_iff13: under the
own-carried-cell row, compatibility requires and suffices for distinct master and lane data handles). This is the
first piece of the consistency discipline and it found a real condition: the witness needs distinct data handles
for master and lane, which the eight-distinct-keys domain must be shown to give (or stated).
Where it stopped: sub-result 2 (page selection) at history.validate_root_page_bytes on the 8256-byte page; the
missing lemma is PageImageDecodesGoal13 (AspisDepositPageFrontier13.lean:29), an OPEN proposition under the
slice/array comparison, result-combinator and pubkey-equality rows.
Point for the landing lead: the record says the separately named return premises (sliceComparisonTotality13 and
four others) "expose return content already present in Fixed10". If the adopted Fixed10 predicates already contain
return equations, then those rows were adopted with a totality clause and the class question for the owner is
smaller; if not, these five premises are unadopted. This needs checking against the adopted texts before any use.
No Layer 1 theorem is proved. No suspension is lifted. Status: target not yet established.

## Round 14

Consumer: Layer 2, through `deposit_layer2_plug11`.
handler success holds relative to Closed and Obs, and Obs is consistent

`relative_whole_and_consistent14` compiles the whole round-10 antecedent,
`HandlerSuccess10` included, for one ExistingSamePage execution, together
with the independent final `ObsConsistent13` finite check. Load, selection,
plan, settlement and writes are joined on the same tuple. Hash-dependent
bytes remain encoder/append outputs selected from the named Closed targets.

The five extra round-13 return premises are discharged by compiled
projections from unchanged `Fixed10`. Arbitrary-key to_bytes return totality
is absent from the adopted byte predicate; `PubkeyBytesTotality14` is
separately named and not claimed adopted. The checked key table is selected
before Obs. Supplied data handles and Ref guards have explicit injective
no-alias domains; the own-cell table derives master/lane separation from
that domain, not from key distinctness alone.

The later POOL-HASH merge refutes universal `RequestCodecGoal12` at amount
1073741824. That compiled counterexample is reused, and `request_one14`
applies the corrected-domain theorem to the SAME amount-one wire. The false
universal premise is removed from the final load and Closed package; work
continued through the complete execution and finite check.

The [round record](BORROW-FIX-ROUND14-20261118.md) gives every assumption,
full statements, the finite call/argument lists, projection/totality table
and receipts. Remaining Closed targets and required row totality are not
claimed proved/adopted. No Layer 1 clause is proved; no suspension is lifted.
Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND14-20261118-evidence/LANDING.json).

## Lead review of round 14: the deposit handler succeeds on one execution, relative to named targets and observations, and the observations are consistent (soundness lead, session zk-a9, 18 November 2026)

Accepted. Thirteen modules, clean in X21; landing check exits 0.
Consumer, named first: Layer 2 through deposit_layer2_plug11. This round supplies the satisfier side of that plug's
premise, relative: relative_whole_and_consistent14 (AspisDepositRelativeWitness14.lean:31, sha256 4aeda7cce629e64bdb554a91245adbb00f423efa7c23b6f32b26084578e22b85) gives, for ONE
common tuple, the five emitted handler stages, HandlerSuccess10 and the whole round-10 antecedent, and proves
ObsConsistent13 for that tuple's observation set.
Vacuity answer: "handler success holds relative to Closed and Obs, and Obs is consistent". The vacuity feared at the
handler does not occur for this execution kind: the emitted handler can succeed on one execution whose external
observations agree wherever their arguments agree. That answers the question the landing lead raised after round 10.
The five round-13 return premises are DERIVED from the adopted Fixed10 predicates (AspisDepositRows14.lean); none
remains. The refuted request target is replaced by its proved one-unit instance.
What the result is still RELATIVE to, in full:
 1. the Closed computation targets not yet proved (POOL-HASH round 3 is on the tree append, prepare-append and
    codecs);
 2. adopted rows: Fixed10 and owner decision 18 November item 11 (chunk iterator totality);
 3. ONE unadopted proposition, PubkeyBytesTotality14: for every key, Pubkey.to_bytes returns 32 bytes;
 4. explicit domain conditions: pool and Token distinct; eight distinct supplied keys; account 7 is the Token program;
    nonzero master, mint and Token keys and four nonzero bindings; and dataHandlesDistinct14 and
    refGuardsDistinct14: the eight supplied accounts have pairwise distinct data cells and borrow guards. The last
    two are stated, not derived from distinct keys; master_lane_handles14 shows the master and lane cells must
    differ, because they must hold images of different lengths.
This is NOT a satisfier of DepositLayer1Statement10 yet, and no clause of that statement is proved. When items 1 and
3 are discharged and item 4's handle conditions are justified, it is one.
No suspension is lifted. Status: target not yet established.

## Round 15

Consumer: Layer 2, through `deposit_layer2_plug11`.
Answer (3): handler success holds relative to the retained rows and Obs,
and Obs is consistent. Every Closed computation hypothesis is discharged.

`relative_whole_and_consistent15`
(`AspisDepositRelativeWitness15.lean:58`) preserves round 14's complete
statement with `closed : Closed14` removed. `closed_targets15` supplies all
nine members from POOL-HASH theorems. The fixed-table instance
`fixed_empty_chain15` and corrected amount-one wire instance
`request_wire_decodes15` compile too. The refuted arbitrary-table and
wide-request propositions are not retained as hypotheses.

Remaining classes: adopted `Fixed10` and owner decision 18 November item 11;
candidate row A `PubkeyBytesTotality14`; candidate row B
`dataHandlesDistinct14` / `refGuardsDistinct14`; the unchanged program/key
and nonzero-binding domains. The same conditional S2 carried-cell/clone
rows and primitive `Obs14` observations remain explicit in the conclusion.
Their independent finite check is preserved. No unconditional deployed
observation or Layer 1 clause is established.

One new module compiles in X21, attempt `BFIX15-relative-witness-01`:
exit 0, wall 0:01.60, peak RSS 4,734,212 KiB, swap 0, MemoryHigh 6 GiB,
MemoryMax 8 GiB, MemorySwapMax 0. All four theorem axiom outputs were
printed; the final closure contains the three standard logical axioms and
52 pinned emitted declarations mapped individually to their rows.
Accepted earlier proofs and receipts were reused without unchanged replay.

The [round record](BORROW-FIX-ROUND15-20261118.md) gives full before/after
statements, every remaining hypothesis by class, domain corrections and
[receipts](BORROW-FIX-ROUND15-20261118-evidence/COMPILES.json).
No suspension is lifted. Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND15-20261118-evidence/LANDING.json).

## Lead review of round 15: every computation hypothesis of the deposit witness discharged (soundness lead, session zk-a9, 19 November 2026)

Accepted. One new module, clean in X21 (1.6 s, peak 4.7 GiB, no swap); landing check exits 0.
Consumer, named first: Layer 2 through deposit_layer2_plug11.
relative_whole_and_consistent15 (AspisDepositRelativeWitness15.lean:58) is round 14's witness with its Closed
hypothesis removed: all nine members are now POOL-HASH theorems (closed_targets15), with the emitted fixed table and
the one-unit amount where the corrected forms apply. Conclusion unchanged: the five handler stages, HandlerSuccess10
and the whole round-10 antecedent for one execution, with ObsConsistent13 proved before Obs14 is assumed.
Remaining relative to: adopted rows (Fixed10; item 11), candidate rows A (key bytes) and B (distinct data and borrow
state per distinct address), both with the owner; the stated domain conditions; and the primitive SDK observation set
Obs14, which is consistent but whose existence for a deployed execution is the runtime's, by the adopted rows.
This is the satisfier the deposit's Layer 1 statement needed, relative to those; once the owner answers A and B, the
only premises left are adopted rows and the observation boundary. Next: the Layer 1 statement itself, clause by
clause. No Layer 1 clause is proved yet; no suspension is lifted.
Status: target not yet established.

## Round 16

Consumer: Layer 2 through `deposit_layer2_plug11`, with corrected consumer
`deposit_layer2_plug16`. Answer (3): handler success holds relative to the
retained rows and Obs, and Obs is consistent.

All requested clauses were reached. Depth, vault PDA, each Token instruction
operand/equality, SourceSites, scoped receipts, and RootSuccess, Endpoints4,
Nested4, TokenEffects4 and Scope4 compile from the same unchanged antecedent.
`Frames4` is false from that antecedent: `frame_counter16` preserves all its
source/SDK facts and entry state while changing the unlinked physical
lane/page lengths so the write guards fail. `round15_counterexample16`
applies this construction to the exact round-15 relative witness and preserves
its independent observation check.

`frames16` proves the corrected clause under named
`WritePhysicalAdmission16`, the three writes' numeric guards at their physical
pre-states. `deposit_layer1_16 : Statement16` retains the entire original
conclusion with that added RT admission target; the old statement is unchanged.
The corrected Layer 2 plug compiles to the same single-transaction conclusion.
The admission target is not claimed discharged or adopted by its name; deriving
it from the RuntimeCpi unpassed-account frame and source bounds, and adding it
to the joint witness, remains the exact blocker.

[Round record](BORROW-FIX-ROUND16-20261118.md),
[short receipts](BORROW-FIX-ROUND16-20261118-evidence/COMPILES.json), and
[full statements](BORROW-FIX-ROUND16-20261118-evidence/STATEMENTS.md).
Twenty-four modules and 42 theorem declarations have clean exact-source X21
evidence; no unchanged compile was rerun. No suspension is lifted.
Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND16-20261118-evidence/LANDING.json).

## Lead review of round 16: the deposit Layer 1 statement, all clauses but one proved; Frames4 needs the unpassed-account frame (soundness lead, session zk-a9, 19 November 2026)

Accepted. 24 new modules, clean in X21; landing check exits 0.
Consumer, named first: Layer 2 through deposit_layer2_plug11; the corrected statement is consumed by
deposit_layer2_plug16, which compiles.
Proved from the UNCHANGED round-10 antecedent, each as its own theorem: depth = 1; the vault PDA derivation; the
complete TransferChecked instruction and its program id, source, mint, vault, authority and amount; SourceSites10;
scopedReceipts16; and five of the six physical clauses: RootSuccess, Endpoints4, Nested4, TokenEffects4, Scope4.
FINDING: Frames4 does NOT follow from the antecedent (frame_counter16; statement10_false16, against round 15's
witness). The antecedent constrains the Token call only through the two copies and the amount effect, so a physical
trace in which the Token call alters the lane and page accounts (which it was not passed) satisfies every hypothesis
and breaks the frame clause. DepositLayer1Statement10 as stated is therefore false; Statement16 adds one premise,
WritePhysicalAdmission16, and with it the whole conclusion is proved and the Layer 2 plug compiles.
The missing fact is already an adopted row: RuntimeCpi, "a CPI changes no account it is not passed as writable
(read-only and unpassed accounts are untouched)" (trust rows R:131). The settlement passes accounts 4, 3, 6, 5, 7;
the lane (1) and page (2) are unpassed. So the next round derives WritePhysicalAdmission16 from that adopted row at
this one occurrence (no new trust), and extends the joint witness to Statement16.
No suspension is lifted. Status: target not yet established.


## Round 17

Consumer: Layer 2 through `deposit_layer2_plug11`; the proved corrected consumer is `deposit_layer2_plug17`.
Answer (3): Statement17 is a COMPLETE Layer 1 theorem for ExistingSamePage deposit relative to adopted rows, the stated domain and observation boundary; its complete joint satisfier retains candidate rows A/B with the owner. No suspension is lifted.

`write_physical_admission17` derives all three physical write-guard triples from the successful emitted checks, carried/entry read linkage, the adopted RuntimeCpi unpassed-account frame at this one Token CPI, and the preceding writes. `Statement17` replaces the round-16 admission hypothesis with that occurrence frame and preserves the entire original conclusion. `deposit_layer1_17` and its Layer 2 plug compile.

`witness_token_frame17` proves the frame on the same physical trace independently of SDK observations. `relative_whole_and_consistent17` extends the round-15 joint witness to the exact strengthened antecedent while preserving its independent finite observation check, candidate A/B, domains and conditional Obs14 boundary. No Closed computation or write-admission hypothesis remains.

Eight new modules and eleven theorem declarations have exact-source X21 receipts. All final axiom outputs use only the permitted logical axioms and the same 52 mapped pinned emitted declarations. The owner disposition of A/B and explicit lead review of this complete theorem plus joint satisfier are required before any VAULT-CONS lift for the covered kind; other execution kinds and the named re-establishments remain out of scope.

[Round record](BORROW-FIX-ROUND17-20261118.md), [receipts](BORROW-FIX-ROUND17-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND17-20261118-evidence/STATEMENTS.md).

Status: target not yet established.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND17-20261118-evidence/LANDING.json).

## Lead review of round 17: a complete Layer 1 theorem for the ExistingSamePage deposit, relative to adopted rows and candidate rows A and B (soundness lead, session zk-a9, 19 November 2026)

Accepted. Eight modules, clean in X21; landing check exits 0.
Consumer, named first: Layer 2. deposit_layer2_plug17 compiles: Statement17 (as hypothesis) plus the named
transaction-level facts give PhysicalTransaction and the Layer 2 inequality for a one-deposit transaction.
deposit_layer1_17 : Statement17 is PROVED. Its antecedent is the round-10 antecedent plus ONE occurrence of the
adopted RuntimeCpi unpassed-account clause (R:131: "a CPI changes no account it is not passed as writable (read-only
and unpassed accounts are untouched)"), contracts/RuntimeCpi_unpassedAccountsAt17.lean, applied once at this
execution's one Token CPI (TokenFrame17), with no physical state universally quantified. lane_page_unpassed17 proves
the lane and page are not among the call's passed account infos [a4, a3, a6, a5, a7], from the eight-distinct-keys
domain. The landing lead also asked that this be shown against the emitted TransferChecked account list: the infos
list is what the runtime row speaks about, and round 16's transferChecked16 fixes the instruction's metas as
source, mint, vault, authority; neither includes the lane or page. Its conclusion is the whole round-10 conclusion.
The joint witness is extended to Statement17's antecedent.
What it rests on, in full: adopted rows (Fixed10; item 11; RuntimeCpi's unpassed-account clause; the entry, borrow,
copy, amount, write and stack-height rows of round 10); candidate rows A and B in the joint witness (with the owner);
the stated domain conditions; the primitive observation boundary, which is finite-consistent but whose existence for a
deployed execution rests on the adopted join, not on a theorem.
This is the first complete per-execution fund-safety theorem since the suspensions of 18 November, for one execution
kind (ExistingSamePage deposit). The VAULT-CONS suspension for this execution kind can be lifted when the owner has
answered rows A and B; it is NOT lifted by this review. Other execution kinds (fresh page, rollover, withdrawal,
transfer) and the other suspended lanes are untouched.
Status: target not yet established.


## Round 18

Consumer: Layer 2 through `deposit_layer2_plug11`. Answer (3): statement-level one-withdrawal and deposit-then-withdrawal plugs compile, with a strictly positive debit. Withdrawal vacuity is not decided: the whole-handler success member of WithdrawAntecedent18 is unmet on one common constructed tuple; the exact checkpoint/registry frontier and sufficient stage list are recorded.

The installed RuntimeCpi occurrence form now uses instruction metas, because the callee receives the metas and infos may contain extras. `deposit_layer1_17m : Statement17m`, its Layer 2 plug and joint relative witness compile. The latter also returns derived WritePhysicalAdmission16, preserving the independent observation check and candidate A/B boundary.

`WithdrawLayer1Statement18` is a proposition for SamePage terminal Withdrawal with a program-owned zero marker and a verifier invocation with no descendant CPI. Its successful-root clauses and signed instruction/PDA/debit values are explicit. `deposit_then_withdraw_proved_consumer18` uses the proved deposit correction and the withdrawal proposition as hypothesis, then applies layer2_proved7 to both transactions. No withdrawal clause is proved.

The initial request-computation target omitted the anchor capacity and is refuted by a compiled InvalidAnchorSequence instance at 1048577. The separate corrected target adds the cap. Next-lane update is explicitly row-relative to opaque Option-U64 equality. A finite read/cell/clone table check compiles, but full registry/PDA/SHA/return-data compatibility and emitted handler success remain open. Work continued after the finding.

[Round record](BORROW-FIX-ROUND18-20261118.md), [receipts](BORROW-FIX-ROUND18-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND18-20261118-evidence/STATEMENTS.md), [observation frontier](BORROW-FIX-ROUND18-20261118-evidence/EXTERNAL-SITES.md).

No suspension is lifted. Status: target not yet established.

landing check exits 0.

## Lead review of round 18 (partial): metas correction done; the withdrawal statement and its plugs compile; withdrawal vacuity not decided (soundness lead, session zk-a9, 19 November 2026)

Accepted as a partial round. Sixteen modules, clean in X21; raised limits none; landing check exits 0.
Consumer, named first: Layer 2. The plugs compile for one withdrawal and for deposit then withdrawal, with a strictly
positive debit.
Metas correction (the landing lead's point): the occurrence clause is now stated over the instruction's METAS (new
contract file; the round-17 file stays); Statement17m is proved from it, with the admission derived and the deposit
joint witness extended. This closes the infos-versus-metas link recorded as open at round 17's landing.
Withdrawal: the emitted debit is the terminal handler (process_pair_forest_terminal_v1, ASQ8 route; the wallet's
builder at the pin uses it). WithdrawLayer1Statement18 is stated as a PROPOSITION (17 accounts; a read-only verifier
call, one signed Token call, four writes). Not proved; no clause proved.
Findings: the first withdrawal request target was too wide (an anchor sequence of 1,048,577 is rejected;
bad_anchor_rejects); an Option-U64 equality is opaque and now taken under its row (poolOptionU64Eq18). The whole-handler
vacuity question is NOT decided: the first unjoined boundary is the retained checkpoint (one 192-byte image whose
bindings agree with this same request and entry tuple, and whose stored-bump CREATE returns account 1).
No suspension is lifted. Status: target not yet established.

## Round 19

Consumer: Layer 2 through `deposit_layer2_plug11`; withdrawal's existing consumer is `withdraw_layer2_with_debit18`.
not decided — the retained checkpoint is now joined, and the next missing positive composition is `SamePageLayoutBoundary19` at the terminal handler's bumped current-page validation inside marker preparation.

`relative_load_and_consistent19` selects one 17-account tuple's key representations before Obs, then its request/master/checkpoint/lane images. It proves the actual emitted load relative to four named plain computation targets and primitive observations, with an independently proved `ObsLoadConsistent19` for that exact prefix. Checkpoint master/deployment/sequence/root bindings agree with the SAME request; its stored-bump CREATE returns account 1. The lane's repeated borrows use the same guard/release/image. Background images of the other roles are supplied and retained.

The complete handler and WithdrawAntecedent18 remain unproved. Necessary-condition theorems identify the exact role-3 page validation required next; marker preparation, registry/verifier transport, signed settlement, writes and final return are not yet composed. The whole-handler observation set and its full ObsConsistent result are not claimed. The METAS Token clause remains the installed round-18 antecedent; there is no constructed withdrawal Token occurrence yet.

[Round record](BORROW-FIX-ROUND19-20261118.md), [receipts](BORROW-FIX-ROUND19-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND19-20261118-evidence/STATEMENTS.md).

No suspension is lifted. Status: target not yet established.

landing check exits 0.

## Lead review of round 19 (partial): the withdrawal load succeeds relative, with the checkpoint joined; vacuity still undecided (soundness lead, session zk-a9, 19 November 2026)

Accepted as a partial round. Six modules, clean in X21; checker: "raised limits: none"; landing check exits 0.
Consumer, named first: Layer 2 through withdraw_layer2_with_debit18 (round 18). Nothing new feeds it yet.
Vacuity answer: NOT DECIDED. relative_load_and_consistent19: on ONE common 17-account tuple, the retained checkpoint
(a 192-byte image with the same master and deployment binding, sequence 1, the request's anchor root) is joined to
the same request, master, entry lane and stored-bump CREATE, and the complete emitted withdrawal LOAD succeeds,
relative to named computation targets (ClosedLoad19) and an explicit observation list, with a finite consistency proof
for exactly those load observations. The images are the actual encoder outputs, reusing the POOL-HASH codecs.
Stopped at: marker preparation, validate_lane_current_page; the missing composition is SamePageLayoutBoundary19 for
the same tuple. Whole-handler success, the full antecedent and full observation consistency remain open.
Rows: candidate row C (Option-U64 equality, "Comparing two optional whole numbers for equality never fails and gives
the right answer.") was put to the owner by the landing lead and is NOT yet adopted; A and B likewise.
No suspension is lifted. Status: target not yet established.

## Round 20

Consumer: Layer 2 through `deposit_layer2_plug11`; withdrawal's existing consumer is `withdraw_layer2_with_debit18`.
not decided — the exact missing positive composition is `MarkerConsumptionBoundary20` at marker consumption/address planning, on the same corrected tuple.

`relative_layout_and_consistent20` reuses `relative_load_and_consistent19` unchanged and joins the actual current-page validator and full SamePage layout, with independent `ObsLoadConsistent19` and `ObsLayoutConsistent20`. The 8256-byte page uses the loaded lane's root and the existing POOL-HASH codec. Stored-hint CREATE returns account 3; the checkpoint/request/master bindings and account-1 CREATE are retained.

A conditional diagnostic proves round 19's shared executable-loader metadata cannot pass both payer/System and Token prechecks when native and BPF loader identities differ. `Accounts20` corrects System/payer owners while preserving every supplied key and data handle. Load locality and transport, the corrected payer check and the program-owned zero-marker classifier compile. Work continued after the finding; the final joint layout result uses the corrected tuple.

The marker SHA/packed-seed/UTF8/create_with_seed composition remains unjoined. The local marker classifier is not a successful marker plan. Prepare, verifier transport, signed settlement, writes, HandlerSuccess, the whole WithdrawAntecedent18 and full-handler observation consistency remain open. The adopted METAS Token frame and deposit WritePhysicalAdmission16/joint witness from round 18 are reused with their accepted receipts.

[Round record](BORROW-FIX-ROUND20-20261118.md), [receipts](BORROW-FIX-ROUND20-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND20-20261118-evidence/STATEMENTS.md).

No suspension is lifted. Status: target not yet established.

landing check exits 0.

## Lead review of round 20 (partial): current page and SamePage layout joined; vacuity still undecided at marker consumption (soundness lead, session zk-a9, 19 November 2026)

Accepted as a partial round. Ten modules, clean in X21; checker raised-limits line, verbatim:
"raised limits: [('set_option maxHeartbeats 400000 in', 2)]": two DECLARATION-scoped options in
AspisWithdrawUnique20.lean, each with the comment "The bounded row traverses seventeen symbolic key positions; no
byte or hash reduction" (the 17-account uniqueness scan, one symbolic row per position). Accepted as scoped and
explained; no file-level option.
Consumer, named first: Layer 2 through withdraw_layer2_with_debit18; nothing new feeds it. Vacuity: NOT DECIDED.
Proved, on the same tuple: relative_layout_and_consistent20: round 19's load transported to corrected entry
metadata, the actual current-page validation (the 8,256-byte page with the loaded lane root, via POOL-HASH's page
decoder), the 17-key uniqueness scan, and the complete SamePage layout; independent consistency of the prefix
observations.
Finding (conditional): round 19's choice of a shared loader for the System program contradicts the payer/System
precheck under the adopted key-equality row and the observed loader constants (shared_loader_no_joint20); corrected
metadata used from here on. It is a defect of the witness's choice, not of the code.
Stopped at: marker consumption (plan_pair_forest_nullifier_marker_consumption_v1, the marker address by SHA-256,
UTF-8 and create_with_seed): MarkerConsumptionBoundary20 open.
Candidate rows A, B and C remain with the owner, not adopted. No suspension is lifted.
Status: target not yet established.


## Round 21

Consumer: Layer 2 through `deposit_layer2_plug11`; withdrawal consumer `withdraw_layer2_with_debit18`.
not decided — `VerifierContinuationBoundary21` at actual terminal dispatch and `verify_terminal_v1` remains unproved on the common tuple.

`relative_prepare_tail21` reuses `relative_layout_and_consistent20` unchanged, joins the actual marker SHA/packed ASCII/UTF8/create_with_seed plan, Token plan and complete marker preparation, and proves signed settlement, all four writes and a METAS-form Token child frame relative to primitive tail observations for an arbitrary supplied verified value. The same 17-account tuple, retained checkpoint bindings/account1 CREATE and real image widths are preserved. The verified value is not constructed by a successful verifier call. HandlerSuccess and the whole WithdrawAntecedent18 remain open.

Independent prefix consistency and `obs_consistent21` compile, including returned-byte inverse/zero compatibility, repeated reads, FIND/CREATE alignment and equal comparison answers. The latter is a conditional finite-table schema, not a completed reachable full-handler observation set. Local registry/verifier-precheck and allocation consistency results do not join their premises on the common execution.

Two necessary Option-U64 equality occurrences compile: next-lane and late statement encoding, both `(some 2, some result.next_pair_index)`, requiring true. Their answers agree; no conflict is proved. Candidate C remains proposed and unadopted, as do A/B. The exact missing continuation, all premises, stage limitations and receipt references are in the [round record](BORROW-FIX-ROUND21-20261118.md), [statements](BORROW-FIX-ROUND21-20261118-evidence/STATEMENTS.md) and [receipts](BORROW-FIX-ROUND21-20261118-evidence/COMPILES.json).

The accepted deposit WritePhysicalAdmission16 and joint witness from round18 are reused. No suspension is lifted. Status: target not yet established.

landing check exits 0.

## Lead review of round 21 (partial): marker, Token settlement, writes and the METAS frame joined; the verifier continuation is the last gap (soundness lead, session zk-a9, 19 November 2026)

Accepted as a partial round. Eighteen modules, clean in X21; checker: "raised limits: none"; landing check exits 0.
Consumer, named first: Layer 2 through withdraw_layer2_with_debit18; nothing new feeds it yet. Vacuity: NOT DECIDED.
On the SAME 17-account tuple, real widths (request 320 + 4 hint bytes, master 384, checkpoint 192, lane 768, page
8,256, marker 208, mint 82, Token images 165): the marker address and consumption (SHA-256 input, packed ASCII seed,
UTF-8, create_with_seed to key 4); the Token plan and the complete prepare_terminal_marker_v1; the signed Token
settlement (clones in order 12, 11, 13, 14, 15; vault 1 to 0, destination 0 to 1; delta check); the four writes;
the METAS-form Token frame (only vault and destination change); finite-table consistency of those observations.
Open: VerifierContinuationBoundary21: terminal dispatch and verify_terminal_v1 on the common tuple (the verifier CPI,
its authentication and the decoding of its return), then handler return. Ruling for the next round: the verifier is a
SEPARATE Aspis execution; inside the Pool's Layer 1 its CPI is one occurrence of the adopted CPI contract, and the
bytes it returns are an observation of that one call (environment-dependent, taken once), NOT a claim that the
verifier accepted for a reason. Its correctness is the verifier's own Layer 1 and the join, not this witness.
Candidate rows A, B, C remain with the owner, not adopted. No suspension is lifted.
Status: target not yet established.

## Round 22

withdrawal handler success holds relative to Closed and Obs, and Obs is consistent

`relative_whole_and_consistent22c` completes the common 17-account relative witness, whole `WithdrawAntecedent18`, checkpoint stored-bump CREATE to account1, and independent full finite observation/row check. One readonly verifier invoke/read observation exposes its registered callee, exact instruction/metas, outcome and reported return program/bytes. New Statement22 preserves Statement18 and its compiled Layer2 consumer plug. Statement22 itself and thirteen Closed computation targets remain unproved.

The old canonical-only authenticated lane encoder target is refuted by a compiled first-cell rejection. Work continued with the explicit positive-index/frontier-shape corrected target; the final corrected witness compiles. Owner decisions12–14 adopt former rows A/B/C. Deposit admission/joint receipts are reused unchanged. No suspension is lifted.

[Round22 record](BORROW-FIX-ROUND22-20261118.md), [receipts](BORROW-FIX-ROUND22-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND22-20261118-evidence/STATEMENTS.md).

Status: target not yet established.

landing check exits 0.

## Lead review of round 22: the withdrawal handler succeeds on one execution, relative to named targets and a consistent observation set (soundness lead, session zk-a9, 19 November 2026)

Accepted. Twenty modules, clean in X21; checker raised-limits line, verbatim:
"raised limits: [('set_option maxHeartbeats 400000 in', 2)]": declaration-scoped, each commented "This declaration
composes thirteen symbolic targets with seventeen-account tables; it performs no concrete hash, tree or recurrence
reduction". Accepted as scoped and explained. Landing check exits 0.
Consumer, named first: Layer 2 through withdraw_layer2_with_debit22 (compiles for Statement22).
Vacuity answer: "withdrawal handler success holds relative to Closed and Obs, and Obs is consistent".
relative_whole_and_consistent22c (AspisWithdrawCoherentWitness22.lean:25): ONE common 17-account tuple at real widths;
load, layout, marker, preparation, registry and dispatch, the verifier call and decode, the terminal continuation
(verify_terminal_v1 succeeds), the signed Token settlement (vault 1 to 0, destination 0 to 1) and the writes, then
HandlerSuccess and the whole WithdrawAntecedent18, with ObsConsistent21 and allocation consistency proved
independently before the observations are assumed. So the handler-level vacuity does not occur for the withdrawal
either.
The landing lead's join conditions: WithdrawLayer1Statement22 keeps Statement18's antecedent and conclusion and ADDS,
as source-determined values, the registered verifier key, the instruction data, the seven read-only metas, the call
outcome, the ONCE-read return program (the verifier, key 9) and return bytes, and the allocation and decode tied to
them (verifier_invoke22: one combined invoke/read observation). statement22_to18 relates the two.
Finding: the old encoder target was false (compiled counterexample); continued with the corrected target.
Relative to: 13 named computation targets (Closed; to be discharged as for the deposit, by the POOL-HASH lane), adopted
rows (now including owner decisions 19 November items 12, 13, 14), the explicit tuple domains, and the finite
observation set. Statement22 itself is not yet proved; no clause is.
No suspension is lifted. Status: target not yet established.


## Round 23

Consumer: Layer 2 through `deposit_layer2_plug11`, corrected by `deposit_layer2_plug17m`. Answer (3): `relative_whole_and_consistent23` is Statement17m's joint witness under adopted rows, stated domains and the primitive observation boundary only. Item 12 cites the existing adopted PubkeyBytesTotality14. Item 13 is installed at this one invocation; its distinct-key clauses prove dataHandlesDistinct14 and refGuardsDistinct14 before Obs14, removing both as supplied no-alias domains. The exact predecessor conclusion, independent ObsConsistent13 and derived WritePhysicalAdmission16 are preserved.

Three new modules compile once in X21, exit 0; no raised limits. The final axiom closure is the same permitted logical axioms and 52 mapped pinned emitted declarations. Accepted admission, complete Layer 1 and consumer receipts are reused. The record states the precise ExistingSamePage-only VAULT-CONS review scope and the one-deposit transaction plug; other execution kinds, P1-ACC, STATE-RAW, VAULT-CONFIG and corrected failed-transaction installation remain out of scope. No suspension is lifted.

[Round record](BORROW-FIX-ROUND23-20261118.md), [receipts](BORROW-FIX-ROUND23-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND23-20261118-evidence/STATEMENTS.md), [axioms](BORROW-FIX-ROUND23-20261118-evidence/AXIOMS.md).

landing check exits 0.

Status: target not yet established.

## Lead review of round 23 and acceptance of the ExistingSamePage deposit result (soundness lead, session zk-a9, 19 November 2026)

Accepted. Three modules, clean in X21; checker: "raised limits: none"; landing check exits 0.
Consumer, named first: Layer 2 through deposit_layer2_plug17m.
The lead read in full the item-13 occurrence contract
(contracts/EntryAccountSeparation_poolAccountsAt23.lean): for the eight account infos of this ONE invocation and the
invocation's per-account borrow guards, distinct keys imply distinct data handles and distinct guards. That is item
13's text ("Each distinct account address handed to a program has its own data and its own borrow state; two different
addresses never share them") at one occurrence, and it says nothing about the same address listed twice. Accepted as
the encoding of item 13. dataHandlesDistinct14 and refGuardsDistinct14 are derived from it and the eight distinct
keys; PubkeyBytesTotality14 is item 12, unchanged.
relative_whole_and_consistent23: the joint witness of Statement17m with no unadopted hypothesis left. Remaining:
adopted rows (Fixed10; owner decisions 18 November item 11 and 19 November items 12 and 13; the RuntimeCpi METAS-form
unpassed-account clause and the round-10 entry, borrow, copy, amount, write and stack-height rows), the stated domain
conditions (distinct keys, branch and Token domains), the accepted depth observation and runtime identification, and
the primitive observation boundary (finite-consistent; its existence for a deployed execution rests on the adopted
join).
LEAD ACCEPTANCE, as the record requires before any lift: the lead accepts deposit_layer1_17m : Statement17m together
with relative_whole_and_consistent23 as the complete Layer 1 theorem and joint satisfier for the ExistingSamePage
deposit at pin 25693841f3e, and recommends that the owner lift the VAULT-CONS suspension for exactly the scope in the
round-23 record: the ExistingSamePage deposit execution kind; the one-transaction consequence deposit_layer2_plug17m
(one committed transaction whose sole root is this deposit, one Pool invocation in the full tree, with the named
transaction facts), concluding the solvency inequality for that transaction. Everything else stays suspended:
fresh-page deposit, rollover, withdrawal, transfer; transactions with other root instructions; P1-ACC, STATE-RAW,
VAULT-CONFIG; the corrected failed-transaction relation. The lift is the owner's decision; this review does not lift
anything.
Status: target not yet established.


## Round 24

Consumer: Layer 2 through `deposit_layer2_plug11`; the withdrawal consequence is `withdraw_layer2_with_debit24`. Answer (3): Statement24 and its joint witness compile. Source values and all six physical clauses are proved separately from WithdrawAntecedent18 under the candidate `poolThenSomeUsize24` std equation. The V1-entry registration clause additionally has the explicit candidate legacy-policy restriction, derived for the same joint witness. The unrestricted V1-only registration claim remains open.

WritePhysicalAdmission24 is derived from the emitted fit checks, carried entry lengths and the already adopted METAS/read-only frames at both CPI sites. No physical conclusion is an extra premise. `withdraw_layer1_18_24` proves Statement18 under the candidate std equation alone; `withdraw_layer1_24` proves Statement24. `relative_whole_and_consistent24` retains round 22's Closed22c and finite-consistent observation boundary and includes the entire Layer 1 conclusion for its same root. The Layer 2 plug concludes the same physical transaction, solvency inequality and positive debit as the round-22 consumer.

Forty-seven new Lean sources have clean exact-source X21 receipts; the final import audit exits 0. No limits were raised. The new std equation is a candidate, not an additional adopted owner decision. Other execution kinds, P1-ACC, STATE-RAW, VAULT-CONFIG and corrected failed-transaction installation remain out of scope. No suspension is lifted.

[Round record](BORROW-FIX-ROUND24-20261118.md), [receipts](BORROW-FIX-ROUND24-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND24-20261118-evidence/STATEMENTS.md), [premises](BORROW-FIX-ROUND24-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND24-20261118-evidence/AXIOMS.md).

landing check exits 0.

Status: target not yet established.

## Lead review of round 24: the withdrawal Layer 1 statement proved, under one candidate std row and one configuration restriction (soundness lead, session zk-a9, 21 November 2026)

Accepted. 47 modules, clean in X21; checker: "raised limits: none"; landing check exits 0.
Consumer: Layer 2; the debit plug compiles for Statement24.
withdraw_layer1_24 : Statement24 is PROVED: every source-determined value (signed Token instruction and its fields,
vault and authority PDAs with seeds, the debit amount, the registered verifier key, the verifier instruction and seven
read-only metas, the call outcome, the once-read return program and bytes, the receipt) and all six physical clauses,
with write admission derived; the joint witness relative_whole_and_consistent24 covers the whole antecedent.
Two premises remain and are NOT adopted:
 1. poolThenSomeUsize24, a universal return equation for Rust core bool::then_some at usize: a candidate std row
    (candidate row E). Plain wording for the owner: "Turning a true/false value into an optional value never fails."
 2. a legacy-mode (V1) registry restriction, needed for the registered-verifier clause only; proved for the witness's
    registry, but the emitted authentication also has a V2 branch, so unrestricted registration is open. The physical
    result and the Layer 2 consumer do not need this clause.
Also: the witness's registry image must have a nonzero activation delay (POOL-HASH round 4 finding).
VAULT-CONS status: owner decision item 17 lifted it for the ExistingSamePage one-deposit transaction only; the
withdrawal stays suspended until row E is answered and the registry and V2 questions are settled.
From round 25 the worker passes are Claude Sonnet subagents.
Status: target not yet established.

## Round 25

Consumer: Layer 2 through `deposit_layer2_plug11`; the withdrawal consequence is `withdraw_layer2_with_debit25`. Answer (3): lifting VAULT-CONS for the withdrawal, once candidate row E is answered, would cover the withdrawal execution kind at pin 25693841f3e: `withdraw_layer1_25 : Statement25` with its six physical clauses, the signed Token instruction, the registered verifier key on both authentication branches and the once-read return, and the one-transaction consequence (sole root, one Pool invocation, the named transaction facts) concluding PhysicalTransaction, SolvencyConclusion4 and a positive debit; not other root instructions, other execution kinds, the verifier's own acceptance, or a V2-mode joint satisfier.

`relative_whole_and_consistent25` is round 24's joint witness with the thirteen Closed22c computation targets discharged by the POOL-HASH theorems and a nonzero activation delay in the registry image (round 4 showed the delay-zero image does not decode). `Statement25` drops the legacy-mode restriction: the V2 authentication branch is proved to give a decoded V2 entry in account 8 with the registered program, and the clause is the two-branch `RegisteredProgram25`. The old V1-entry form is not implied on the V2 branch and is replaced, not refuted. The witness registry is still in the V1 mode. Candidate row E (`poolThenSomeUsize24`) is the only premise of the withdrawal result no owner decision covers. One declaration-scoped heartbeat limit (800000) with its reason. Nine new modules, clean in X21.

[Round record](BORROW-FIX-ROUND25-20261118.md), [receipts](BORROW-FIX-ROUND25-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND25-20261118-evidence/STATEMENTS.md), [premises](BORROW-FIX-ROUND25-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND25-20261118-evidence/AXIOMS.md).

No suspension is lifted. Out of scope: other execution kinds; P1-ACC, STATE-RAW, VAULT-CONFIG; the corrected failed-transaction relation.

landing check exits 0.

Status: target not yet established.

## Lead review of round 25: withdrawal witness on proved computations; V2 registry branch proved; Statement25 (soundness lead, session zk-a9, 21 November 2026)

Accepted. Nine modules, clean in X21 (first round run by a Sonnet subagent worker, per the owner's 21 November
direction); landing check exits 0; checker raised-limits line, verbatim:
"raised limits: [('set_option maxHeartbeats 800000 in', 1)]": one declaration-scoped option on relative_coherent25,
commented as composing the twelve proved targets, the registry domain theorem and seventeen-account tables with no
concrete hash, tree or recurrence reduction (round 22's form needed 400000). Accepted as scoped and explained.
Consumer, named first: Layer 2 through withdraw_layer2_with_debit25.
relative_whole_and_consistent25: the withdrawal joint witness with NO Closed22c hypothesis (POOL-HASH round 4's
proved targets) and a nonzero registry activation delay. The V2 authentication branch is proved
(authenticate_v2_entry25 ... RegisteredProgram25), so Statement25 drops the legacy-mode restriction, and
withdraw_layer1_25 : Statement25 is PROVED; statement25_to18 relates it to the earlier statements.
Still open: candidate row E (poolThenSomeUsize24, "Turning a true/false value into an optional value never fails.")
is the ONLY premise no owner decision covers; the joint witness is built in V1 mode only (no V2-mode satisfier; the
theorem covers both branches, the witness exercises one).
The record states the withdrawal VAULT-CONS lift scope, mirroring round 23's deposit scope. Not lifted; it needs row E.
Status: target not yet established.


## Round 26

Consumer: Layer 2 through `deposit_layer2_plug11`; for the fresh-page modes the new tail is `layer2_of_local26` with `deposit_layer2_plug26_genesis` and `deposit_layer2_plug26_rollover`, over the targets `Statement26 .genesis` and `Statement26 .rollover`. Answer (3): FreshGenesis, not decided; FreshRollover, not decided. No relative witness was built for either mode; the exact site and the new observation and computation targets are listed in the record. Statement26 (ten accounts for genesis, eleven for rollover) is stated in the form of Statement17m with the antecedent classed; round 10's antecedent could not be reused (eight accounts, program-owned page, three-write body). The adopted METAS-form unpassed clause is taken once at every CPI child (Token call and System calls). New candidate row S, plain wording: "A call to the System program changes only the accounts named in that call, and the program makes no further calls." Compiled evidence that it is needed: a System child whose body writes the vault and restores it satisfies the adopted clause and violates the physical frame clause (`metas_clause_not_frames26`); the candidate row excludes it (`gap_tree_violates_S26`). Five new modules compile in X21, exit 0, no raised limits; axioms: the three permitted logical axioms and mapped pinned emitted declarations. No clause of Statement26 is proved. No suspension is lifted. Out of scope: other execution kinds; P1-ACC, STATE-RAW, VAULT-CONFIG; corrected failed-transaction installation.

[Round record](BORROW-FIX-ROUND26-20261118.md), [receipts](BORROW-FIX-ROUND26-20261118-evidence/COMPILES.json), [full statements](BORROW-FIX-ROUND26-20261118-evidence/STATEMENTS.md), [premises](BORROW-FIX-ROUND26-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND26-20261118-evidence/AXIOMS.md).

landing check exits 0.

Status: target not yet established.

## Lead review of round 26 (partial, Sonnet worker): the two fresh-page deposit modes stated and plugged; a System-call frame gap; candidate row S (soundness lead, session zk-a9, 21 November 2026)

Accepted as a partial round. Five new modules, clean in X21; checker exit 0; its raised-limits line lists round 25's
one scoped option only; identifiers none.
Consumer: Layer 2; deposit_layer2_plug26_genesis and deposit_layer2_plug26_rollover compile from Statement26.
Statement26 .genesis (10 accounts) and .rollover (11 accounts) are STATED as targets; no clause proved. Round 10's
antecedent did not fit (eight accounts, program-owned page, three-write body).
Finding (metas_clause_not_frames26): the adopted METAS-form unpassed-account clause, applied at a System call, does
not give the vault frame: a System child whose body writes the vault and restores it satisfies the clause and breaks
Frames4. Proposed CANDIDATE ROW S (SystemBodies26), not adopted: "A call to the System program changes only the
accounts named in that call, and the program makes no further calls." It excludes that tree (gap_tree_violates_S26).
The lead recommends adoption (the System program is a native runtime program; its instructions write only their
named accounts and make no calls), to be put to the owner.
Vacuity: NOT DECIDED for either mode; no witness built. Next: the genesis witness with the program-owned zeroed
preparation, which makes no System call and does not need row S.
No suspension is lifted. Status: target not yet established.


## Round 27

Consumer: Layer 2 through `deposit_layer2_plug11`; for the genesis mode the tail is `layer2_of_local26` with `deposit_layer2_plug26_genesis`, over `Statement26 .genesis`. Answer (3): not decided. The relative joint witness for the genesis mode with the program-owned zeroed preparation was not built; no conflict among the clauses was found and none was refuted. Compiled this round: the genesis computation targets (the index-0 lane validates, encodes and decodes; the first-leaf append through the unchanged `PrepareAppendGoal12` gives leaf index 0, sequence 1 and a canonical root; the emitted `new_root_page_prefix_two_v1` returns the 128-byte header-and-two-roots prefix, given one `Pubkey.to_bytes` observation; the page after the write is the image `PageImage13` read by the proved page decoder), and the body shape: with the zeroed preparation there is no System call, and candidate row S holds of the entry body from `system ≠ token`, so it is not a premise in this mode. The exact next site is the ten-account tables and the Entry26 slice, then load, selection, plan, preparation, settlement, write and the handler composition, each listed in the round record. No hypothesis added; no suspension lifted. Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation.

[Round record](BORROW-FIX-ROUND27-20261118.md), [receipts](BORROW-FIX-ROUND27-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND27-20261118-evidence/LEAN-PATH.txt).

landing check exits 0.

Status: target not yet established.

## Lead review of round 27 (partial, Sonnet worker): genesis computation pieces; witness not built (soundness lead, session zk-a9, 21 November 2026)

Accepted as a partial round. X21 clean; checker exit 0; raised-limits line lists only round 25's scoped option.
Proved: the index-0 lane validates, encodes and decodes; the first-leaf append (via PrepareAppendGoal12) gives index 0,
sequence 1, canonical root; the 128-byte two-root genesis prefix; the page after the write equals PageImage13; with the
program-owned zeroed preparation the body has NO System call, and candidate row S holds of it from system /= token
(system_bodies26_zeroed), so row S is not needed in this mode.
Vacuity: NOT decided; the witness stops at the ten-account tables and the Entry26 slice.
Process note: two concurrent workers shared one helper script in the session scratchpad and one overwrote it; from
round 28 each worker keeps its helpers in its own lane-and-round subdirectory.
Status: target not yet established.

## Round 28

Consumer: Layer 2 through `deposit_layer2_plug11`; for the genesis mode the tail is `layer2_of_local26` with `deposit_layer2_plug26_genesis`, over `Statement26 .genesis`. Answer (3): handler success holds relative to the adopted rows (`Fixed10`, `poolChunksM31_12`, item 12, the item 13 occurrence form for ten infos, `poolSystemTokenDistinct`), the stated domain conditions and the primitive observation list `Obs28`, and Obs28 is consistent. One ten-account tuple (lane at index 0, program-owned zeroed page, payer, System program) satisfies the emitted handler, the whole `Antecedent26 .genesis`, `CpiFrames26` and `SystemBodies26`; `genesis_whole_and_consistent28` (AspisGenesisWhole28.lean:19). The four load computation targets are instantiated by POOL-HASH theorems; the genesis lane and append by `genesis_lane_targets27`. No clause of the conclusion of `Statement26 .genesis` is proved. The System-call genesis preparation and the rollover mode are untouched.

[Round record](BORROW-FIX-ROUND28-20261118.md), [receipts](BORROW-FIX-ROUND28-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND28-20261118-evidence/LEAN-PATH.txt).

landing check exits 0.

Status: target not yet established.

## Lead review of round 28 (Sonnet worker): the FreshGenesis deposit handler succeeds, relative to adopted rows, with a consistent observation set (soundness lead, session zk-a9, 21 November 2026)

Accepted. Sixteen modules, clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Consumer: Layer 2 through deposit_layer2_plug26_genesis.
Vacuity answer: "handler success holds relative to the adopted rows, the domain conditions and Obs28; Obs28 is
consistent". genesis_whole_and_consistent28 (AspisGenesisWhole28.lean:19): one ten-account tuple, program-owned zeroed
preparation; load, selection, preparation, plan, settlement, write and handler success; the whole Antecedent26
.genesis, CpiFrames26 and SystemBodies26 hold on it; no Closed target remains (POOL-HASH theorems and round 27's
genesis targets). Rows used: Fixed10, item 11, item 12, item 13 at its ten-account occurrence
(contracts/EntryAccountSeparation_poolAccountsAt28.lean), and the existing SdkConstant row poolSystemTokenDistinct
(the System id and the pinned Token id differ; in the repository since 17 November). New domain condition pool /=
system (not in Antecedent26; to be added to the statement or derived).
Open: no clause of Statement26 .genesis is proved yet; the System-call genesis preparation and the rollover mode (row
S) are untouched. No suspension is lifted.
Status: target not yet established.


## Round 29

Consumer: Layer 2 through `deposit_layer2_plug11`; for the genesis mode with the program-owned page the tail is `layer2_of_local26` through `deposit_layer2_plug29`, whose Layer 1 input is the proved `deposit_layer1_29`. Answer (3): every clause of the conclusion of `Statement26 .genesis` is proved from the same antecedent for the program-owned zeroed preparation (`Statement29` = `Antecedent26 .genesis` plus the page-owner conjunct `PageProgramOwned29`, with `CpiFrames26`; `SystemBodies26` is not taken because no System call occurs). Depth, vault PDA, TransferChecked and its fields, SourceSites26, the receipt, RootSuccess, Endpoints4, Frames4 (the lane and page-prefix write guards derived from the emitted fit checks and the Token-call unpassed-account clause), Nested4, TokenEffects4 and Scope4 compile; no clause is false in this mode. `genesis_witness29` shows the round 28 tuple satisfies the restricted antecedent and `CpiFrames26`. The system-owned-page genesis case and the rollover mode are untouched and still need candidate row S.

[Round record](BORROW-FIX-ROUND29-20261118.md), [receipts](BORROW-FIX-ROUND29-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND29-20261118-evidence/LEAN-PATH.txt).

landing check exits 0.

Status: target not yet established.

## Lead review of round 29 (Sonnet worker) and acceptance of the FreshGenesis (program-owned page) deposit result (soundness lead, session zk-a9, 21 November 2026)

Accepted. 25 modules, clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
deposit_layer1_29 : Statement29 is PROVED: every clause of the Statement26 .genesis conclusion (depth, vault PDA,
TransferChecked and fields, SourceSites, receipts, RootSuccess, Endpoints4, Frames4, Nested4, TokenEffects4, Scope4)
from Antecedent26 .genesis restricted by PageProgramOwned29 (the page account's entry owner is the Pool, i.e. the
program-owned zeroed preparation; no System call) and without SystemBodies26. Frames4 uses the METAS-form clause at
the one Token call, with the write guards derived. No clause was false. genesis_witness29 shows round 28's witness
satisfies Statement29's antecedent; deposit_layer2_plug29 consumes the proved theorem.
LEAD ACCEPTANCE: deposit_layer1_29 with genesis_witness29 / genesis_whole_and_consistent28 is the complete Layer 1
theorem and joint satisfier for the FreshGenesis deposit with a program-owned, pre-zeroed page, relative to adopted rows
only (Fixed10; items 11, 12, 13 at its ten-account occurrence; RuntimeCpi METAS-form clause; SdkConstant
poolSystemTokenDistinct) and the domain conditions and observation boundary. The lead recommends the owner lift
VAULT-CONS for that scope: a committed transaction whose sole root instruction is one such genesis deposit, one Pool
invocation in the full tree, concluding the solvency inequality. Still suspended: the genesis case where the page is
created through the System program, rollover, withdrawal, transfer, multi-root transactions and sequences, and the
other lanes.
Status: target not yet established.


## Round 30

Consumer: Layer 2 through `deposit_layer2_plug11`; for the System-created rollover page the tail is `layer2_of_local26` through `deposit_layer2_plug30`. Answer (3): handler success holds relative to the adopted rows, the domain conditions, the named candidate premises and `Obs30`, and `Obs30` is consistent; `rollover_whole_and_consistent30` (AspisRolloverWhole30.lean). Every clause of the conclusion of `Statement26 .rollover` is proved for the System-call preparation (`deposit_layer1_30`) with row S (candidate, not adopted) and two further candidate premises, `ReadBack30` and `SysMetas30`. The program-owned rollover preparation is untouched.

[Round record](BORROW-FIX-ROUND30-20261118.md), [receipts](BORROW-FIX-ROUND30-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND30-20261118-evidence/LEAN-PATH.txt).

landing check exits 0.

Status: target not yet established.

## Lead review of round 30 (Sonnet worker): the FreshRollover deposit, every clause proved, relative to candidate premises (soundness lead, session zk-a9, 21 November 2026)

Accepted. 56 modules, clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Vacuity answer: handler success holds relative to adopted rows, domain conditions, the candidate premises below and
Obs30; ObsConsistent30 proved (rollover_whole_and_consistent30: eleven accounts, lane at index 255, current page with
256 filled roots, a System-owned next page created by one create_account call; the index-255 lane, 256-root page decode
and 96-byte prefix proved symbolically). deposit_layer1_30 proves every clause of the Statement26 .rollover conclusion
(Frames4 via the METAS clause at the Token call and row S at the System call); deposit_layer2_plug30 compiles.
Premises NOT covered by an adopted row, all to be reduced before any lift:
 - row S (SystemBodies26): candidate, with the owner;
 - ReadBack30 (the copy the helper reads back is the post-state of the new page after the last System call),
   SysMetas30 (the System call's metas are the payer and the new page) and SystemMetas30 on the witness's builder
   instruction: new candidates. The lead's reading: ReadBack30 should follow from the adopted RuntimeCpi copy-out row
   (state after a call is stated against its pre-state, copied out by value), and the metas facts from the emitted
   System instruction builder (argument-determined); they must be DERIVED, not adopted, if they can be;
 - PageSystemOwned30 (statement restriction: this is the System-created page case) and pool /= system (domain).
Finding stated but NOT compiled: without ReadBack30 the Frames4 page-write guard cannot be derived after a System call.
The counterexample must be compiled.
Not done: the program-owned rollover preparation.
Status: target not yet established.


## Round 31

Consumer: Layer 2 through `deposit_layer2_plug11`; for the System-created rollover page the tail is `layer2_of_local26` through `deposit_layer2_plug31`. Answer (3): `ReadBack30`, `SysMetas30` and `SystemMetas30` are no longer premises of the rollover deposit statement, and none is derivable from the adopted rows alone. `ReadBack30` follows (`readback_of31`) from an instance of the adopted copy-out row at the last System call plus the candidate source-occurrence fact `HelperLink31`; `SysMetas30` follows (`sysmetas_of31`) from `HelperLink31` plus the candidate SDK row `SystemBuilderAccounts31`, and so does `SystemMetas30` on the witness builder instruction (`systemMetas_of_builder31`). The four System builders are opaque externals of the emission, and `adopted_rows_leave_metas_open31` compiles that the adopted builder rows leave the metas bound open. The round 30 finding is compiled (`readback_finding31`): a trace satisfying `Antecedent26`, `CpiFrames26`, row S, `PageSystemOwned30` and `SysMetas30` with `ReadBack30` and `Frames4` false. `deposit_layer1_31` restates `deposit_layer1_30` without the three candidates; the remaining candidates are row S, `HelperLink31` and `SystemBuilderAccounts31`. `HelperLink31` holds on the round 30 witness trace (`helper_link_witness31`); one theorem for the joint witness of the new premise conjunction is not built.

[Round record](BORROW-FIX-ROUND31-20261118.md), [receipts](BORROW-FIX-ROUND31-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND31-20261118-evidence/LEAN-PATH.txt).

landing check exits 0.

Status: target not yet established.

## Lead review of round 31 (Sonnet worker): the rollover candidates reduced to two named facts; the counterexample compiled (soundness lead, session zk-a9, 21 November 2026)

Accepted. 64 modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Compiled: readback_finding31 (a trace satisfying Antecedent26, CpiFrames26, row S and SysMetas30 in which ReadBack30
and Frames4 both fail), so the read-back fact is genuinely needed. ReadBack30, SysMetas30 and SystemMetas30 are derived
(readback_of31, sysmetas_of31, systemMetas_of_builder31) from the adopted copy-out and clone rows plus two named facts:
HelperLink31 (the entry body's System calls, in order, carry exactly the instructions the helper builds) and
SystemBuilderAccounts31 (the account lists of the System instruction builders). deposit_layer1_31 and
deposit_layer2_plug31 compile without the three earlier candidates.
The lead's reading, to be CHECKED before either becomes a candidate row: both may already be covered. HelperLink31 is
the join statement's identification 4(c) ("the calls and writes it makes are e's, in e's order"); and the join
statement (line 110) puts the seven System instruction builders under the adopted SdkInstructionBuilders row
("produce the stated instruction bytes and metas, or abort on allocation failure"), with contract files already in the
repository (contracts/SdkInstructionBuilders_poolAllocate.lean, _poolAssign, _poolAllocateWithSeed, _poolAssignWithSeed,
_createWithSeedWritable and others). Round 32 derives them from those or states exactly what is missing.
Not built: one joint witness of the whole new premise conjunction. Lead's process note: the round-31 brief carried a
leftover paragraph from round 27; the worker correctly ignored it.
Status: target not yet established.

## Lead review of round 32 (Sonnet worker): the builder-metas gap located; HelperLink31 classified; the witness hypothesis OkOnlyAt32 rejected (soundness lead, session zk-a9, 21 November 2026)

Accepted with one rejection. 68 modules clean in X21; checker exit 0; "raised limits: none"; one unchanged recompile
made by mistake, first receipt cited.
(1) SystemBuilderAccounts31: none of the 13 SdkInstructionBuilders contract files states an account list (they give
the program id and a writable-meta bound). Layer 1 needs only the bound half, "no meta outside payer and target,
read-only metas included" (SystemBuilderBound32; bound_of_accounts32, antecedent30_of32: a genuine weakening of round
31's premise). Lead's classification: the adopted SdkInstructionBuilders row says the builders "produce the stated
instruction bytes and metas", so SystemBuilderBound32 is a PROJECTION of an adopted row, not a new row, provided a
contract file states it per builder and quotes the pinned solana-system-interface 1.0.0 source of each builder's
account list verbatim. Round 33 writes that file.
(2) HelperLink31 is not computable (the emission carries no call trace); it is identification 4(c) of the join
statement, the same class AtSuccessfulSites26 already uses for the Token call. Accepted as such; not a row.
(3) deposit_layer1_32 and deposit_layer2_plug32 are proved relative to row S, SystemBuilderBound32 and HelperLink31.
REJECTED as a witness hypothesis: OkOnlyAt32 says the opaque copy-out call invoke_signed_copy_v1 succeeds at exactly
one argument tuple and fails everywhere else. The opaque function is a fixed constant of the model, not something a
witness may choose, and the real call succeeds at many arguments; a witness conditional on OkOnlyAt32 is not
real-shaped. rollover_joint_witness32 therefore does not count as the one-tuple joint witness. LastSystemCopyRow31 must
come from the occurrence of the call in the execution (as the Token call does through 4(c)), not from uniqueness of
success. The witness also still takes SystemBuilderAccounts31 as a hypothesis, to be replaced by the round 33
contract projection.
Status: target not yet established.

## Lead review of round 33 (Sonnet worker): the rollover deposit has a real-shaped one-tuple joint witness relative to row S (soundness lead, session zk-a9, 21 November 2026)

Accepted. 75 modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
(1) contracts/SdkInstructionBuilders_systemMetas33.lean (systemMetas33, the bound half) and
_systemMetasExist33.lean (payer and target appear) state the account lists of create_account, transfer, allocate and
assign, quoting solana-system-interface 1.0.0 src/instruction.rs verbatim (lines 413-416, 622, 816-819, 1014);
source_lists_satisfy_contract33 checks the quoted lists against the bound. Lead's classification: both are projections
of the adopted SdkInstructionBuilders row ("bytes and metas"), not new rows.
(2) The all-arguments LastSystemCopyRow31 cannot follow from the observed call (allargs_row_not_from_occurrence33,
compiled). LastSystemCopyRow33 fixes seeds and index to the occurrence's own; it follows from the old row
(row33_of_row31), so deposit_layer1_33 and deposit_layer2_plug33 rest on a weaker premise. Genuine weakening.
(3) rollover_joint_witness33 meets every premise of deposit_layer1_33 on one tuple, with no OkOnlyAt32. It takes:
adopted rows (Fixed10, PubkeyBytesTotality14, poolSystemTokenDistinct, poolCreateAccount, poolAccountsAt30,
poolChunksM31_12, PoolBorrowCarried, poolAccountInfoClone); the two projections above; real deployment conditions
(distinct program keys, nonzero configuration bindings, the fresh page holding zero lamports); and observations of the
opaque builder and externals at the tuple's own arguments (builderEq, Obs30), the ObsConsistent form. HelperLink31
and the System-body condition are proved on the tuple.
Result: deposit_layer1_33 (FreshRollover, System-created page) is proved relative to row S (with the owner), and its
premise conjunction has a real-shaped joint witness. VAULT-CONS for this transaction stays suspended until the owner
answers row S and a lift is put to him.
Status: target not yet established.

## Lead review of round 34 (Sonnet worker): FreshRollover deposit with the program-owned page, relative to adopted rows only (soundness lead, session zk-a9, 21 November 2026)

Accepted. 88 modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers; six sources needed a
repair before their final attempt, the failed attempts listed and not cited.
(1) From the emitted code: the ProgramOwnedZeroed branch of pair_forest.prepare_deposit_writable_page_v1 calls
pair_forest.require_program_owned_zeroed (no runtime parameter; runtime unchanged); only the CreateOrAllocateSystemOwned
branch reaches create_or_allocate_pda_copy_v1. So this preparation makes no System call.
(2) deposit_layer1_34 and deposit_layer2_plug34: Antecedent26 .rollover restricted by PageProgramOwned34 (the next
page's entry owner is the Pool) and CpiFrames26, WITHOUT row S, the System builder projections, HelperLink31,
LastSystemCopyRow33 or pool ≠ system.
(3) rollover_owned_witness34: one-tuple joint witness for HandlerSuccess34, Antecedent34 and CpiFrames26 on one root,
with ObsConsistent34; hypotheses are adopted rows only (Fixed10, PubkeyBytesTotality14, poolChunksM31_12,
poolAccountsAt30, PoolBorrowCarried, poolAccountInfoClone), real deployment conditions (distinct program keys,
nonzero bindings), and observations at the tuple's own arguments (Obs34, including the rent-exemption check at the
next page's own balance).
Result: the FreshRollover deposit with a program-owned zeroed page has the same standing as the FreshGenesis deposit of
round 29: complete relative to adopted rows. The lead recommends lifting VAULT-CONS for it (one-deposit transaction),
to be put to the owner by the landing lead together with the pending second lift.
Status: target not yet established.

## Lead review of round 35 (partial, Sonnet worker): the V2 registry branch authenticates on real-shaped images; the witness not yet built (soundness lead, session zk-a9, 21 November 2026)

Accepted as a partial round. Seven modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
A first combined compile ran ten minutes without a new target and was stopped at the review point (AGENTS.md
resource rule 4); the cause, a byte-range simp over a long concatenation, was replaced by range_seg35 rather than
rerun with more resources. Correct handling.
(1) From the emitted code: the V2 branch (authenticate_verifier_selection_v2) runs when policy flag 2 is set; the
policy validator then requires flags 3 with a zero authority; it reads the same accounts 7 and 8 as V1, uses a
256-byte registry image and a 320-byte entry image with stored-bump create_program_address derivations and a zero
expected upgrade authority, and the authenticated selection requires account 9 to be owned by the upgradeable loader.
(2) Proved: registry_v2_decode35, entry_v2_decode35, policy_v2_valid35, policy_flag2_rejected35, and
registry_auth_v2_35 (the emitted V2 authentication succeeds on those images), with adopted Fixed10 rows, domain and
deployment conditions, and observations at the call's own arguments.
Findings, none showing V2 unsatisfiable: round 25's chain fixes policy flags 0 with a nonzero authority throughout
(MasterValue12, the master codec, registry and dispatch theorems), so those pieces must be re-derived for V2; the
tuple builder Accounts19 gives accounts 9 and 15 one owner, but a real V2 deployment has the verifier under the
upgradeable loader and the Token program under the legacy loader, so a two-loader builder is needed;
Option.as_ref has no adopted row. Lead: Option.as_ref is argument-determined; as long as it is used only as an
observation at the tuple's own arguments it adds no premise to Statement25; if any theorem needs it for all
arguments it goes to the owner in the next std-row batch.
Open: the V2 witness withdraw_v2_witness35.
Status: target not yet established.

## Lead review of round 36 (partial, Sonnet worker): the V2 master codec, the two-loader tuple and the V2 dispatch (soundness lead, session zk-a9, 21 November 2026)

Accepted as a partial round. X21 clean; checker exit 0; "raised limits: none"; no co-author trailers.
Proved: the V2 master codec (master_codec_v2_36 and its encode/decode/valid lemmas); AccountsTwoLoader36 (Accounts22
with only the verifier's owner changed to the upgradeable loader; the Token program keeps the legacy loader); the V2
observation tables, images and dispatch (obs_registry_auth_v2_36, matches_v2_36, dispatch_v2_36: matches_verifier_owner
succeeds for the verifier). Hypotheses: adopted rows (Fixed10, poolSliceArrayNe), domain and deployment conditions,
observations at the tuple's own arguments; row E not used.
Finding, accepted: the emitted supported_loader accepts either loader id, so the two ids need not be distinct for
dispatch.
Open (item 4): clone the prefix chain relative_load19 .. relative_prefix22 over AccountsTwoLoader36; extend the
consistency tables ObsTailConsistent21 / obs_consistent21 with the four V2 create_program_address entries, under
key-distinctness conditions that must be REAL deployment facts (the registry program, loader and Pool keys of the
deployed V2 configuration), stated as such; clone the completion theorems; then the joint witness.
Status: target not yet established.

## Lead review of round 37 (Sonnet worker): the withdrawal statement has joint witnesses in both registry branches (soundness lead, session zk-a9, 21 November 2026)

Accepted. 104 modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Proved: the load, token plan and prefix over AccountsTwoLoader36 with the V2 master (load_relative37 ..
relative_prefix37; the other stages reused unchanged), the V2 consistency tables (tail_consistent_v2_37,
obs_consistent_v2_37), verifier_invoke_v2_37, complete_observed_v2_37, relative_coherent_v2_37 and
withdraw_v2_witness35: the V2-branch joint witness for withdraw_layer1_25, in the same relative form as round 25's V1
witness (ObsConsistentV2_37 proved on the tuple; the trusted-SDK borrow rows and the observation table ObsV2_37 as the
antecedent of the final implication).
Hypotheses: adopted rows (Fixed10, totality, item 14), row E as a named premise used only to apply
withdraw_layer1_25, deployment facts (the Pool, the legacy Token program and the verifier are three different
programs), tuple construction, domain conditions (nonzero delay, activation reached, nonzero ids including the
upgradeable loader).
Finding, accepted: the V2 tables need no key-distinctness condition; the ten seed lists differ by first seed constant
or length, and the only possible coincidence (the two programdata lists) is handled by equal-inputs-equal-outputs.
The programdata addresses and hashes of the tuple are placeholders consistent with that rule, recorded as not claims
about the real derivation.
Result: Statement25 (withdrawal) has real-shaped joint witnesses for both registry branches, relative to row E. The
withdrawal VAULT-CONS lift remains as stated in round 25, conditional on the owner adopting row E.
Status: target not yet established.

## Lead review of round 38 (Sonnet worker): the FreshGenesis deposit with a System-created page, relative to row S; the pre-funded-page branches lack witnesses (soundness lead, session zk-a9, 21 November 2026)

Accepted, with one obligation added. 23 new modules clean in X21; checker exit 0; "raised limits: none"; no co-author
trailers. Five modules received comment-only edits after their dependents compiled and were recompiled alone; the
dependents were not. Disclosed in the record; the final coherent replay must cover them.
(1) From the emitted code: the genesis path under CreateOrAllocateSystemOwned calls the same helper
create_or_allocate_pda_copy_v1 as the rollover path (genesis at Funs.lean line 18208, rollover at 18293); the helper
makes one to three System calls: create_account; or transfer + allocate + assign; or allocate + assign.
(2) deposit_layer1_38 and deposit_layer2_plug38, relative to row S, with systemMetas33, poolSystemTokenDistinct,
HelperLink38, LastSystemCopyRow38 and CpiFrames26.
(3) genesis_system_witness38: one-tuple joint witness; HelperLink38, LastSystemCopyRow38 and row S hold on the tuple;
hypotheses are adopted rows, the two builder projections, domain conditions and observations at the tuple's own
arguments.
OBLIGATION ADDED (lead): the witness, like round 33's rollover witness, realises only the zero-lamport branch (one
create_account). The helper's other two branches run when the page address already holds lamports, which anyone can
arrange by sending lamports to that address before the deposit. Statement38 (and Statement for round 33) covers those
branches, but with no witness the theorem could be vacuous exactly on an adversary-reachable path. Round 39 builds
witnesses for the transfer + allocate + assign and allocate + assign branches, for genesis and for rollover.
Deposit modes now: ExistingSamePage complete (lifted, item 17); FreshGenesis and FreshRollover with a program-owned
page complete on adopted rows (second and third lifts recommended); FreshGenesis and FreshRollover with a
System-created page relative to row S, zero-lamport branch witnessed.
Status: target not yet established.

## Lead review of round 39 (Sonnet worker): FINDING, the System-created deposit statements are vacuous on the pre-funded branches (soundness lead, session zk-a9, 23 November 2026)

Accepted as a finding round. 134 modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Branch conditions (emitted create_or_allocate_pda_copy_v1, X21 Funs.lean): create_account when the page holds zero
lamports (line 17968); transfer + allocate + assign when it holds lamports and a rent deficit remains (17979-17980);
allocate + assign when it holds lamports and no deficit (builders at 18024, 18034).
FINDING (compiled: genesis_prefunded_unsat38, rollover_prefunded_unsat33, helperLink_prefix_false38/31): Antecedent38
and Antecedent33, with systemMetas33 and a nonzero page balance, imply False. Cause: HelperLink31/38 quantifies over
EVERY decomposition root = Body26 sys tok rest whose System prefix has the right shape; when the helper makes two or
three System calls, the decomposition with only the first call in sys also fits, so the link demands two lengths at
once. The two statements therefore say nothing about the pre-funded branches, which anyone can trigger by sending
lamports to the page address before the deposit. Round 31's helperInstrs_unique32 checked uniqueness of the
instruction list, not of the decomposition, and missed this; the lead's acceptance of rounds 31, 33 and 38 is
corrected accordingly: deposit_layer1_33 and deposit_layer1_38 are sound but cover the zero-lamport branch only.
No lift is affected: neither statement was lifted (both wait on row S), and the program-owned rounds 29 and 34 do not
use HelperLink.
Ruling (lead): restate HelperLink, ReadBack and LastSystemCopyRow on the canonical decomposition, the one in which sys
is the MAXIMAL prefix of System calls of the entry body (equivalently, tok is the first non-System call, the Token
transfer). This is the identification 4(c) the join statement intends; it is a correction of a mis-stated premise, not
a weakening of the security claim. Round 40 restates and re-proves both statements and builds witnesses on all three
branches.
Status: target not yet established.

## Lead review of round 40 (Sonnet worker): System-created deposit statements corrected; witnesses on all three helper branches (soundness lead, session zk-a9, 23 November 2026)

Accepted. 43 new modules clean in X21 (177 of 177 on the branch); checker exit 0; "raised limits: none"; no co-author
trailers.
Correction of round 39's finding: HelperLink40, LastSystemCopyRow40, ReadBack40 and SysMetas40 add "tok is not a System
call", so with PrefixShape26 (every call in sys is a System call) sys is the maximal System prefix; body_unique40 proves
that decomposition unique. No other all-decompositions premise was found in the antecedents. Before/after: Antecedent38
and Antecedent33 imply the new antecedents (a genuine weakening); conclusions unchanged.
deposit_layer1_40_genesis and deposit_layer1_40_rollover, with Layer 2 plugs, relative to row S. Joint witnesses on
all three helper branches for both: create_account (genesis_system_witness40c, rollover_system_witness40rc, reusing
rounds 38 and 33), transfer + allocate + assign (40t, 40rt) and allocate + assign (40a, 40ra), pre-funded tuples with
balance observations consistent with the transfers. Hypotheses: adopted rows, the two builder projections, builder
equations and observations at the tuple's own arguments, domain conditions.
Classification: HelperLink40 is identification 4(c) of the join statement, not a row; row S remains the only pending
owner item for these two statements.
Deposit standing after round 40: ExistingSamePage complete and lifted (item 17); FreshGenesis and FreshRollover with a
program-owned page complete on adopted rows (second and third lifts recommended, with the owner); FreshGenesis and
FreshRollover with a System-created page complete relative to row S on all three branches. Withdrawal complete
relative to row E, both registry branches.
Status: target not yet established.

## Lead review of round 41 (Sonnet worker): one composed solvency theorem over the six one-instruction transaction kinds (soundness lead, session zk-a9, 23 November 2026)

Accepted. 180 of 180 clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
layer2_all_kinds41: for every x : Tx41 (six constructors: ExistingSamePage deposit; FreshGenesis and FreshRollover
with a program-owned page; FreshGenesis and FreshRollover with a System-created page; withdrawal), the transaction is a
PhysicalTransaction and SolvencyConclusion4 holds for the vault from before to after. Proof by cases from the existing
plugs; no plug mismatch (the two PoolCalls11 constants proved equal, poolCalls_eq41). Row S enters only the two
System-created kinds, row E only the withdrawal. Shared premises TxFacts41: system and token differ, the custody
preprocess, the transaction committed, its sole root instruction is the Pool call, threading, receipt assembly, one
Pool call.
kind_witnesses41 cites the Layer 1 witnesses of every kind (rounds 23, 25, 29, 34, 37, 40). GAP, the next deliverable:
no inhabitant of Tx41 is built at the TRANSACTION level, so TxFacts41 is not shown satisfiable jointly with each kind's
antecedent. Until it is, the composed theorem is not known to apply to any real transaction.
Not covered (record, accepted as the scope statement): multi-instruction transactions and sequences, other Pool
instructions, other roots touching the vault, the proof verifier's soundness, rows S and E, failed transactions,
release artifacts.
Status: target not yet established.

## Lead review of round 42 (Sonnet worker): transaction-level inhabitants of the composed theorem for all six kinds (soundness lead, session zk-a9, 23 November 2026)

Accepted. 191 of 191 clean in X21 (largest 7.5 s, 6.3 GB peak); checker exit 0; "raised limits: none"; no co-author
trailers.
tx_witness42_existing, _genesisOwned, _rolloverOwned, _genesisSystem, _rolloverSystem, _withdrawalV1, _withdrawalV2:
each builds a committed one-root transaction, proves all of TxFacts41 on it together with the kind's antecedent, and
applies layer2_all_kinds41. No conflict between the transaction facts and any kind. New hypotheses: systemId
(observation of the SDK constant), systemTokenRow (adopted), nonceSystem (domain: the durable-nonce account is
System-owned). Row E stays a premise of both withdrawal witnesses; row S holds on the System-created witnesses' own
tuples (the theorem still takes it as a premise).
Scope notes, accepted: the System-created kinds are inhabited at transaction level on the create_account branch only
(the pre-funded branches are witnessed at Layer 1 in round 40); the fee amount and nonce advance are not modelled
(preprocess13 does not mention lamports). Neither touches the vault's token balance, which is what the solvency
inequality is about, but the claim is stated without them.
Result: the composed one-instruction theorem now applies to real-shaped transactions of every kind.
Next: sequences. Layer2Statement already quantifies over lists of PhysicalTransaction; round 43 composes the six
kinds, failed transactions (owner, corrected failed-transaction row: fee taken, durable nonce advanced, nothing else)
and transactions that do not involve the Pool into one sequence theorem.
Status: target not yet established.

## Lead review of round 43 (Sonnet worker): the sequence theorem; two coverage gaps (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 195 of 195 clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Proved: TxClass43 and class_physical43 (every class gives PhysicalTransaction) and sequence_solvency43 (any list of
transactions each in TxClass43, threaded by Transactions13 from a 165-byte vault image, satisfies SolvencyConclusion4,
via layer2_proved7; rows S and E enter only through the kinds that use them). Classes: (a) a committed Tx41 kind;
(b) a failed transaction: the corrected failed-transaction row plus the custody preprocess, system != token and the
vault Token-owned before (failed_class_witness43; fee_differs43 shows the fee really is taken); (c) a committed
transaction with no Pool and no Token call anywhere, via rawForeignWrite16 at each atom (foreign_class_witness43).
Lead's corrections to the record's classification: RuntimeOwnerChange8 IS adopted (OWNER-DECISIONS-20261118 item 3.4,
in its VAULT-CONS round 9 corrected form: an owner changes only if the current owner reassigns it, the account is
writable and its data is empty or all zero); the "pending" label in its source file is stale. Since the vault is a
165-byte Token account with nonzero data, "the vault is Token-owned at every atom" should be DERIVED from it, not
assumed. The tree-wiring premise of (c) is to be checked against the adopted runtime class and classified.
GAP 1 (coverage): class (c) excludes every Token call, so an ordinary SPL Token transaction by a third party (for
example a transfer INTO the vault, or any transfer between other accounts) is in no class, and the sequence theorem
says nothing about a history containing one. That is not acceptable for a fund-safety claim. The adopted
SPL-LEGACY-EXEC21 row (OWNER-DECISIONS-20261117: an SPL Token debit, including burn and close, needs the owner's or a
delegate's authority) together with the vault's authority being the Pool's PDA (vault configuration) should give a
class (d): Token-program transactions without a Pool instruction, where the vault is credited or unchanged.
GAP 2 (witness): thread_obligation43: a deposit, failed transaction, withdrawal sequence needs the deposit's post-state
and the withdrawal's pre-state to agree except on fee payers and nonce accounts; round 42's witnesses are
existentially closed and do not fix that. Not shown false; a joint witness is owed.
Status: target not yet established.

## Lead review of round 44 (partial, Sonnet worker): third-party Token transactions in the sequence theorem (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 201 of 201 clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
(1) frames_owner44 derives "the vault stays Token-owned at every atom" from the adopted RuntimeOwnerChange8 (a foreign
program is not the owner; a live vault's state byte is nonzero); the per-transaction vaultOwner premise of classes (b)
and (c) is replaced by a sequence invariant Inv44. The tree-wiring premise is an instance of the adopted
RUNTIME-CUSTODY21 trace relation (endpoints_of_raw6).
(2) Class (d), Token-program transactions without a Pool instruction: tree44 / class_facts44 give PhysicalTransaction
from the adopted SPL amount-effect row, the round 16 projections of adopted custody/authority rows (delegates and close
authority excluded by the clean initial configuration compared at every call), and domain conditions.
sequence_solvency44 over TxClass44 (four classes).
Open, to be closed before this is cited as covering real histories:
 - keep (TxClass44.kind): "Inv44 before -> Inv44 after" for each of the six Pool kinds is a PREMISE, not derived. It
   says the Pool's own transactions preserve the clean vault configuration (no delegate, authority unchanged). It
   must be proved from the Layer 1 statements; a premise that the honest program preserves an invariant is exactly
   what this lane exists to prove.
 - Witnesses: no transfer INTO the vault (the interesting case of class (d)); no threaded deposit and withdrawal
   (round 25's withdrawal witness closes its input images existentially; it needs a parametrised version).
   history_witness44 threads a failed transaction and a Token no-op as one tuple, showing class (d)'s premises jointly
   satisfiable in that case.
 - AmountDomain6 assumes the vault is not frozen. Under the owner's decision (freeze authority is availability trust,
   per pool), a frozen vault is an availability matter; but solvency should hold whether or not the vault is frozen,
   since freezing stops movement. Round 45 checks whether the assumption can be dropped and says so.
Status: target not yet established.

## Lead review of round 45 (partial, Sonnet worker): the Pool kinds preserve the clean vault configuration; the frozen-vault question needs an owner row (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 212 of 212 clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
(1) keep derived for all six kinds (tree45, keep45; receipts_transfer45: each kind's only Token instruction decodes as
a transfer); no counterexample. sequence_solvency45 over TxClass45 has no keep premise. The kind class gains: trace
(an adopted RUNTIME-CUSTODY21 instance), rules (a projection of the adopted RuntimeOwnerChange8 at atoms) and spl :
transferPacks45, stated by the worker as the node-level form of the adopted poolAmount12 (SPL-LEGACY-EXEC21) and marked
CANDIDATE. Lead: it may not stay a candidate silently; round 46 derives it from poolAmount12 or compiles exactly the
clause poolAmount12 does not state, and only then is it classified.
(2) token_in_class45 / history_in_witness45: a third-party transfer of 1 into the vault, threaded after a failed
transaction (the source's own balance change not modelled).
(3) history_deposit_witness45: the real ExistingSamePage deposit, then a failed transaction, threaded through
Transactions13. The withdrawal is not in the tuple (both witnesses close their input images existentially).
(4) The not-frozen assumption cannot be dropped with the adopted rows: it is used in NonNative3 of every kind
antecedent, TokenEffects4 and AmountDomain6. Lead: solvency of a frozen vault needs the standard SPL behaviour that the
Token program refuses any transfer, burn or close involving a frozen account. That is a candidate row for the owner
(row F), recommended for adoption; until then the claim is stated for an unfrozen vault, and the owner's decision that
the freeze authority is availability trust stands.
Status: target not yet established.

## Lead review of round 46 (partial, Sonnet worker): transferPacks45 classified as two named clauses; the lane-counter conflict in the joint witness (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 221 of 221 clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
(1) transferPacks45 follows from the adopted poolAmount12 plus two clauses (AspisTransferPacks46): execLink46 (every
step of the execution model exec is an unsigned or signed invocation post-state, the u / s that poolAmount12 speaks
about) and tag3Packs46 (the packing conclusion for the legacy Transfer, first byte 3; poolAmount12 covers 12 and 18).
Lead's classification: execLink46 is the identification of the execution model with the runtime's invocation
semantics, i.e. identification 4(c) of the join statement, not an SPL row. tag3Packs46 matters only if a Pool kind can
issue a legacy Transfer: round 47 checks the emitted Token calls of all six kinds; if every one is TransferChecked (12),
the tag 3 branch is unreachable for the kinds and the clause is dropped there. Third-party transactions (class (d)) are
covered separately through the round 16 projections and are unaffected.
(2) shared_lane_conflict46: round 23's deposit writes a lane whose next_leaf_index is 2, while round 25's withdrawal
witness reads a lane at index 1 with hash targets fixed at index 1, so the two witnesses cannot share images. This is
a limitation of the existing witnesses, not evidence that a withdrawal after a deposit is impossible. A withdrawal
witness over the two-leaf lane is owed.
(3) Kind-class witnesses built for the program-owned genesis and rollover kinds and for the withdrawal (V1, V2), over
a constructed exec that knows only the root's own call nodes (joint satisfiability). Not built for the two
System-created kinds: their System legs are existentially closed in rounds 38-40, so the owner rows at those atoms
cannot be checked; the witnesses must be reopened.
Status: target not yet established.

## Lead review of round 47 (partial, Sonnet worker): the Pool emits only TransferChecked; System-created kind witnesses (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 230 of 230 clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Owner decisions since round 46 (OWNER-DECISIONS on future-version): rows E (item 18), S (item 20) and F (item 21,
"The Token program refuses any transfer, burn or close that involves a frozen token account.") adopted; VAULT-CONS
lifted for all six one-instruction kinds (items 17, 19, 22).
(1) Every Token instruction of the six kinds has first byte 12: the emitted SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT
(Funs.lean line 19556) is the one pushed in the deposit plan (19855) and the withdrawal plan (26300). tag3Packs46 is
dropped for the kinds; the Token clause rests on the adopted poolAmount12 and execLink46 (identification 4(c));
tag12Packs47 is its projection. TxClass47, sequence_solvency47.
(2) Partial: late_encode_gen47, withdrawal_result_validation47 (old index 2, result index 3) and layout_from_page47; the
witness tower of rounds 19-25 is still fixed at next_leaf_index 1 and must be re-proved over a given two-leaf tree.
No deposit-failed-withdrawal tuple yet.
(3) tx_class47_genesisSystem and tx_class47_rolloverSystem on the create_account branch (the owner-change row at the
page is proved, not assumed). The pre-funded branches are not done at the kind-class level.
Not checked: that the round 45/46 witnesses transfer to TxClass47.
Status: target not yet established.

## Lead review of round 48 (partial, Sonnet worker): row F written; the frozen vault needs one more fact for third-party Token calls (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
contracts/SPL_LEGACY_EXEC21_frozenRefuses48.lean (frozenRefuses48) states row F (OWNER-DECISIONS item 21) in the
projection form of the adopted SPL rows, the item wording quoted. Its close clause is NOT yet checked against the
pinned SPL Token processor source; round 49 quotes the source lines and the comparison goes in the record.
The not-frozen assumption is not removed. nonNative_of_touch48: row F removes the state-byte requirement at a Token
transfer, burn or close touching the vault. frozen_amount_gap48: row F and the adopted amountEffect3 do not fix the
vault's amount across a successful Thaw (or Freeze) call, so a third-party history containing one is not covered once
the vault may be frozen. For the six Pool kinds row F suffices in principle; the six Layer 1 chains still carry the
state clause and must be re-proved without it.
Lead: the missing fact is standard Token behaviour ("Freezing or thawing a token account changes only whether it is
frozen."); it is put to the owner as candidate row G. Freeze and thaw are signed by the mint's freeze authority, which
is already adopted as availability trust (OWNER-DECISIONS-20261117 item 1); row G concerns only what those calls change.
Status: target not yet established.

## Lead review of round 49 (partial, Sonnet worker): row F corrected against the source; the not-frozen assumption removed for the six Pool kinds (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 12 new modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Source check (pinned SPL Token processor.rs, sha256 verified against the recorded one; lines 227-251, 586-603, 671-709,
713-753 quoted): transfer (249-251) and burn (601-603) refuse a frozen account; process_close_account (671-709) has NO
frozen check (it requires a zero non-native balance). frozenRefuses48 and item 21's adopted wording ("transfer, burn
or close") overstated the source. CORRECTION: the lead put row F to the owner without checking it against the source.
The owner restated item 21 the same day (23 November): "The Token program refuses any transfer or burn that involves a
frozen token account." frozenRefuses49 (transfer and burn only) is the contract; frozenRefuses48 is superseded. No
proof in this lane used the close clause.
freezeThawState49 states row G (owner, item 25). With them, the not-frozen assumption is removed for all six Pool kinds
(full_of_weak per kind; Tx49 / TxClass49 carry the weakened antecedents; NonNativeShape48 and Live11 are domain
conditions replacing NonNative3); thaw_amount49 closes frozen_amount_gap48. sequence_solvency49.
Remaining: the third-party Token class still carries AmountDomain6 and the NonNative3 domains; frozen_gap_unrelated49
shows rows F, G and amountEffect3 leave a frozen vault's amount undetermined across a Token instruction that is not
freeze, thaw, transfer or burn. The worker's candidate row H ("The Token program changes a frozen token account only
by thawing it or closing it.", source cited in the record) was put to the owner and ADOPTED on 23 November. Round 50
uses it.
Status: target not yet established.

## Lead review of round 50 (partial, Sonnet worker): row H; the not-frozen assumption gone from the sequence theorem (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Four modules clean in X21; checker exit 0; "raised limits: none"; no co-author trailers.
Row H (item 27): frozenOnlyThawClose50, resting on the pinned processor.rs (frozen checks quoted at 249-251, 364-366,
403-405, 436-438, 533-535, 601-603; thaw 745-751; close 700-706; CloseAccount 671-709 without a frozen check). It
states less than the bare wording where the source requires: non-native images only (SyncNative 757-785 has no frozen
check; a native account cannot be frozen, 727-729), and owner and data compared but not lamports (a close credits
lamports to its destination). Accepted: a contract may say no more than the source.
sequence_solvency50: NO not-frozen premise; NonNative3 survives only inside the adopted amountEffect3 / rawAuthority16
as an antecedent supplied after the vault is shown not frozen (state byte 1). New premises: rows F, G, H and
AmountDomain50 (domain; replaces AmountDomain6).
Layer 2 arithmetic now uses ledger(pre) + deposits <= ledger(post) + debits instead of round 7's equation with credits
(sequence_accounting50, layer2_sequence50): a MintTo into a frozen vault is refused by the source (533-535) but no
adopted row says so, so its decoded credit has no counterpart in the data. The conclusion SolvencyConclusion4
(aBase + deposits <= aEnd + debits) never involved credits and is unchanged. Accepted as a genuine weakening of an
intermediate step only.
Open: a witness for TxClass50 (every class, the token class on a frozen-then-thawed vault in particular);
AmountDomain50 derived from Initial11 rather than assumed; the threaded deposit, failed transaction, withdrawal tuple.
Status: target not yet established.

## Lead review of round 51 (partial, Sonnet worker): AmountDomain50 derived; a freeze-and-thaw history witnessed (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
(1) AmountDomain50 is derived (initial_shape51 reads the 165-byte width and zero is_native tag off the pinned parser;
shape_of_inv51 carries it along the custody invariant); sequence_solvency51 has neither it nor the initial-width
premise. sequence_solvency51's premises are now the adopted rows (F restated, G, H included), Initial11 and the
transaction classes.
(2) Witnesses: token class (freeze_class51, thaw_class51, transfer_in_class51), failed_class51, foreign_class51, and
tx_class51_genesisOwned (one Pool kind). history_freeze_thaw51: freeze, a refused deposit (refused_while_frozen51:
row F forces the refusal), thaw, a third-party transfer of 1 into the vault, threaded through Transactions13 into
sequence_solvency51: vault amounts A, A, A, A, A + 1; state bytes 1, 2, 2, 1, 1; deposits and debits 0. The refused
Pool root is a plain Pool call (it is a failed transaction, so its body does not matter to the class).
Open: kind-class witnesses for the other five Pool kinds in the current class; the withdrawal witness over a two-leaf
lane and the deposit, failed transaction, withdrawal tuple. Until then the sequence theorem is still not claimed for
real histories containing both a deposit and a withdrawal.
Status: target not yet established.

## Lead review of round 52 (partial, Sonnet worker): the withdrawal over a two-leaf lane (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 19 modules clean in X21; checker exit 0; raised limits line verbatim:
"raised limits: [('set_option maxHeartbeats 800000 in', 1)]": one declaration-scoped limit on relative_coherent52
(AspisWithdrawCoherentWitness52.lean line 24), with its reason above it (it composes the twelve proved targets, the
registry domain theorem and seventeen-account tables plus two decode conjuncts; round 22's form needed 400000; no
concrete hash, tree or recurrence is reduced). Accepted under the declaration-scoped rule.
relative_whole_and_consistent52: the round 19-25 withdrawal chain over a given lane tree at k = 2 (three-root page,
append at slot 3, afterstate index 3), hash targets from the POOL-HASH theorems symbolically; two_leaf_tree52 shows
the new tree premises jointly satisfiable; tx_class52_withdrawalV1 places it in the class. New premises are domain
facts about the given tree.
History not built; blockers recorded: the deposit witness closes its lane, page and root images existentially; lane
routing is hash-dependent (output_lane_zero52: the withdrawal reads lane 0; deposit_lane_cases52: the deposit lands in
lane 0 or in another lane); class witnesses for the deposit and the withdrawal in the current class; matching the 17
account images across the deposit's post-state and the withdrawal's pre-state.
Status: target not yet established.

## Lead review of round 53 (partial, Sonnet worker): the withdrawal for any lane; both kinds in the current class (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 16 modules clean in X21; checker exit 0; raised limits line verbatim:
"raised limits: [('set_option maxHeartbeats 800000 in', 1)]": one declaration-scoped limit, the round 52 declaration
with a digest parameter added, its reason in the comment above it (composition of twelve proved targets, registry
domain theorem and seventeen-account tables; no concrete hash, tree or recurrence reduction). Accepted.
(1) relative_whole_and_consistent53: the withdrawal with the public-values digest a canonical parameter z; the lane it
reads is z's output lane; lane_digest53 gives a canonical z for every lane L < 8 and lane_routing53 one for the lane the
deposit actually lands in, so no hash value is chosen. New premises: z and CanonicalWords11 z (domain).
(2) tx_class53_existing and tx_class53_withdrawalV1_51: the ExistingSamePage deposit and the two-leaf withdrawal in
the current class (TxClass51) with row F and tag12Packs47 at their constructed executions. The parametrised deposit
witness is not built: relative_whole_and_consistent23 still closes its lane, page and root images existentially.
(3) Not reached; no image conflict found or tested.
Status: target not yet established.

## Lead review of round 54 (Sonnet worker): deposit witness with images, account agreement, a three-transaction history (soundness lead, session zk-a9, 23 November 2026)

Accepted. 16 modules compiled once each in X21 (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0), exit 0; checker exit 0;
raised limits verbatim "[('set_option maxHeartbeats 800000 in', 2)]", both declaration-scoped with reasons
(relative_coherent54w, history54; projection steps over the 8- and 17-account tables, no concrete hash or tree
reduced); no co-author trailers; axioms propext, Classical.choice, Quot.sound and pinned emitted declarations.
Statement read in full: history54 (AspisHistoryTop54.lean:29). Its conclusion starts with exists z, so the lane digest
is obtained, not assumed; it threads the deposit, a failed transaction and the withdrawal through Transactions13 into
sequence_solvency51, with rootD.post = rootW.pre and vault amounts 0, 1, 1, 0.
New premises: k0..k7, cross, l0..l7 (JOIN), bg15 and the fee-payer facts (DOMAIN). Each is an identification between
two executions of one world, or a fact about the account set. None constrains what an attacker submits. One lamport
table serves both executions, with the l-equalities for the shared accounts. A real run satisfies this only if the
deposit leaves the shared accounts' lamports unchanged.
Required next round (joint real satisfier rule): exhibit one source-shaped pair of executions that satisfies the
whole premise package of history54 jointly, including the l-equalities, cross and the fee-payer facts. Check every
branch an attacker can force: a pre-funded page, and a third party moving lamports into a shared account between the
deposit and the withdrawal. If a branch has no satisfier, state the premise on what the deposit actually changes.
Resource note: the stopped history54 attempt reached about 11 GB resident, above the 8 GiB slot. The next round states
whether that attempt ran inside a capped scope. Every attempt, stopped ones included, runs in one.
Accepted limits, as the record states them: the withdrawn note is not tied to the deposited note (the withdrawal's
public values are all z). Amounts are literal. The failed transaction is empty. Only V1 and one lane at index 1 to 2
are covered.
Next: the note link (membership of the deposited leaf digest in the appended tree, nullifier and change), then
general amounts.
Status: target not yet established.

## Lead review of round 55 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Six modules compiled once each in X21 (8 GiB cap, swap 0), exit 0; checker exit 0; raised
limits verbatim "[('set_option maxHeartbeats 800000 in', 1)]" (history55, declaration-scoped with its reason); no
co-author trailers. Round 54's stopped attempt ran inside a capped scope: cgroup peak 6.96 GB, and the 11.3 GB figure
included mapped objects. The resource question is closed.
Item 1, partly done.
- Lamport premises: credit_obstruction55 shows that a third party crediting a shared account between the deposit and
  the withdrawal falsifies l0..l7. history54 has no model on that branch, which an attacker can force. The fix is the
  right one: history55 drops the l-premises, gives each execution its own lamport table, and threads the credit as a
  lamports-only foreign transaction (lamp_class55). The deposit, failed transaction, credit and withdrawal go into
  sequence_solvency51 with vault amounts 0, 1, 1, 1, 0. world_agreement55 identifies owner and data, not lamports.
  The fee-payer premises are dropped.
- Key premises: join_satisfier55 shows them jointly satisfiable at pair level, pre-funded page included. It is not yet
  a satisfier of the whole package: the adopted rows and per-execution observation facts are still separate.
- FINDING, cross: source_destination_obstruction55 shows that when the withdrawal pays out to the deposit's source
  token account, the two witnesses' images at that key differ. history55 therefore covers only histories whose
  withdrawal destination is not the deposit's source account. The withdrawer chooses the destination, so this is an
  attacker-reachable branch with no model. Until it is fixed, every citation of history55 must state that scope. Next:
  a withdrawal witness whose destination image's owner field is a parameter, so that cross can drop that case.
Item 2, the note link: a FINDING with no Lean yet. In the round 53 withdrawal tower, the anchor root, nullifier digest,
change commitment and checkpoint root are all the single parameter z. z is the page's first retained root, which is
fixed before the deposit's leaf is appended. So the withdrawal witness cannot yet speak of the deposited note at all.
This is a modelling restriction of the witness, not a premise to discharge. It needs:
- a withdrawal tower with a separate anchor root, nullifier and change;
- the Merkle membership of the deposited leaf in next.
Item 3 (general amounts): not reached.
Status: target not yet established.

## Lead review of round 56 (Sonnet worker): separate withdrawal digests, Merkle membership, the note link (soundness lead, session zk-a9, 23 November 2026)

Accepted. 17 new modules, each with one final clean compile in X21 (8 GiB cap, swap 0); checker exit 0; raised limits
verbatim "[('set_option maxHeartbeats 800000 in', 2)]" (relative_coherent56 and history56, declaration-scoped with
reasons); no co-author trailers; axioms propext, Classical.choice, Quot.sound and pinned emitted declarations.
Item 1. tx_class56_withdrawalV1 takes the anchor root, nullifier digest, change commitment, checkpoint root, result
root, first retained root and destination owner field as separate parameters. The only equality needed is
ckr = anr, which matches the emitted comparisons. The other round 53 equalities came from the single parameter z: a
modelling artefact, now removed. Correction accepted: the lane is routed by the nullifier, not the change commitment.
Item 2. leaf_membership56 proves the deposited leaf's authentication path in next from the emitted append. That
discharges these premises of the withdrawal witness: the tree premises (emptyOk, indexTwo, treeRoot, treeNodes,
treeShape, prevCanonical), hg, the canonicality of anr, and the nullifier routing. The membership path is a conjunct
of history56's conclusion.
Item 3. history56. The round 55 cross finding is resolved: cross now allows the source/destination coincidence
(i = 4, j = 13), with ownerLink (one account, one owner field). A real run satisfies ownerLink: the source account's
owner is the depositor's wallet in both executions.
Remaining limits, as the record states them:
- the nullifier is not shown to derive from the deposited note (that relation is the verifier's, in the soundness
  lane);
- the checkpoint update that stores next.root is not in the history;
- amounts are literal;
- only V1 and one lane at index 1 to 2 are covered.
Next: the checkpoint-update transaction in the history, then general amounts.
Status: target not yet established.

## Lead review of round 57 (partial, Sonnet worker): the checkpoint instruction; a correction to history56 (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Three final compiles in X21 (8 GiB cap, swap 0, peak 0.42 GB), exit 0; checker exit 0;
"raised limits: none"; no co-author trailers; axioms propext, Classical.choice, Quot.sound.
Item 1, part. The emitted Pool has a separate checkpoint instruction,
process_pair_forest_checkpoint_with_runtime_v1, with 12 accounts and no vault among them. Proved:
- plan_checkpoint57: a successful plan stores exactly the given global_root, bump and sequence, and sets has_checkpoint;
- global_root57 and global_root_shape57: the emitted combiner over the eight lane roots succeeds for canonical roots,
  and every result has the three-level shape Global57;
- lane_path57: three node hashes lead from each lane root to the global root.
That the instruction moves no vault tokens has only been read from the code; it is not yet a class witness.
FINDING (correction of my round 56 review): the brief's item 2 was false as worded, and so was what I accepted in
round 56. The checkpoint stores the GLOBAL root over all eight lanes, three node hashes above next.root, not
next.root. history56 sets the anchor to the lane's tree root, so its hg : ckr = anr holds by rfl. That is a
checkpoint state the emitted checkpoint instruction never produces. history56 thus describes a withdrawal against a
checkpoint no real run creates, a joint-real-satisfier failure that my review missed. history56 is SUPERSEDED on
this point; citations of the note link must use the corrected form:
- anchor = G, with Global57 r G and r lane = next.root;
- the leaf's path to G is leaf_membership56 followed by lane_path57.
Not delivered: the checkpoint class witness in TxClass51, history57 over the corrected anchor, and general amounts.
Status: target not yet established.

## Lead review of round 58 (partial, Sonnet worker): the checkpoint class (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Five modules compiled in X21 (8 GiB cap, swap 0), exit 0; checker exit 0, "raised limits:
none"; no co-author trailers.
Item 1, done as a class with a conditional witness.
- TxClass58 has constructors old (TxClass51) and checkpoint. checkpoint_step58 proves the vault frame from the adopted
  owner-only data and owner-change rules (for any program other than Token), and sequence_solvency58 carries the class
  into the sequence theorem. "The vault is not among the twelve accounts" is not used.
- checkpoint_log_system58: every CPI the emitted instruction logs is a System builder call. This is stronger than
  GoodLog.
- tx_class58_checkpoint is the witness.
REVIEW POINT: the witness takes a NEW premise, occurrence (every direct CPI of the root's body is a logged instruction
of the run). The worker classes it as one direction of the proposed RuntimeCpi.children28 row, which is NOT adopted. As
stated it is a runtime trust row that the owner has not adopted, so it may not stand as a modelling premise of a
claim. The deposit (round 23) and withdrawal (round 53) witnesses link the source run to the physical tree through
their observation hypotheses (Obs14, Obs53), not through such a row.
Next round: derive occurrence for the checkpoint instruction by the same route as rounds 23 and 53. If that is
impossible, compile why and state the minimal runtime row in plain words, so the lead can put it to the owner.
checkpoint_class_satisfier58 is a consistency check of the structural premises, not a run of the emitted
instruction. A source-shaped run is still owed: find_program_address and Array.each_ref lie on its path, and
each_ref has no contract row.
Item 2, part: leaf_to_global58 composes leaf_membership56 and lane_path57, giving the leaf's path to G under the
hypotheses Global57 r G and r lane = next.root. These are not yet derived from a checkpoint run.
Not delivered: the plan stage tying the stored global_root to G, history58, and general amounts.
Status: target not yet established.

## Lead review of round 59 (partial, Sonnet worker): occurrence, the plan stage, read/write mismatches (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Ten modules, each with one final clean compile in X21 (peak 0.45 GB, swap 0); checker
exit 0, "raised limits: none"; no co-author trailers; axioms propext, Classical.choice, Quot.sound and pinned emitted
externals.
Item 1. occurrence_not_forced59 compiles the obstruction. A root body made of one Token call satisfies row S and the
success of every call, so no adopted row or observation constrains the physical tree's children from the source run.
occurrence cannot be derived. The worker replaced it with AtSitesCk59 (if the emitted run succeeds, the physical root's
direct children are at most three System calls), in the class of the deposit's AtSuccessfulSites26.
LEAD CORRECTION (of my round 32 acceptance): AtSuccessfulSites26 and AtSitesCk59 both state the link from the source
run to the physical call tree. The obstruction shows that this link IS the content of a runtime row, not a mere
identification. Calling it "not a row" in round 32 was too lenient. Both are premises with the status of an
unadopted runtime row until the owner decides. Candidate row (plain wording, to the owner via the landing lead's
list): "A program makes no calls except the ones its own code asks the runtime to make." With it,
checkpoint_log_system58 and the deposit's logged calls would discharge both premises; the next round must prove that
derivation.
find_program_address needs no new row (poolFind10 plus success as an observation). Two std rows are drafted as
hypotheses only, not adopted:
- arrayEachRef59: core array each_ref gives a reference to each element, in order;
- arrayMapPool59: core array map applies the function to each element, in order, and returns the results in order.
Item 2, done.
- plan_stage59, plan_value59, checkpoint_run_plan59 and checkpoint_run_stored59: the checkpoint run gives Global57 r G
  and stores global_root = G. The stored value is field by field Stored59 G pool deployment bump seq laneSeq, written
  at accounts[9].
- same_account59 and read_image59: the withdrawal derives the same account and reads the same image from an equal
  value.
FINDING (AspisCheckpointReadWrite59, compiled): the withdrawal tower of rounds 53 to 56 cannot read what the
checkpoint writes, in three places:
- its master has has_checkpoint = false;
- its checkpoint sequence is 1 where the stored sequence is 0;
- its lane sequences are 1 where a lane at index 2 stores 2.
That tower therefore describes checkpoint and master images that no real checkpoint run produces, the same
joint-real-satisfier failure as round 57's anchor. Every history built on it (history54 to history56) inherits this.
Their vault-amount conclusions stand as theorems, but not as statements about a real deposit-then-withdrawal history.
Next: the withdrawal tower parameterised over the master and checkpoint values (new files), then history60.
Status: target not yet established.

## Lead review of round 60 (partial, Sonnet worker): the tower over real checkpoint values; the load-stage joint check (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. 17 modules, each with a clean X21 compile; checker exit 0. Raised limits verbatim:
"[('set_option maxHeartbeats 800000 in', 1)]". That is relative_coherent60, the round 56 limit carried over; the worker
tested removing it and restored it with its reason. No co-author trailers. Axioms propext, Classical.choice,
Quot.sound and pinned externals. The first compile of the class theorem hit Lean's -M7000 limit inside the 8 GiB
slot. It was restructured (ClassTail60, TxTail60), not raised.
Item 1, done. tx_class60_withdrawalV1 takes as parameters the anchor and checkpoint sequences, the lane sequences,
has_checkpoint, the next sequence and the last lane sequences. The map from emitted check to field is in PREMISES.md.
marker_rejects_large_seq60: a checkpoint sequence above 1048576 cannot be withdrawn against, since the checkpoint
instruction does not bound it. That is a liveness note, not a vault-safety issue.
Item 2, load stage only. joint_load60 (AspisCheckpointWithdrawJoint60.lean:48): from a successful checkpoint run h, the
withdrawal's load stage reads exactly the images the checkpoint wrote, with anchor = G, under ObsLoad19. It takes
masterCodec (MasterCodecGoal60) as a premise. The master codec is proved only for has_checkpoint = false with zero
sequences, so a checkpointed master is open: a codec obligation, not a trust row. It also takes validity facts of
the written values that are not yet derived.
ITEM 31 STATUS: NOT yet restorable. The restoration criterion is a compiled joint witness over images that a real
checkpoint run writes. joint_load60 is a theorem under the hypothesis h of a successful run. No source-shaped run
satisfies h yet, and it is not composed with the later withdrawal stages over one account table. Nothing goes to the
owner on item 31 from this round.
Open, in order:
- prove the checkpointed master codec, removing masterCodec;
- derive the validity facts from the encoder's success;
- build a source-shaped checkpoint run satisfying h;
- compose load and class over one account table, with the lane decode returning the deposit's lane;
- history60;
- derive AtSuccessfulSites26 and AtSitesCk59 from item 32.
Status: target not yet established.

## Lead review of round 61 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two modules, each with a clean capped X21 compile; checker exit 0, "raised limits: none";
no co-author trailers; axioms propext, Classical.choice, Quot.sound.
Delivered:
- checkpoint_master_valid61: a checkpointed master passes validation under the stated bounds and nonzero bindings;
- checkpoint_encode_bindings61: nonzero master and deployment bindings, derived from a successful checkpoint encoding.
Not delivered:
- the codec round-trip for a checkpointed master; it stopped at the writer and reader invariants for arbitrary
  sequences, so masterCodec remains;
- the source-shaped checkpoint run;
- the composed witness;
- the derivations from item 32.
Item 31 stays suspended; nothing goes to the owner. The commit message lacks the status line that the brief asked for.
Status: target not yet established.

## Lead review of round 62 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X21 compile exit 0, receipt recognised (1 of 1); checker exit 0, "raised limits:
none"; no co-author trailers.
Delivered (AspisCheckpointEncodeChecks62.lean):
- a successful master encoding implies validation and four nonzero identity bindings;
- a successful checkpoint encoding implies the emitted root-canonicality check returned true.
Converting that check to CanonicalWords11 is open.
Shared obstruction: rounds 61 and 62 both stopped at the same point, the writer and reader invariants for ARBITRARY
u64 sequence fields in the master codec. Under AGENTS.md section 7, the next round does that one obligation only,
with a narrowed brief. masterCodec stays a premise, and item 31 stays suspended.
Status: target not yet established.

## Lead review of round 63 (partial, Codex Terra worker; narrowed brief) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X21 compile exit 0, receipt recognised; checker exit 0, "raised limits: none"; no
co-author trailers; axioms propext, Classical.choice, Quot.sound.
Delivered (AspisMasterWord63.lean): the generic u64 little-endian list writer and reader round-trip at an arbitrary
offset, symbolic and with no concrete unfolding. This is the first of the three field lemmas.
Not delivered:
- its connection to the emitted master writer and reader;
- the bool byte and 8-entry array lemmas;
- MasterCodecGoal60.
masterCodec stays a premise, and item 31 stays suspended.
Next: the same narrowed brief, continuing from AspisMasterWord63.
Status: target not yet established.

## Lead review of round 64 (Codex Terra worker; narrowed brief): the checkpointed master codec (soundness lead, session zk-a9, 24 November 2026)

Accepted. 11 modules, each with a clean capped X21 compile, receipts recognised (11 of 11); checker exit 0, "raised
limits: none"; no co-author trailers.
Item 1, done: MasterCodecGoal60 is proved for checkpointed masters, through symbolic sequence writer and reader lemmas
built on round 63's word round-trip. This clears the shared obstruction of rounds 61-63.
Correction accepted (compiled counterexample): the brief's "arbitrary has_checkpoint" was too wide. The validator
rejects has_checkpoint = false with a nonzero next sequence. The two valid cases are covered by two codecs:
master_codec3 for false with zero sequences, and the new codec for true.
Item 2, done: CanonicalWords11 is derived from a successful checkpoint encoding, and joint_load64 restates joint_load60
WITHOUT the masterCodec premise.
Still open for item 31:
- a source-shaped checkpoint run satisfying joint_load64's run hypothesis;
- the remaining round 60 observation premises;
- the composition with the later withdrawal stages over one account table.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 65 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X21 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: checkpoint_roots65 (AspisCheckpointRoots65.lean:10). Under the adopted item-33 rows, the checkpoint's
each_ref and map succeed and give the lane roots in order. No checkpoint run is constructed yet.
The worker's blocker: Vec.into_boxed_slice and Box<[T]>-to-[T; N] try_from, with no contract in the lane's directory.
LEAD POINTER: both are INSTANCES OF AN ADOPTED CLASS, AllocatorABICompilerSourceToELF + TrustedStd
(JOIN-STATEMENT-CENSUS-20261118.md lines 86-88 and 125-126; JOIN-STATEMENT-20261118.md line 111), with the census's
stated contracts:
- try_from: Ok iff the slice length is N, same allocation, and Err returns the box unchanged (argument-determined);
- into_boxed_slice: the same elements, with any reallocation the allocator's.
No owner row is needed. The next round writes these two as Lean contracts citing that class and continues.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 66 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Three X21 compiles, receipts recognised (3 of 3); checker exit 0, "raised limits: none";
no co-author trailers.
Delivered:
- Lean contracts for Vec.into_boxed_slice and Box TryFrom, citing the adopted class AllocatorABICompilerSourceToELF +
  TrustedStd;
- a conditional eight-element boxed-conversion helper that keeps the allocator-success observation, an observation
  of the class (SDK-OBS), not a new row.
Not delivered: the individual lane decodes and the vector pushes; the source-shaped checkpoint run; the composed
witness. Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 67 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X21 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: checkpoint_lane_boundary67. The emitted checkpoint lane-account decoder succeeds for a valid symbolic lane
image with a positive, bounded tree index, under the stated account metadata and SDK observations.
Not delivered: the eight vector pushes (six elaboration attempts failed), the source-shaped checkpoint run and the
composed witness. Item 31 stays suspended.
Next-round guidance: prove ONE generic push lemma (Vec.push under its adopted std row, length + 1 and the last element
appended), then the eight pushes by induction over a list of eight decoded lanes, not by eight concrete unfoldings.
Status: target not yet established.

## Lead review of round 68 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Three X21 compiles, receipts recognised (3 of 3); checker exit 0, "raised limits: none";
no co-author trailers.
Delivered: a generic Vec.push lemma, a list-induction lemma, and the eight-push instance. The obstruction of round 67
is gone.
Not delivered:
- connecting the emitted decoder loop's interleaved lane reads and pushes to the boxed conversion;
- the source-shaped checkpoint run and the composed witness.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 69 (Codex Terra worker): no deliverable (soundness lead, session zk-a9, 24 November 2026)

No proof, record or compile. The worker fast-forwarded the branch to the landed round 68 and stopped.
Finding accepted, and a correction of my brief: the emitted checkpoint decoder is NOT a loop. It is eight expanded
read/decode/push branches, so "induction over the loop index" did not apply.
Route for round 70: one branch lemma, generic in the lane index i and the incoming vector. Branch i reads account i,
decodes it (checkpoint_lane_boundary67), and pushes the decoded lane (round 68's generic push), giving the vector with
one more element. Apply it eight times in sequence by rewriting, never unfolding the decode. Then join with round 66's
boxed conversion and checkpoint_roots65.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 70 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X21 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers. The checker's note of an "older review file modified" refers to the lead's own appended reviews in this
file, which is the standard practice.
Delivered: checkpoint_branch70, the branch lemma for one symbolic read/decode/push fragment. It keeps the indexed-read
equation, lane validity, a positive tree index, account metadata and SDK observations.
Not delivered: its application to the eight expanded branches, the join with the boxed conversion, the source-shaped
checkpoint run and the composed witness. Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 71 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X21 compile, receipt recognised (four earlier elaboration failures recorded as
non-receipts); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: checkpoint_continue71, a helper with no hypotheses that factors one read/decode/push branch followed by an
arbitrary continuation, without unfolding the decoder.
Not delivered: the eight rewrites with checkpoint_branch70 and this helper, the boxed and roots join, the
source-shaped checkpoint run and the composed witness. Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 72 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X21 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: checkpoint_expanded72 (AspisCheckpointExpanded72.lean:49), with no hypotheses. The emitted decoder is
factored into its eight ordered branch computations, keeping the error paths and the boxed-conversion tail.
Not delivered: applying checkpoint_branch70 to each branch (success of all eight), the boxed and roots join, and the
source-shaped run. Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 73 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Four X21 compiles, receipts recognised (4 of 4); checker exit 0, "raised limits: none"; no
co-author trailers. Process note: one failed compile was repeated unchanged after an edit script failed. The record
names it and it is not evidence, but unchanged reruns are against the rules; the next brief repeats the rule.
Delivered: the eight ordered decoder branches succeed under the stated lane and SDK observations, joined with the boxed
conversion and the ordered roots. The decoder half of the checkpoint run is complete.
Not delivered: the checkpoint handler run over one twelve-account table (account observations, planning, account
creation or reuse, and the writes), and the composed witness. Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 74 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (9 of 9); checker exit 0, "raised limits: none"; no co-author
trailers. The record states that no unchanged failed compile was repeated.
Delivered:
- the concrete checkpoint instruction wire decodes;
- for one twelve-account table, the exact-count and unique-key checks succeed, and the account and lane-slice indices
  resolve.
New contract: poolSharedSliceArrayNe74, the length-sensitive slice/array inequality for the shared-reference external
reached by the checkpoint decoder. It is placed under CoreArraySliceOps and used as a hypothesis, not an axiom.
REVIEW POINT: the next round must cite the adoption record that covers this external, the owner std-rows batch of 19
November or the CoreArraySliceOps class entry, and quote the line. If none covers it, state it in one plain sentence
as a candidate std row; do not use it as settled.
Not delivered: the account observations, planning, account creation or reuse, the writes, and the composed witness.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 75 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X21 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none"; no
co-author trailers.
Adoption point resolved: poolSharedSliceArrayNe74 is listed in JOIN-STATEMENT-CENSUS-20261118.md:111 as an "INSTANCE OF
ADOPTED CLASS (D:600; R:3)" under CoreArraySliceOps. It is settled at that status.
Delivered: the payer and System-account precheck under explicit account and SDK observations, and the eight ordered
lane-slice indices.
Not delivered:
- joining the lane and master observations, planning, account creation or reuse, and the writes into one successful
  checkpoint run;
- the composed witness.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 76 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (3 of 3); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: checkpoint_master_from_image76. The checkpoint master decoder succeeds for a writable master under the stated
codec, account-observation, key and PDA hypotheses.
Not delivered: the JOIN into one successful handler run. Rounds 73 to 76 have each added one boundary lemma. The next
round is narrowed to the join alone, with the pieces listed.
Status: target not yet established.

## Lead review of round 77 (partial, Codex Terra worker; narrowed brief) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (4 of 4); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: checkpoint_reuse77, the reuse step for a program-owned checkpoint account.
The worker identified the three handler steps that still have no piece:
- positive planning on this table;
- zeroed-account validation;
- the writes.
checkpoint_run_stored60 presupposes the successful run, so it cannot supply the writes.
Next: those three steps, each alone, then the join (checkpoint_run_success77). Item 31 stays suspended.
Status: target not yet established.

## Lead review of round 78 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (3 of 3); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered:
- (a), part: the table's alias-free gate. Positive planning, fresh-PDA selection and encoding are open.
- (b): zeroed-account validation for the program-owned reuse branch, under the stated account, borrow, balance and rent
  observations.
- (c): the emitted two-write path, under the stated primitive read and write observations.
Not delivered: the rest of (a), and the join. Item 31 stays suspended.
Next: finish (a) (positive planning on this table, PDA selection, encoding), then the join.
Status: target not yet established.

## Lead review of round 79 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (4 of 4); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: checkpoint_fresh_reuse79. Fresh-PDA planning selects the program-owned reuse branch, under explicit account
metadata and zero-image observations.
Not delivered:
- positive pure planning (the planner, the checkpoint address and the encoders succeeding together on the table
  premises);
- the join.
Item 31 stays suspended.
Process change: the next brief runs two consecutive passes (rounds 80 and 81) with one lead review.
Status: target not yet established.

## Lead review of rounds 80 and 81 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (5 of 5); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 80: checkpoint_lane_sequence80 for one lane, under its master, position and sequence-capacity conditions;
- round 81: no theorem; a handoff finding that the planner's first-checkpoint and existing-checkpoint paths need
  different checks, and both need validation of the updated master.
LEAD SIMPLIFICATION: the item-31 witness needs only ONE real checkpoint run, not every path. The next rounds take the
FIRST-CHECKPOINT path only: master has_checkpoint = false, next sequence 0, master_codec3. Prove planning on that path
(the eight lane instances via checkpoint_lane_sequence80, the master and root checks, address derivation, encoders),
then the join over one table. Say in the record that this is the first-checkpoint path.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 82 and 83 (partial, Codex Terra workers, two-pass; first-checkpoint path) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (12 of 12); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered on the first-checkpoint path:
- round 82: the pure plan, the global-root computation and both encoders succeed under the stated canonicality,
  nonzero-binding and lane conditions; and the zero-sequence PDA observation is connected to the reuse selection;
- round 83: checkpoint_planning_join83, joining the pure plan, the address and reuse selection, the encoders and the
  account-planner result. Decoder and table observations stay as premises.
Remaining for checkpoint_run_success77:
- instantiating the planner join with the master and lane decoder outputs, and their root mapping, on one table;
- joining that with the entry checks, the runtime step, zeroed validation (round 78) and the writes (round 78).
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 84 and 85 (Codex Terra workers, two-pass): no theorem (soundness lead, session zk-a9, 24 November 2026)

No new theorem or compile in either round, only handoff records. Checker exit 0, "raised limits: none"; no co-author
trailers.
The useful finding (round 85): the remaining join must keep planned.checkpoint = ck.key for the handler's second
fresh-PDA planning call. Round 82's account-plan theorem exposes that equality; round 83's planning-join conclusion does
not. The workers also report not finishing the required reading, so the brief is too broad.
Shared obstruction (AGENTS.md section 7): the join has stalled two rounds. Next brief: THREE named lemmas only, each
compiled alone, with a short reading list:
- (A) checkpoint_planning_join86: round 83's join, restated so that it also concludes planned.checkpoint = ck.key,
  from round 82;
- (B) checkpoint_decoders_on_table86: the master decoder (round 76) and the eight lane decoders (round 73), with their
  root mapping, instantiated on one twelve-account table;
- (C) checkpoint_run_success86: the join of (A), (B), the entry checks (round 74-75) and the zeroed validation and
  writes (round 78).
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 86 and 87 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Process note: the first launch of round 86 (15:42) hung waiting on standard input. It produced no output and no
commit. The lead stopped it and relaunched with standard input closed. Rounds 86-87 below are from the relaunch.
Accepted as partial rounds. Compiles recognised (2 of 2); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: lemmas (A) and (B) of the round 84-85 split.
- (A) checkpoint_planning_join86: planning join.
- (B) checkpoint_decoders_on_table86 (AspisCheckpointDecodersOnTable86.lean:14): the master and eight lane decoders,
  with their ordered root mapping, on ONE twelve-account table.
- Hypotheses: codec, account, allocation and SDK observations only.
Not delivered: (C) checkpoint_run_success86. Round 87's join notes (BORROW-FIX-ROUND87-20261118-evidence/JOIN.md) give
an exact assembly order:
- masterValue3 in (B);
- slot 0 and the lane slice in (A); slot 9 as the checkpoint account;
- planned.checkpoint = ck.key lets checkpoint_fresh_reuse79 discharge the handler's second plan_fresh_program_pda;
- then the instruction, count, uniqueness, table-view and payer checks, checkpoint_reuse77, checkpoint_zeroed78 and
  checkpoint_writes78, in handler order.
Next: (C) as ONE compiled theorem, following JOIN.md, with its assumptions listed and classified. Item 31 stays
suspended.
Status: target not yet established.

## Lead review of rounds 88 and 89 (Codex Terra workers, two-pass): checkpoint_run_success86 PROVED (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (7 of 7) in X21; checker exit 0, "raised limits: none"; no co-author trailers.
checkpoint_run_success86 (AspisCheckpointRunSuccess89.lean:16) is proved. It gives a successful first-checkpoint
handler run on the reuse path, over one twelve-account table. It joins:
- the decoded master and lanes (round 86 B);
- planning (A);
- checkpoint reuse (77, 79), zeroed validation (78) and the writes (78), on the planned images.
This is the first source-shaped checkpoint run, the object item 31 needs.
REVIEW POINT on the premises (joint-real-satisfier rule).
- Round 88's version took two write-success observations quantified over EVERY image of the relevant size.
- Round 89 narrowed them to images produced by successful encoders. That is better, but still universal over a class.
- The adopted observation form, as in rounds 23, 34 and 53, is an observation at the run's OWN arguments. The two
  write observations should be stated for the planned images only, i.e. the images this run writes.
- Item 32 (row R) has not been used to derive them; the round 89 record says so.
- The remaining premises are codec, account, PDA, allocation and rent observations, and domain conditions, all to be
  listed by class in the composition round.
Next: (1) restate the two write observations at the planned images. (2) Compose the withdrawal stages (round 53's
relative_whole_and_consistent53 path) over the images THIS checkpoint run writes: anchor = G from the written
checkpoint, lane roots from the written lanes. Then write the "Item 31 scope" paragraph for the owner. Item 31 stays
suspended until that witness compiles.
Status: target not yet established.

## Lead review of rounds 90 and 91 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (9 of 9) in X21; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered, part (1) of the rounds 88-89 review:
- checkpoint_run_observations91 (AspisCheckpointRunObservations91.lean:17) exposes the planned master and checkpoint
  images, and requires write success ONLY at those images. These are observations at the run's own arguments, the
  adopted form. Accepted.
- Round 90's intermediate version also took an actualPlan premise identifying the planner result. Round 91's form
  exposes the images directly and supersedes it.
- The write observations are still not derived from item 32 (row R). That stays recorded as a remaining refinement;
  it is not a blocker for the witness.
Not delivered: part (2), the withdrawal composed over these images.
Next, ONE deliverable: the composed witness.
- Identify the generalised round-60 withdrawal witness's master and checkpoint images with this run's written
  encodings.
- Take the selected lane from the decoded checkpoint lanes, and the anchor = the written global root G (round 57).
- Compile, list the premises by class, and write the "Item 31 scope" paragraph.
Status: target not yet established.

## Lead review of rounds 92 and 93 (Codex Terra workers, two-pass): no theorem; the join split into four lemmas (soundness lead, session zk-a9, 24 November 2026)

No theorem in either round. Checker exit 0, "raised limits: none"; no co-author trailers. (The first launch of
rounds 92-93 was stopped within a minute because of a lead brief error, a placeholder collision, and relaunched with
corrected briefs.)
Useful finding (round 93):
- the direct round-53 witness fixes checkpoint sequence 1 and an uncheckpointed master, while the first-checkpoint run
  writes sequence 0 and an updated master. So round 53 is the WRONG witness to compose.
- The generalised round-60 witness supports those values, and round 64 discharges its master-codec premise.
The composition target is therefore the round-60 witness.
Next, FOUR lemmas, each compiled on its own before the join:
- (a) the round-60 witness's master image = round 91's planned master image;
- (b) its checkpoint image = round 91's planned checkpoint image, sequence 0;
- (c) the selected withdrawal lane's root = the corresponding decoded checkpoint lane root (round 86 B);
- (d) the withdrawal anchor = the written global root G (rounds 57-58: Global57, lane_path57, leaf_to_global58);
- then the join, the premise audit (pre-write and post-write account observations consistent), and the "Item 31
  scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 94 and 95 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (17 of 17) in X21; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: the four bridge lemmas (a)-(d) of the rounds 92-93 review:
- master and checkpoint image equality, conditional, with the conditions listed in the record;
- the decoded lane-root mapping;
- planned root, withdrawal anchor and leaf path.
Round 95 partly duplicated round 94's helpers. It did not read round 94's record first, and the lead's second-pass
brief did not tell it to. From now on every second-pass brief says: "FIRST read the previous round's record and
continue from where it stopped."
Process: the reused compile runner printed a stale stored revision; the records give the true parent and the compiled
source hashes. Accepted. The runner's printout must not be cited as the revision.
Next, ONE deliverable: the join. Combine:
- round 91 (checkpoint_run_observations91);
- round 86 B;
- the round 94-95 bridges;
- the generalised round-60 withdrawal witness with the round-64 codec,
into one compiled theorem. Then the pre-write and post-write observation consistency audit, the premises classified,
and the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 96 and 97 (Codex Terra workers, two-pass): a modelling finding, and where the join belongs (soundness lead, session zk-a9, 24 November 2026)

Compiles recognised (18 of 18); checker exit 0, "raised limits: none"; no co-author trailers.
FINDING (round 96 compiled checkpoint_borrow_conflict96; round 97 audit). Composing the checkpoint run and the
withdrawal over ONE shared data cell derives False. The withdrawal's borrow contract quantifies over every successful
read of the cell, so the pre-write decode (read by the checkpoint) and the post-write decode (read by the withdrawal)
would have to be equal. The worker correctly says this does not show that the real execution fails.
LEAD DIAGNOSIS. This is the wrong composition layer, not a protocol issue.
- The Layer 1 contracts (borrow, data cell, AccountInfo) describe ONE invocation. A data cell is per invocation.
- The checkpoint and the withdrawal are two separate TRANSACTIONS. Each has its own invocation, account infos and
  cells.
- The link between them is Layer 2: the physical account state threaded by Transactions13, i.e. the checkpoint
  transaction's post-state image is the withdrawal transaction's pre-state image.
- That is exactly thread_obligation43, the GAP 2 of the round 43 review: a joint witness where one transaction's
  post-state and the next one's pre-state agree, except on fee payers and nonce accounts.
ROUTE for the join:
- (1) keep the two Layer 1 witnesses separate, each with its own invocation and cells: round 91's checkpoint run and
  the generalised round-60 withdrawal;
- (2) prove that the checkpoint transaction's physical post-state on the master and checkpoint accounts equals the
  planned images (round 91's writes, through the adopted write and copy rows);
- (3) take those images as the withdrawal transaction's physical pre-state (Transactions13 threading), and the
  withdrawal's observations at those images;
- (4) apply sequence_solvency58 / layer2 to the two-transaction history.
No single cell is shared, so there is no conflict. Then the premise audit and the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 98 and 99 (partial, Codex Terra workers, two-pass), with the template for the endpoint (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (19 of 19) in X21; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: checkpoint_two_writes98, the planned master and checkpoint images on a constructed two-write state.
OBSTACLE (round 99): identifying that state with the COMMITTED transaction's post-state. Transactions13 threads given
endpoints; it does not derive them.
LEAD POINTER: the deposit already solved this. deposit_layer2_plug17m (AspisWithdrawLayer2Plug18.lean:82) ties one
invocation's effects to the ObservedTransaction13 endpoints through:
- committed (t.1.committed = true);
- rootEnumeration and soleRoot (the root instruction is this invocation);
- threading: Thread21 t.1.instructions t.1.entry t.1.tentative, which connects the instruction executions to the
  tentative states;
- receiptAssembly and onlyPool.
So t.1.after is the committed tentative state, and that is built from the root execution's writes.
Do the same for the checkpoint:
- a checkpoint_layer2 plug with the same transaction facts as the deposit plug;
- t.1.after on the master and checkpoint accounts = round 98's written images.
Then:
- the withdrawal transaction's t'.1.before = t.1.after (Transactions13);
- the withdrawal's separate invocation observations at that state;
- sequence_solvency58 on [checkpoint tx, withdrawal tx].
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 100 and 101 (Codex Terra workers, two-pass): the plug alone is not enough; the checkpoint needs its own Layer 1 statement (soundness lead, session zk-a9, 24 November 2026)

No theorem in either round. Checker exit 0, "raised limits: none"; no co-author trailers.
FINDING (round 101), accepted. The transaction facts of the deposit plug do NOT by themselves place the written images
in the committed state:
- Execution21 allows a successful Pool root with an ARBITRARY tentative state;
- Thread21 threads that state without connecting it to the write occurrences.
This is a counterexample to the inference my rounds 98-99 review proposed, not to the real execution. My pointer was
incomplete. The deposit plug works because its Layer 1 statement, Statement17m, supplies the physical properties of
the root execution: the Frames4, TokenEffects4 and Scope4 clauses. Those are derived from the source-shaped run through
the OBSERVATION hypotheses (Obs14 in rounds 14-23; Obs53 for the withdrawal), the source-run-to-physical-tree link the
round 58 review named.
ROUTE: give the checkpoint the deposit's two-layer shape.
- (1) Statement_checkpoint: a Layer 1 statement whose conclusion includes a frame clause, i.e. the root execution's
  tentative state on the master and checkpoint accounts equals the run's written images, with every other account
  unchanged in data. It is derived from round 91's source-shaped run plus observation hypotheses at the run's own
  arguments, in the Obs14 and Obs53 form; item 32 (row R) is available for the call-site occurrence.
- (2) A checkpoint Layer 2 plug consuming it, as deposit_layer2_plug17m consumes Statement17m.
- (3) Then the two-transaction composition.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 102 and 103 (partial, Codex Terra workers, two-pass), with exact deposit templates (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial. Compiles recognised (20 of 20) in X21; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: checkpoint_write_frame102, the data frame that follows from ordered write occurrences when those
occurrences are supplied. Round 103 produced nothing.
Missing: the occurrences themselves, i.e. that the run's two planned write sites are physical-state occurrences in the
root execution.
EXACT TEMPLATES. The deposit solved this exact step, in these files (docs/research/future-version/lean/refine/):
- AspisDepositExecution14.lean, Obs14 (line 22). The observation bundle at the run's own arguments includes ObsWrite13
  (defined in AspisDepositLoadWrite13.lean), and the data and lamports projections through cells (PoolCellBytes) and
  lamports (PoolCellLamports). These "cells" ARE the physical data cells.
- AspisDepositFrames16.lean, with AspisDepositFrameCounter16.lean and AspisDepositFrameGap26.lean: the derivation of
  Frames4 from those observations, via the adopted round-10 write and copy rows.
Copy both for the checkpoint:
- ObsWriteCk, the checkpoint's write observation at its two planned images, over the same cells;
- the Frames derivation, giving the occurrences that checkpoint_write_frame102 needs;
- Statement_checkpoint (Layer 1);
- then the plug and the composition.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 104 and 105 (partial, Codex Terra workers, two-pass): the missing link is the checkpoint's AtSuccessfulSites (soundness lead, session zk-a9, 24 November 2026)

Round 104 accepted: the checkpoint entry cells connected. Compiles recognised (22 of 22); checker exit 0, "raised
limits: none"; no co-author trailers. Round 105 made no commit; its finding is accepted.
FINDING (round 105). With the current premises, a physical root that matches the entry cells, has an empty direct-CPI
list and has one atom with an ARBITRARY post-state satisfies AtSitesCk59 and item 32 (row R). So the written images
are not forced. This is a gap in the premises, not a counterexample to the real execution.
DIAGNOSIS. The deposit's link is AtSuccessfulSites10 (AspisDepositLayer1Statement10.lean:145). Its classification
table is in BORROW-FIX-ROUND10-20261118.md:122-125. It is a conjunction of ADOPTED rows:
- the root/event order and endpoints (RT, join 4(c,d)): "the calls and writes it makes are e's, in e's order";
- copy at the CPI (RuntimeCpi with S2TrustedSdkBorrow);
- the amount effect (SPL-LEGACY-EXEC21);
- the THREE WriteAt10 occurrences (AccountWriteBoundary, adopted 12 November: "after the call, the account's data
  equals the old data with the stated bytes at the stated offset").
AtSitesCk59 carries only the call-site part, so it lacks the write occurrences and the root/event order.
ROUTE: AtSitesCk, the checkpoint analogue of AtSuccessfulSites10, built from the SAME adopted rows at the checkpoint's
own sites:
- the root/event order and endpoints;
- the System builder calls (item 32 for occurrence);
- the TWO WriteAt occurrences for the master and checkpoint writes, from AccountWriteBoundary.
No new row is needed, because the rows are per SDK-function class, not per instruction. If the checkpoint's write
calls are NOT in the AccountWriteBoundary class, say exactly which call and why, and stop.
With AtSitesCk, round 102's checkpoint_write_frame102 gets its occurrences; then Statement_checkpoint, the plug and the
composition.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 106 and 107 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (25 of 25) in X21; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 106, AtSitesCk106 and checkpoint_sites_frame106 (AspisCheckpointSites106.lean:13, :33). The occurrence premise
  is built from the round 104-105 route's adopted rows: the join 4(c,d) root/event order and endpoints, and two
  AccountWriteBoundary write occurrences, guarded by the actual plan, preparation and run. Classification accepted.
- round 107: checkpoint_observed_frame107 (AspisCheckpointObservations107.lean:28) derives the two planned images and
  the data frame from entry-cell reads and the planned write observations; checkpoint_endpoint107
  (AspisCheckpointEndpoint107.lean:18) connects a sole committed root's post-state to the transaction's after-state.
The pieces of Statement_checkpoint and the plug now exist separately.
Next, ONE deliverable:
- instantiate them at the round-91 run, i.e. its plan, preparation, write observations and the round-104 cells;
- state and prove Statement_checkpoint and the checkpoint Layer 2 plug;
- then the two-transaction composition with the withdrawal and sequence_solvency58, with the joint-satisfiability
  audit.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 108 and 109 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (28 of 28) in X21 (8 GiB cap, swap 0); checker exit 0, "raised limits:
none"; no co-author trailers.
Delivered:
- round 108: the checkpoint run connected to the physical frame;
- round 109, checkpoint_run_endpoint109 (AspisCheckpointRunEndpoint109.lean:20): the source-shaped first-checkpoint run
  connected to the COMMITTED transaction endpoint, at the planned images.
The checkpoint side of the two-transaction composition is now in place. It keeps the write-success and
physical-occurrence observations; their joint satisfiability is part of the final audit.
Next: the withdrawal side.
- Its entry observations come from its transaction's before-state, which is the checkpoint's after-state, through
  runtime preprocessing. The deposit plug does exactly this with
  preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 (AspisWithdrawLayer2Plug18.lean:82): copy that.
- Then assemble [checkpoint tx, withdrawal tx] in TxClass58 and apply sequence_solvency58.
- Then the joint-satisfiability audit and the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 110 and 111 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (30 of 30) in X21; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 110: the withdrawal entry connected to the checkpoint endpoint;
- round 111, withdraw_checkpoint_reads111 (AspisWithdrawCheckpointReads111.lean:12): the withdrawal's two borrow-read
  byte sequences are the preceding checkpoint's committed image bytes.
Its assumptions (preprocessing, threading, Pool ownership, indices, entry deserialisation, borrow reads) are of the
adopted or observation kinds, and their joint satisfiability is the audit still owed.
Both sides of the two-transaction composition are now connected.
Next, ONE deliverable:
- instantiate at round 109's planned accounts and round 60's withdrawal images; connect the lane and the anchor (round
  94-95 bridges);
- assemble [checkpoint tx, withdrawal tx] in TxClass58; apply sequence_solvency58;
- the joint-satisfiability audit: one concrete tuple satisfying every premise, real-shaped;
- the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 112 and 113 (Codex Terra workers, two-pass): no theorem; the composition split into five lemmas (soundness lead, session zk-a9, 24 November 2026)

No commit in either round. Round 112 traced the interfaces and stopped. Round 113 stopped because the lead's brief told
it to read a round 112 record that did not exist. That is the lead's error: second-pass briefs now say "if it exists".
The one-step composition has stalled for two rounds. Split it, each lemma compiled ALONE:
- (A) the generalised round-60 withdrawal witness instantiated at round 109's planned lane sequences and images, with
  the lane and anchor from the rounds 94-95 bridges;
- (B) the checkpoint transaction as a TxClass58 member (its checkpoint constructor, using checkpoint_run_endpoint109);
- (C) the withdrawal transaction as a TxClass58 member, from (A) and withdraw_checkpoint_reads111;
- (D) sequence_solvency58 applied to [checkpoint tx, withdrawal tx], threaded;
- (E) one concrete real-shaped tuple satisfying every premise of (B)-(D) jointly, then the "Item 31 scope" paragraph.
Deliver in order; a round that compiles (A) alone is progress.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 114 and 115 (Codex Terra workers, two-pass): no theorem; lemma (A) split into three small lemmas from the round 115 join notes (soundness lead, session zk-a9, 24 November 2026)

No theorem. Checker exit 0, "raised limits: none"; no co-author trailers. Round 115's join notes
(BORROW-FIX-ROUND115-20261118-evidence/JOIN.md) identify exactly what lemma (A) lacks. Each part is small, so (A) is
split again, each compiled alone:
- (A1) common lane sequence: the lane-sequence witnesses of the round 94 and 95 image helpers are pointwise equal to
  the eight planned lane indices, so by array extensionality they are ONE array. A pure list or array lemma.
- (A2) lane identity: the conversion between the selected Fin 8 and the emitted lane id, and the withdrawal's routed
  lane (round 60's nullifier routing for inputs.lane.lane_id) = the decoded checkpoint lane at that index.
- (A3) the round-60 class theorem instantiated at sequence 0, successor 1, lseq = mlast = the common array from (A1),
  with the nonzero bindings and hints.next_page = 0, using (A2) for the lane.
Then (B)-(E) as before. Four rounds without a theorem: a pass that compiles (A1) alone is accepted progress, and
stopping to write notes again without a compiled lemma is not.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 116 and 117 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds; theorems again. Compiles recognised (32 of 32) in X21; checker exit 0, "raised limits:
none"; no co-author trailers.
Delivered:
- round 116: (A1), the common lane sequence;
- round 117: checkpoint_routed_lane117 (AspisCheckpointRoutedLane117.lean:11), (A2) at the index level. The
  nullifier's routed lane id selects the checkpoint array index with the same lane id, given the route, its range and
  the checkpoint lane ordering.
Remaining for (A2): the full lane STATE at that index, i.e. the withdrawal's lane image = the checkpoint's written
lane image. Both are decoded from account images that round 111 already ties together (withdraw_checkpoint_reads111:
the withdrawal's borrow reads ARE the checkpoint's committed bytes). So the lane state equality should be decode of
equal bytes, with round 86 B's decoders. Then (A3) and (B)-(E).
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 118 and 119 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (6 of 6 since the last landing) in X21; checker exit 0, "raised
limits: none"; no co-author trailers.
Delivered:
- the full selected checkpoint lane state identified;
- its account key differs from the two checkpoint write accounts, under table-key uniqueness;
- the endpoint frame specialised to that lane, which the checkpoint therefore leaves unchanged;
- identification with the withdrawal lane, GIVEN equal encoded reads.
Remaining for (A2): the encoded-read equality itself. The lane account is not written by the checkpoint (frame), so
the withdrawal's read of it = its bytes after the checkpoint (round 111 and Transactions13) = its bytes before (frame)
= the checkpoint's own read (round 86's borrow observations). That is three equalities, all from existing results.
Then (A3) and (B)-(E).
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 120 and 121 (partial, Codex Terra workers, two-pass): (A3) delivered (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (10 of 10) in X21; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- checkpoint_images121 (AspisCheckpointImages121.lean:13): both planned encodings equal the round-60 values, over one
  planned lane-sequence array;
- checkpoint_withdraw_class121 (AspisCheckpointWithdrawClass121.lean:24): the withdrawal class theorem specialised to
  sequence 0, successor 1 and that array, with the master-codec premise discharged by master_codec64. This is (A3).
Next: the join of the specialised class with the selected checkpoint lane (the round 118-121 encoded-read equality)
and the transaction endpoints; then (B) and (C), the two TxClass58 members; (D) sequence_solvency58; (E) the
real-shaped joint satisfier and the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 122 and 123 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (13 of 13) in X21 (peak 4.93 GB, swap 0); checker exit 0, "raised
limits: none"; no co-author trailers.
Delivered: checkpoint_run_endpoint_lanes123 (AspisCheckpointRunEndpointLanes123.lean:20), the ordered decoded lane
values from the same checkpoint construction as the endpoint.
Next: connect those lanes to the specialised withdrawal witness (checkpoint_withdraw_class121), including its lane
bump; then (B) and (C), the TxClass58 members; (D) sequence_solvency58; (E) the concrete joint satisfier, on the
pattern of RR-SALT round 108: concrete small values, expanding one constructor; then the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 124 and 125 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (20 of 20) in X21 (8 GiB cap); checker exit 0; no co-author trailers.
Raised limits: one declaration-scoped "set_option maxHeartbeats 800000 in". Its comment gives the reason: it composes
twelve proved targets, the registry domain theorem and seventeen-account tables; the default 200000 ends in a whnf
timeout; the digests are separate parameters, and no concrete hash, tree or recurrence is reduced. It is the same
declaration form accepted in round 53. Accepted.
Delivered: checkpoint_withdraw_class125 (AspisCheckpointWithdrawClass125.lean:24), the bump-preserving withdrawal
witness specialised to first-checkpoint values, with the master codec supplied.
Next: join it to the checkpoint's decoded selected lane (round 123) and the written images (round 121). Then (B) and
(C), the TxClass58 members; (D) sequence_solvency58; (E) the concrete joint satisfier on the RR-SALT round 108
pattern; then the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 126 and 127 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (21 of 21) in X21 (8 GiB cap, swap 0); checker exit 0; the one raised
limit is the declaration-scoped entry accepted in rounds 124-125; no co-author trailers.
Delivered: checkpoint_selected_images127 (AspisCheckpointSelectedImages127.lean:19), a conditional join. Under the
physical-read, lane-field and encoding premises, the selected decoded lane = the withdrawal input lane, and the
withdrawal's master and checkpoint images = the planned images. The premise classification is in the round 127
record.
Next: discharge those premises by instantiating with the SAME round 123 endpoint and round 125 witness; then (B), (C),
(D), (E) and the "Item 31 scope" paragraph.
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 128 and 129 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Round 128 accepted: withdrawal account bytes identified. Compiles recognised (22 of 22) in X21; checker exit 0; the
raised limit is the accepted declaration-scoped entry; no co-author trailers. Round 129 produced no file.
Next, ONE instantiation: the round 123 endpoint and the round 125 withdrawal witness TOGETHER. Identify the
nullifier-routed lane and the index-2 tree with the selected decoded checkpoint lane, connect their physical-read
observations, and match the witness's key bytes and encoded images to the checkpoint's. Round 127's
checkpoint_selected_images127 is the conditional form; this round supplies its premises. Then (B)-(E).
Item 31 stays suspended.
Status: target not yet established.

## Lead review of rounds 130 and 131 (Codex Terra workers, two-pass): no theorem; BORROW-FIX PAUSED (soundness lead, session zk-a9, 24 November 2026)

No file in either round. The joint instantiation of the round 123 endpoint and the round 125 witness has not started
in three passes (129-131).
LANE DECISION (lead): BORROW-FIX is PAUSED. It resumes when the lead has written a concrete statement of the joint
instantiation lemma: its exact conclusion, and which conjunct of each witness supplies each premise of
checkpoint_selected_images127. That is lead work, not worker work.
State at the pause: the checkpoint side is complete to the committed endpoint (rounds 86-109, 123); the withdrawal
side is specialised to the first checkpoint (rounds 121, 125); the conditional join exists (round 127).
Remaining: the instantiation, (B)-(E), and the "Item 31 scope" paragraph. Item 31 stays suspended.
Status: target not yet established.
