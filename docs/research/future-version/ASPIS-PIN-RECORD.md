# Aspis pin record

> **1 December 2026.** The pins this page calls current (25693841f3e, and df52e7c2fb56 for the client) were superseded on 23 November by the node-tag pin: source codex/node-tag-20261123 3f7ef8d44b9 (Rust source c88da9f6fbd), recorded in OWNER-DECISIONS-20261118 item 29. The published theorems are built from that pin; the sources of record are listed in `artefact/selection/SELECTION.tsv`. The entries below are kept as a record.

> **18 November 2026, SUSPENSION.** Sequence-level STATE, VAULT-CONFIG and VAULT-CONS theorems are suspended as possibly vacuous: the borrow contract is over-quantified. See [FINDING-20261118-BORROW-VACUITY.md](FINDING-20261118-BORROW-VACUITY.md). Single-occurrence results are unaffected.
>
> **18 November 2026 (later), SUSPENSION WIDENED.** The VAULT-CONS arithmetic contract poolArithmetic16 contradicts any successful positive token transfer, so the round-16 PER-TRANSACTION VAULT-CONS results are suspended too, together with everything that takes that contract as a premise. Earlier statements here or elsewhere that VAULT-CONS solvency is established are superseded. This is a defect of the contract encoding, not of the Pool or of SPL Token. A class audit is running. See the extension section of [FINDING-20261118-BORROW-VACUITY.md](FINDING-20261118-BORROW-VACUITY.md). The release target is unchanged.
>
> **18 November 2026 (evening), SUSPENSION WIDENED AGAIN.** A class audit of every contract of this shape adds: the P1-ACC whole-handler and payment results (terminal_handler_final_step, terminal_process_final_step, payment_process_final_step, physical_payout_without_extraction_bound19), the P1-ACC marker and local copy results of rounds 33, 35 and 36, and, pending a compiled check, STATE-RAW F7 and the VAULT-CONS non-Pool arithmetic. Statements here or elsewhere that give these refinement credit for the real payment path, or that call the marker work done, are superseded. Local single-snapshot results stand with no credit for a changing execution. Not affected: the verifier-side bound, P1-PARSE, NULLIFIER, CAMPAIGN, COMPLETE, redirect resistance. See the second extension of [FINDING-20261118-BORROW-VACUITY.md](FINDING-20261118-BORROW-VACUITY.md) and refine/PURE-STATE-CLASS-AUDIT-20261118.md. The release target is unchanged.
>
> **18 November 2026 (night), FORM OF THE SEQUENCE-LEVEL CLAIM UNDER REVIEW.** BORROW-FIX round 3 compiled the common root of these defects: the emitted Lean is a pure model of one execution in one environment, so one Lean theorem holds one interpretation of the environment-reading externals (clock, stack height, borrows, invocation results, copies), and tying two occurrences to the same emitted external forces equal results (height_pure_link_stop3, equal_arguments_outcomes3; the stack-height rules are contradictory with a successful top-level call, rules_top_success_stop3). The earlier single-theorem form of the sequence-level results (solvency, no double spend, vault configuration as one Lean theorem from contract hypotheses about the emitted code) is therefore WITHDRAWN as a form, pending the owner: its hypotheses were contradictory for real sequences. Two routes are before the owner and neither is adopted here: (a) a per-execution theorem about the emitted handler, a sequence theorem over physical occurrence statements only, and a per-execution join written as a named trust-boundary statement in the adopted compiler, translation and runtime class; (b) a translation whose externals take an explicit environment argument, with re-extraction and re-keying of every proof. Work continues only on what both routes need. No suspension is lifted. The release target is unchanged. See refine/BORROW-FIX-20261118.md, lead review of round 3.
>
> **18 November 2026, DECIDED: the layered form.** The owner chose option 1 (OWNER-DECISIONS-20261118 item 8; given in the soundness lead's session and relayed). The single-theorem form of the sequence-level results is WITHDRAWN, no longer merely under review. Every sequence-level result is to be stated as a Layer 1 theorem about the emitted handler for one execution, a Layer 2 theorem over physical occurrence statements only, and a written, named join statement in the adopted compiler, translation and runtime class, applied once per execution. No new behaviour row is adopted; the join statement is still to be drafted; no suspension is lifted by the decision; the release target is unchanged.
>
> **18 November 2026, runtime row adopted: RuntimeErrorAborts.** If an invoked program ends in an error the transaction fails and control does not return to the caller (OWNER-DECISIONS-20261118 item 9; given in the soundness lead's session and relayed; source the Solana SDK documentation of invoke). With RuntimeAtomic6 it is what lets the layered claim say that a rejected Pool call leaves no trace. The RuntimeStackHeight row is unchanged. No suspension is lifted by this adoption.
>
> **18 November 2026 (night), an ADOPTED ROW IS STATED TOO STRONGLY: RuntimeAtomic6.** As encoded (a failed transaction leaves every account equal to its state before, lamports included) it is false of every real failed transaction, because the fee is still taken from the fee payer and a durable nonce is still advanced. Results that take it as a hypothesis (22 declarations, listed in the third extension of [FINDING-20261118-BORROW-VACUITY.md](FINDING-20261118-BORROW-VACUITY.md)) say nothing about a real sequence that contains a failed transaction; the failed-transaction preservation results of STATE round 6 and of VAULT-CONFIG and VAULT-CONS are suspended with the rest, and "markers survive failed transactions" is superseded until restated. The correction of the row's wording is with the owner (OWNER-DECISIONS-20261118 item 3 is not yet amended). This is a defect of the encoding, not of Solana or of the Pool. The release target is unchanged.
>
> **18 November 2026 (night), atomicity row CORRECTED by the owner.** OWNER-DECISIONS-20261118 item 10 (given in the soundness lead's session and relayed) replaces item 3's sentence by: a failed transaction changes nothing, except that the fee is still taken from the account that pays it and, for a durable-nonce transaction, that nonce account is advanced; no other account changes and no account changes owner; the fee payer and a nonce account are always System-owned. The Lean definition RuntimeAtomic6 (whole-account equality) is superseded where it stands. The results that used the old row stay suspended until restated on the corrected one. A correction of an adopted row, not a new one; the release target is unchanged.
>
> **18 November 2026 (night), the join statement is on record.** [JOIN-STATEMENT-20261118.md](JOIN-STATEMENT-20261118.md), with its per-constant appendix [JOIN-STATEMENT-CENSUS-20261118.md](JOIN-STATEMENT-CENSUS-20261118.md), is the written trust-boundary statement the layered form requires (item 8), resting on items 9 and 10. It adopts no new row, is not a theorem and lifts no suspension. A sequence-level result is re-established only as a Layer 2 theorem with a real-shaped joint satisfier, the Layer 1 theorems for each kind of execution it covers, and that statement.

Status: target not yet established. This record fixes what the proofs will speak about. It proves nothing.

Pinned on 16 November 2026 by the one-transaction lead (zk-73). The pin is final for the on-chain programs and for
privacy.

## The commit

- **Current pin (17 November, evening): `25693841f3e5e57814811a6a05ccb14d4147b957`**, pushed; origin/aspis-next equals it. It is an ON-CHAIN Pool change, owner-approved (OWNER-DECISIONS-20261117 item 7, "yes to all", together with item 1A's bump hardening at the next on-chain change). It is the lane POOL-R3A source commit 4d5140e0925 (branch aspis/pool-r3a-20261117), cherry-picked onto aee17fea8c4. The two change sets touch disjoint files: three Pool files here, client crates in PIN3.
  - The change:
    - AS8C decodes lanes with the Pool-owned-invariant codec (decode_checkpoint_lanes_box_v1). The soundness argument is in the lane README: lanes are Pool-owned PDAs written only by Pool code that keeps the root and frontier relation. Address, owner, master, lane-id, bump, canonicality, capacity, inactive-frontier, genesis, chronology and freshness checks stay. The invariant itself is not proved.
    - The withdrawal signs with the canonical vault-authority bump, derived in the shared planner (vault.withdrawal_vault_authority_v1). It covers the forest settlement and the pair withdrawal. The caller-supplied hint no longer supplies signing seeds.
  - Results:
    - Compute, measured on solana-test-validator and LiteSVM (POOL-R3A and POOL-R3B): AS8C with 0 to 8 occupied lanes stays under 190,000 CU, against failure at 3 or more before (lead-pin-checks/checkpoint-cu-20261117). The retained WALLET-4 state takes 189,429 CU. The withdrawal terminal costs +1,451 CU (1,240,813 to 1,242,264). Deposit, transfer and initialize are unchanged within 7 CU.
    - Heap: checkpoint 7,936 (HB 8,088); withdrawal 13,788 (HB 13,788).
    - Plants: wrong lane id, master, owner, stored bump and a non-canonical authority hint all reject.
    - G-ROUND: 113 of 113 Pool tests pass. Every remaining failure or timeout matches the base run (POOLR3B round-parity and client-attribution receipts; two client tests that time out are kept explicitly).
    - RAC: 190 post-call reads, zero unexplained.
  - ELFs:
    - verifier (measurement 6d0b85c5…, deployable ef97ff9e…), upload and registry are byte-equal to the earlier pins;
    - **new Pool `9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873`**. The lead rebuilt it from this pin's own tree (LEAD-pin-25693841f3e-pool-1) and it is byte-identical to the lane's.
  - **The on-chain emission of record CHANGES for the Pool** (lane run W/pool-r3a/x7/runs/4d5140e0925):
    - Pool Funs.lean 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc;
    - Types.lean 1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8 (Source comments only);
    - templates unchanged.
    Exactly two Funs bodies changed. The verifier's four raw files are byte-equal to X7-d634ff96a62. Why the emission of this pin tree equals the lane's: the only extra difference is PIN3's client files, and check (a) on PIN3 found none of the emitted on-chain items' spans changed.
  - **Re-keying.** The soundness lead's reach check found 18 transitive Pool callers, named by 56 landed lean files (P1-ACC, VAULT-CONFIG, STATE). Until the X21 environment exists and those files are re-compiled against the new emission, every Pool-side result stands for the PRE-R3A emission. The verifier-side results are unaffected.
  - **Devnet:** not yet upgraded. The lead shows the owner the design and gate results first.
- Previous pin (17 November, later): `aee17fea8c4c1a015fe04de70cef1a283be2519e` (PIN3, client-only), fast-forward from dd3a383a63f.
  - It is the privacy lead's PIN3 (branch codex/pv-aspis-pin3-20261117, pushed, evidence head e6c2f8dde9f; report evidence/pv-pin3-20261117/). It is a client-side prover change, owner-approved. The production diff is 70 lines in two files.
  - What changes:
    - C1: the witness compiler rejects non-canonical witness words (canonical scans in pair_forest_trace.rs). Owner, in the privacy lead's session, 17 November: "yes to all", in answer to 'reject non-canonical witness words in the compiler; turn two rare hard errors into ordinary retries; silence the checker's panic output'.
    - C2: a value-0 CHANGE output is allowed in both forest compile entries. A value-0 recipient output is still refused, and the legacy pair_trace.rs is untouched. Owner, in the lead's session, 17 November: "yes to all" (OWNER-DECISIONS-20261117 item 7).
    - C3: EqualCirclePoints and prover-side query exhaustion become Rejected (a retry). Same owner words as C1.
    - The panic-output item is a wallet requirement (HW-SPEC section 12), not a prover change.
  - Receipts, the candidate's own (evidence/pv-pin3-20261117/host/runs/):
    - G0 statement tests (default 311+24, client 317+24, glue 3);
    - G1 four recorded-seed publish hashes equal the pin;
    - G2 four ELFs rebuilt equal to the pins;
    - G4 one union client emission, Funs.lean at -M7200 exit 0, axiom audit 3,359/3,359 with no sorryAx, external delta against CAND2 empty;
    - one end-to-end full withdrawal with change 0 accepted (proof, both transactions and dense checks).
    The ELFs were built at bc0985ae251. The only later change is one line of crates/aspis-r1-cost-probe/src/prover.rs (a `?` written as an explicit match), and prover.rs compiles only under feature "prover" (lib.rs 20-21), which is not in the on-chain builds. The lead confirmed this reuse argument from source.
  - Lead check under the no-rerun rule: (a) only, the on-chain span check on host tree lead/src-cand-aee17fea8c4, gives 3,515 spans and 0 differences. (b) and (c) are covered by G2 and the unchanged ELF inputs; they were not rerun.
  - The full prover suite was not run, and no explicit value-1-note statement test exists: the same path is covered by the full-withdrawal-with-change-0 tests.
  - **The on-chain emission of record is unchanged.**
  - Client emission of record: the PIN3 union emission.
- Earlier pin (17 November): `dd3a383a63f81e33cd14c9b36a846dd8580a1aa7` (CAND2).
  - It is the privacy lead's CAND2 (branch codex/pv-aspis-cand2-20261117, pushed, evidence head 27bf88bea22): the fourth client-side prover change (guard4), owner-approved, plus translation-enabling rewrites of the client witness compiler with unchanged behaviour. There is one source commit, 17 paths, under crates/aspis-r1-cost-probe, crates/aspis-statement and two docs/research/v8-r0-zk-20261009/refine glue files. The lead read the spend.rs change: derive_owner_key and derive_nullifier inline their _with bodies.
  - Primary receipts, the candidate's own on these exact source bytes (evidence/pv-cand2-20261117 on that branch):
    - G2: four ELFs equal the pins;
    - G3: verifier and Pool emissions equal X7-d634ff96a62 after Source-prefix normalisation;
    - G4: one union client emission; Funs.lean ba7fadcf6b23114c9acad5af01727ff2265f542952473756311f10de2954cfbb elaborates at -M7200 (peak 5.67 GB; five -M5000 runs failed on lean::memory_exception and are retained); complete axiom audit of 3,347 declarations, no sorryAx and no unapproved Aspis external;
    - four seed proofs equal a fresh build of ea976ef67b6.
  - The lead's (a)(b)(c) on host tree lead/src-cand-dd3a383a63f8 (`W/lead/candchecks-dd3a383a63f8/`) gave a=0 b=0 c=0: no span differences beyond the listed lines; five ELFs equal; all eight on-chain Lean files, both externals tables and the rows equal; 42 gate lines. (b) and (c) duplicate G2 and G3 on the same bytes. Under the owner's no-rerun rule (17 November) they are not repeated for future candidates. A first run, on a host tree whose archive left out the changed docs glue file, failed in Charon. That was a staging error, recorded in `W/lead/candchecks-dd3a383a63f/`.
  - **The on-chain emission of record is unchanged.**
  - Client emission of record: the CAND2 union emission (G4, the hash above).
  - Owner adoptions of 17 November (OWNER-DECISIONS-20261117 item 6):
    - NULLIFIER-BIND-1 (Poseidon2 collision resistance, a cryptographic assumption, generic level about 2^124);
    - SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21 (trust rows).
    POOL-VAULT-CONFIG21 is deferred as a requirement to be proved.
  - Open at this pin, none blocking:
    - eight new std trust rows for client-only externals: drafted in the 16 November adopted form (evidence/pv-cand2-20261117/client-new-rows.md). Their wording awaits the owner's adoption. Three (Chunks, Chunks::next, slice::chunks) are also reached on chain by Pool hash_fields under the existing CoreSliceIteratorModel row;
    - the test prover::retry_tests::pv_r3a_os_entry_matches_pointer_free_entry was corrected: the old expectation of identical shapes under independent entropy was wrong. One historical refusal at attempt 6 has a cause that is STILL UNKNOWN, and 24 fresh attempts did not reproduce it;
    - no analytic bound on the honest refusal rate;
    - laptop timing is unmeasured (the host median overhead is +0.83%).
- Previous pin (16 November): `ea976ef67b607cd4895de3663cc24d4e05965f87`.
  - It is a second client-side prover change, owner-approved. The parent is df52e7c2fb56 and the tree is 6c7d990fda3f9126970f243b94abcae8da5b4692, equal on every top-level entry to the privacy lead's candidate 39eb1bdfa4ae845f4c265e3925a041c0cae35b2f.
  - Against df52e7c2fb56: crates/aspis-r1-cost-probe/src/prover.rs, with two lines changed in place in prover-only functions and helpers appended, and a new test file compiled only under test with r1p-check.
  - On-chain checks on the candidate's host tree (`lead-pin-checks/cand-39eb1bdfa4a/`):
    - (a) 0 differences, apart from the same two listed lines;
    - (b) all five ELFs equal;
    - (c) all eight on-chain Lean files and both externals tables byte-identical to X7-d634ff96a62, the rows equal apart from the one listed hash, and the same gate set.
  - **The on-chain emission of record is unchanged.**
  - The client emission of record was produced from the candidate commit, whose tree equals the pin commit's, and was not re-emitted (owner's instruction). Raw sha256:
    - Funs.lean bf061146a60190112042dbaf7994d3e47dda9416c55d977286c658f20ea6e947
    - Types.lean 494f2f976a728752dc369f17f95f4845401f1a754b999c5ebcbfb41b5f9290c4
    - FunsExternal_Template.lean 8300f2f50960f25fb3a7ce521a30ceb579ec8d251da15d9158960a4818c903b6
    - TypesExternal_Template.lean 9ea928acb0e5d0e5bfd1d47650bc43c50b75b8a149602736b4b337ee5724ac82
  - The prover timing gate was not run for this move (owner's instruction). It is open and does not block.
- Previous pin, the first client-side prover change: `df52e7c2fb5605594022be85618039da45a7a7e5`, pushed.
  - It is a client-side prover change, owner-approved. The parent is the first pin, 3df10bfced17. The tree is 4441e8c32cb5c881975a421c597ba930f02abcf3, equal on every top-level entry to the privacy lead's candidate 4d19b312746e56243d82857b990acf20f4b5aef8 (`lead-pin-checks/pin3-tree-equality.tsv`).
  - Against 3df10bfced17, two prover files change: crates/aspis-r1-cost-probe/src/prover.rs, with lines appended after the end of the file, and crates/aspis-r1-cost-probe/src/host_sumcheck.rs, with line 116 changed in place.
  - On-chain checks on the candidate's host tree (`lead-pin-checks/cand-4d19b312746/`, check script v2):
    - (a) 0 differences in the 3,515 emitted item spans, apart from the same two listed lines;
    - (b) all five ELFs equal;
    - (c) all eight on-chain Lean files and both externals tables byte-identical to X7-d634ff96a62, the rows equal apart from the one listed span's source hash, and the same gate set (42 pass).
  - **The on-chain emission of record, its hashes and everything resting on it are unchanged.** That includes the trust maps, S1 and the refinement lanes' theorems.
  - Final for privacy on landing, with the client emission of record given under "Client of record".
- First pin, now the parent: `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`, pushed (parent `d634ff96a62d499a5d9553e1fef4983efbc4b9ef`, tree 578d3db79385e7d981115d5fda7c6a6091cb6a01).
  - The parent is the final on-chain head: round 2i + R2I-B, tree cb6f4a4cbcb34f9ab4104e17df5d942e89ff7df5, fast-forwarded from 677d4b17d78 on 15 November.
  - The pin commit is the privacy lead's client candidate `ad4956469732866a4310d4832699d6ca584c136e` (j9, branch codex/pv-aspis-cand-20261115, tree af11d709ab5e3f9d724cf68b54f30a66584278f1) landed as one commit. Every top-level entry other than evidence/ has the tree or blob id it has in ad4956469732: 33 of 34. evidence/ is d634ff96a62's (5c1033cf…), so the candidate's evidence stays on the privacy lead's branches. The table is `lead-pin-checks/pin-tree-equality.tsv`.
  - Against d634ff96a62, 48 files change: 40 under crates/ and tools/, plus 8 in docs/research/v8-r0-zk-20261009/z4, the client-only crate behind r1p-check.
- The pin changes no on-chain item except by two listed exceptions (`lead-pin-checks/`):
  - (a) For all 3,515 emitted item spans (23,999 lines in 70 workspace files; `check_a_spans.py`), there is no text or line change, apart from two listed lines:
    - `r1_semantic.rs:473`: `#[cfg(feature = "prover")]` becomes `#[cfg(all(feature = "prover", feature = "trace"))]`. Neither feature is on in the deployed build.
    - `field.rs:206` in M31::pow: `exp >>= 1;` becomes `exp >>= 1u32;`. The shift amount is 1 either way. On-chain the function is unreferenced and Aeneas does not print it. The client emission needs `1u32` to elaborate.
  - (b) All five ELFs equal the merge's.
  - (c) Both emissions are byte-identical to those at d634ff96a62.
  The checks ran on ad4956469732's host tree. A git archive embeds the commit id, so equality with the pin commit is stated by tree ids.
- Final for privacy: the privacy lead's re-emission of the client from the pin commit (T-pin-reemit) passed; see "Client of record".
- Frozen reference (deployed devnet programs of 12 November): `3d700effcab`.
- Rounds since the freeze: 2a to 2e (earlier); 2f, the Pool's reads after cross-program calls (43f80fd9d67); 2g, the deposit's repeated stored-root validation removed (bb09a9ad384, plus follow-ups 2c262f44f7b and 80a44547ef4); 2h, shared code (6d17913cc58 and cf9838a697c); 2i, the return-data link between verifier and Pool (6d34780d5d0..f75314f3394), with R2I-B's fixed-array output (d634ff96a62). Test-only additions: X8; Stream C's verifier tests (d1d40eddcd2..2fb55442b62); Stream C's Pool tests (5833e9fb228). Doc-comment fix: 677d4b17d78.

## Built programs

All five ELFs were built by the lead twice:
- At d634ff96a62 (host tree lead/src-merge-d634ff96a62, archive 26be16e7…). The verifier and Pool builds each equal lane R2I-B's independent build of the same source.
- At the candidate ad4956469732 (host tree lead/src-cand-ad4956469732, attempts LEAD-cand-ad4956469732-{meas,deploy,pool,upload,registry}-1). All five are equal (check (b)). They are also equal at e653c389b5b, the candidate minus the M31::pow token.

| Program | Build (attempt) | sha256 | Bytes | Frozen bytes |
|---|---|---|---|---|
| Verifier, measurement build (PIN2 Pool id 37hdATMk…, registry 9pWwAcBg…) | `fv_frz_build.sh … aspis` (LEAD-merge-meas-1) | 6d0b85c5bb502d86264b6092a17b0e0114169a4159369ae8ef1b420b1abf5806 | 956,048 | 969,328 (827aaec1…) |
| Verifier, deployable build (Aspis Pool id 4hxEyoU8…, registry 9pWwAcBg…) | `fv_frz_build.sh … aspis 4hxEyoU8… 9pWwAcBg…` (LEAD-merge-deploy-1) | ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9 | 956,048 | 969,328 (6f53dc5a…) |
| Pool | `fv_pool_build.sh` (LEAD-merge-pool-1) | ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e | 347,424 | 340,320 (0553a8bd…) |
| Upload | `lead_prog_build.sh … aspis-upload` (LEAD-merge-upload-1) | 9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874, equal to the deployed ELF | | |
| Registry | `lead_prog_build.sh … aspis-registry` (LEAD-merge-registry-1) | 7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab, equal to the deployed ELF | | |

The deployable verifier embeds Pool 4hxEyoU8… and registry 9pWwAcBg…, the constants of the emission config. The Pool embeds no program id. A deployment that upgrades the Pool in place at 4hxEyoU8… and puts this verifier at a new program id registered in 9pWwAcBg… runs exactly the emission's constants. The deployment is the owner's decision.

## Emission

- Tools: Charon 454586e9, Aeneas 0d21a9ec7bbbb110110cacc14464a47fd71c8705, unpatched. Native Lean 4.36.0-rc2 with the Aeneas library and Mathlib 9d581dfff2e41de989072ea63abf3daf69311520.
- **Environment of record (from 17 November 2026, cutover future-version e5c6d4de07d).**
  - Lean library: the Aeneas Lean library with the owner-approved one-line change to Discriminant instance names (option A; built at W/x20/aeneas-objs). The emitted Lean is unchanged.
  - Program objects: the jointly packaged verifier and Pool (W/x20/joint/out), with every landed proof module rebuilt from committed sources in the REBUILD-X20 committed-tree replay.
  - Path files: `env/x20/lean_path_{verifier_bind,pool_bind,joint}.txt` (sha256 f28195e4…). No root holds a symlink.
  - Gate: approved at ac47293cd0f, with the round-8 delta at 36f009c6289. In the round-10 check, the first-resolving object of all 1,485 non-exception modules matches its committed source hash, and there are no shadowed copies.
  - Record: `CUTOVER-X20.md` and `refine/REBUILD-X20.md`.
  - The unbound path for the three R-BIND record modules is `env/x20/lean_path_unbound.txt` (sha256 3b092fc9…), with hard links in place of symlinks; it was landed at the merge after e5c6d4de07d (rebuild round 11). With it, every landed module apart from the four tooling exclusions has a committed path, free of symlinks, that it compiles on.
  - The previous environment (p0/lead/lean_path_*_bind.txt) is retired and kept.
- **X21 cutover (17 November 2026, evening; pin 25693841f3e, future-version 82eec21031a).**
  - Pool-dependent modules: the environment of record is `env/x21/lean_path_{joint,pool_bind,verifier_bind}.txt`
    (sha256 f622813c…) and `env/x21/lean_path_unbound.txt` (4e3c808f…), sealed by env/x21/SHA256SUMS. Program objects
    are at W/x21env/joint/out, against W/x20/aeneas-objs. All REBUILD-X20 roots are excluded, so a Pool-dependent landed
    module resolves only after it is re-compiled in X21 (guard test in evidence/aspis-extraction-20261112/x21-env/).
  - Every landed module that reaches AspisX2 counts for the new pin only once it has a clean X21 compile. Until then it
    stands for the pre-R3A Pool emission. The landing checker reports X21 compiles from now on.
  - RE-KEY COMPLETE (17 November, late): every landed Pool-dependent module has a clean X21 receipt (Stream A 233 of 233, aspis/rekey-x21-20261117; STATE 26 of 26, refine/STATE-REKEY-X21-20261117/). So every landed Pool-side theorem stands for the pin 25693841f3e, with the one recorded statement change (the findCreate binder) below.
  - Verifier-only modules keep their X20 compiles. The verifier emission is byte-identical, and its program objects are
    reused by hard-link reference.
  - Re-key passes: the soundness lead does Stream A (P1-ACC, VAULT-CONFIG and other importers of the 18 changed-path
    functions); the one-transaction lead does STATE.
  - Statement change in the re-key (lead's narrow exception, 17 November): 12 declarations in 11 files, from AspisPoolFixedIds onward, gain exactly one premise, (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate). That is the contract of the adopted SdkAddressDerivation row, the find/create relation of the pinned solana-pubkey 2.4.0: search 255 down to 1, exhaustion aborts the handler. R3A's canonical bump derivation forces it. Signature diff and satisfier: refine/REKEY-X21-20261117-round5b/. Two other repaired files (AspisPaymentCommonAgreement, AspisPaymentPublicAgreement) are proof-only, with statements byte-identical.
  - The verifier and Pool emissions can now be imported into one Lean environment.
- Compilers (compiler trust class):
  - The emission's MIR comes from Charon's rustc: toolchain nightly-2026-09-17, `rustc 1.100.0-nightly (923c95cdf 2026-09-16)` (RUSTUP_TOOLCHAIN in the run's MANIFEST.json; version read on the host).
  - The deployed ELFs come from cargo-build-sbf 3.1.13, platform-tools v1.52, `rustc 1.89.0` (toolchain 1.89.0-sbpf-solana-v1.52; the build's tool_version.txt). The client is built with rustc 1.94.1.
  - The emission and the ELFs are tied by F1's and F2's fidelity runs against the ELFs, not by the compiler.
- Configuration: features `aspis`, overflow checks off (`fv_emit_cfg_verifier.json`, `fv_emit_cfg_pool.json`).
- Verifier at d634ff96a62: Funs.lean 7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3; Types.lean 83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40; 45 externals (80db3e78…).
- Pool at d634ff96a62: Funs.lean af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13; Types.lean dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35; 74 externals (29f1ad52…).
- The lead's run at the merge (X7-d634ff96a62, consolidated driver W/x7/bin, manifest 4af4760d…) emits all eight raw Lean files byte-identical to R2I-B's emission of the same source.
- Earlier, 677d4b17d78: verifier Funs 69cebbeb…, Pool Funs 0d92e6ef… (superseded by round 2i).
- Re-emission of the candidate's on-chain programs, check (c): X7-cand-ad4956469732, a fresh emission with the trust root of record. Every phase exit 0.
  - All eight raw Lean files and both externals tables are byte-identical to X7-d634ff96a62, so the hashes above are the pin's. This identity does not depend on the tree directory: Charon runs with the tree root as cwd, so every Source comment carries a tree-relative path (crates/…, programs/…, /rustc/…, /cargo/…; none contains /home/). The two runs used different tree directories, lead/src-merge-d634ff96a62 and lead/src-cand-ad4956469732.
  - The gate summary is the same set of lines (42 pass).
  - The rows tables are equal except for the source_sha256 of verify_finish_unobserved, the span that holds the listed line (`rows_cmp.py`, which recomputes both hashes from their trees).
  - The LLBC differs from e653c389b5b's, the candidate without the M31::pow token, only in M31::pow's declaration.
  - Record: `evidence/aspis-extraction-20261112/lead-pin-checks/`.

## Gates (ASPIS-PIN-RULES section 3)

Gate run of record for the on-chain programs: the lead's merge run X7-d634ff96a62 (`lead-merge-d634ff96a62/`, future-version 23c20100b03).
- Driver: the consolidated driver, Y1's `host-final/` plus X7F's fold-in plus R2I-B's checks, installed as `W/x7/bin` (manifest 4af4760d…).
- Input: a fresh emission of aspis-next d634ff96a62, with the soundness lead's maps as the trust root by hash.
- Result: 42 of 42 verdicts pass, including the R2I gates (R2IB-output-value, R2I-sites, R2I-RAC coverage and teeth, R2I-CPI teeth). Phases emit 15:14, native 3:37, post 48:04, sbf 4:19, all exit 0.
- At the pin's source: the candidate run X7-cand-ad4956469732 gives the same set of gate lines (42 pass), with the maps of record (research 3dbb6b35d88) as trust root.
- Earlier run of record: Y1-final-pin-677d4b17d78-*, superseded by round 2i.

Every gate passes on both programs:
- (i), (ii), (iii), (iii'), (iv), (iv'), (iv-c).
- (v): the sequence form against references derived from the frozen source. Passes for both programs in the merge run and in the candidate run. The form with cross-program calls as path steps passed on the 677d4b17d78 emission (LEAD-g5calls-pin-1, record `lead-g5calls/`) and on four earlier emissions (Y3C-calls-1). Call amounts and the verifier call's full account list are compared dynamically only.
- (vi), (vii), (viii).
- (viii'): 190 post-call reads, each with a reason.
- (ix): rule B, the C/D rows, and E1 to E3 with the keeps confirmed by Y2.
- ix-C rows, C2 and C3:
  - in the merge run, against the soundness lead's f75314f3394 maps taken by hash;
  - rerun with the committed maps of record (research 3dbb6b35d88; LEAD-trustpin-d634ff96a62-1);
  - in the candidate run, with the maps of record;
  - ix-teeth 24 of 24 in each.
- (x): library writes, for both programs.
- The deposit-decoder gate.
- (xi): borrow confinement.
- SBF stack offsets at the merge: equal to the frozen build's, 34 of 34 and 28 of 28. At the pin's source the compiler's reports move for two unreached functions per program (eval_message, row_eq_weight; every over-limit function is reached=no from the root). The linked ELFs are byte-identical to the merge's, so the deployed stack use is unchanged (`lead-pin-checks/README.md`, "SBF stack report").

Every plant fired. The lead's decisions are in ASPIS-PIN-READINESS.md (gate (x)'s on-chain verdict; the three reviewed borrow sites).

## Behaviour of the pinned programs against the frozen ones

- Round gate on 80a44547ef4 (lane F3, `W/rounds/r2g-80a44547ef4`): PASSED. Every suite passed except the 25 known failing program tests, and no base test changed outcome. The mutant campaign was byte-identical to the frozen gate's. Recorded payments and redirects were checked.
- Compute: heaviest payment 1,264,085 at d634ff96a62 (+1,675, +0.133 % on frozen 1,262,410). Of that, +50 is R2I-B's against 677d4b17d78 and +62 against round 2i, from the array returned by value. The owner accepted round 2h's +35 per verify (relayed by the privacy lead); the soundness lead re-signed the CU gate for R2I-B. Every deposit is under 1,400,000 (worst 1,351,161 at page rollover; frozen deposits into non-empty lanes 2,003,720 to 2,020,775). Initialize 100,172.
- Heap of successful executions (lane HB, `heap-bound/`; the source bound equals the measured maximum in every handler): verifier settlement 103,876 of 262,144, close 240; Pool initialize 25,351 of 32,768 (all ten creations topped up; 77 %, the tightest), checkpoint 8,088, deposit 13,174, settlement 13,788. Earlier figures: Stream C's initialize 23,983 with the master prefunded; R2G's deposit rollover 13,022. Availability evidence for LF-2, not a proof; any round touching Pool initialize, or adding an allocation, reports its high-water.
- Independent reviews (Stream C) of every round: 2a to 2e, the 2f fix, 2g with its delta, and 2h found no input whose on-chain outcome changes, except by compute. Lane V2G reviewed 2g.
- LiteSVM against the frozen Pool: 77 of 77 identical (Stream C). The rejected first form of 2f aborts in the 27 review cases.
- Differential tests against frozen bodies: X8; Stream C's verifier and Pool tests (about 64k Pool handler cases). Five held-borrow classes are outside the deployed entry domain (row S2-ENTRY, obligation O-BORROW).

## Fidelity of the emission (Rust and ELF against emitted Lean)

- Verifier (lane F1 series):
  - F1B on R2I-B's emission: 9 devnet program cases and the return-data link table agree across emitted Lean, host Rust and the deployable ELF ef97ff9e… in LiteSVM.
  - The 326 verify-level inputs and 14 traces carry over from round 2h: none of the five changed declarations is in the 954-declaration reached sets (hash d1189378…).
- Pool (lane F2 on round 2i's emission, unchanged at d634ff96a62): 327 of 327 identical against the Pool ELF ef97f4f2… at the real compute limit, with the form-6 boundary realised by its contract.
- Host against SBF digests (lane F3F on d634ff96a62): verifier 80 runs, 34,904 digests equal; Pool 12 comparisons equal. Target-dependent sites: SolanaDigest::digest_into and runtime_stack_height_v1 only.

## Trust inventory

- Maps of record: research 3dbb6b35d880f5124de55a9e48595aa34515a849, the soundness lead's maps at d634ff96a62. The lead's rerun of the trust gates with them, LEAD-trustpin-d634ff96a62-1 (`lead-merge-d634ff96a62/trust-of-record/`), passes: ix-C rows, C2 and C3 for both programs, teeth 24/24.
  - Verifier 0c712150… (45 rows); Pool 449a328f… (74 rows); 0 unmapped.
  - Changelog section "Round 2i", with the merge paragraph.
  - S1 and the refinement plan are re-keyed to d634ff96a62 in research 8149aa2cdef9f0959b0def966b910d39403c275a. All 1,289 S1 sites keep their class; 24 Lean site numbers and one Rust line move.
  - S1 erratum (16 November, found by lane P0-ABS, `refine/P0-ABS-20261116.md`). The precondition text at verifier:251 (reduce_u64's first fold) read (x & P) <= 2^31-2, which is false at x = P. It is corrected to (x & P) <= 2^31-1 in research 0dab6164890a2fecb8b0b7e5a337412aaeaa7621. The class and the no-wrap conclusion are unchanged. At that point the S1 file of record became ASPIS-WRAPPING-SITES-S1-WORKLIST-d634ff96a62.tsv at 0dab6164890, sha256 bdd2bd36bbfcc98856fda55baa714afe41c8cdb9a80ffa78192f6d0d14e260cb (superseded by erratum 2).
  - S1 erratum 2 (16 November, F-ABS-3, found by lane P0-ABS rounds 2-3 with compiled witnesses). Three intermediate estimates in the fast-kmul rows were false:
    - the c0.a sum reaches 2^63+2^31;
    - u and v are at most 3P, not P+2(P-1)^2/2^31;
    - the c0.b arithmetic was wrong; its sum is below 2^63+2^35.
    All three values stay below 2^64, so every class and no-wrap conclusion stands.
  - Erratum 2 corrected 28 rows: verifier:623-638, and the identical kernel in fast_pairing.canonical.Q.raw at verifier:5410-5427. Research dde67af04a3005b95ffa7cec8c2648b6f73e8749 has them; its commit message says 26, which is a miscount. The lead checked that only the bounding_precondition and rekey columns change, and that the class column and the row count (1,291 lines) are unchanged.
  - After erratum 2 the S1 file of record was ASPIS-WRAPPING-SITES-S1-WORKLIST-d634ff96a62.tsv at dde67af04a3, sha256 763b1e84ddc3c7272e3bb1cce1fdb448deeaa17532a4c5356a8af627e4f9b9bf (superseded by erratum 3).
  - S1 erratum 3 (16 November, F-ABS-4, found by lane P0-ABS round 4 with compiled witnesses). Rows verifier:2458 and 2495 (qm31_m31_dot) rested on slice-length bounds that the emitted Slice carrier does not carry:
    - "start < len" does not bound start+4;
    - "len < 2^35 for any in-memory slice" is a Rust allocation fact.
    Both rows now state the bound as an explicit caller obligation. Deployed callers pass at most 8 weights. The classes are unchanged (iii and ii).
  - Erratum 3 is research 90fd0362906d25d928893660db8d0cb45759a0e3. The lead checked that exactly 2 rows change, in the bounding_precondition and rekey columns only, and that the row count (1,291 lines) is unchanged.
  - The S1 file of record is now ASPIS-WRAPPING-SITES-S1-WORKLIST-d634ff96a62.tsv at 90fd0362906, sha256 2f75e4bd44698f7a250413da1d5f5db59c3d0e555dce2e65bb99d959ca37c12b.
  - Earlier maps of record: research e0bc86d6672, for 80a44547ef4, now SUPERSEDED.
- Trust rows: research `evidence/pin2-replay-20261111/ASPIS-TRUST-ROWS-20261112.md` at c293f2d2d38 or later. They include:
  - S2-ENTRY;
  - the CPI read boundaries, under RuntimeCpi and S2TrustedSdkBorrow;
  - the library fidelity notes:
    - LF-1: Vec.insert fails at index == len. Not reached on-chain; gate (x) and the reach check are redone at every pin move.
    - LF-2: allocation. Model runs are a superset of Rust runs: acceptance transfers, rejection or abort at an allocation site does not. Heap exhaustion is availability, a measured obligation.
    - LF-3: the enumerate count uses the checked +. One generic lemma covers it, because every inner iterator in both emissions is slice-backed. The site check is redone at each pin move.
    - LF-4: the usize width. Statements are width-generic or take the named hypothesis PlatformWord64, the SBF target fact, listed in the axioms audit.
  - The privacy lead's library-model audit covers the union of 240 library names. Round 1 (OWNER_HOME/aspis-streamb-infra/libmodel/eval-r1/table.tsv) ran 307 cases over 76 control functions, against Rust 1.94.1 release with checks off. Results:
    - 299 cases agree in both emission forms.
    - Model fails where Rust succeeds: only Vec.insert at len (LF-1; client only).
    - Model succeeds where Rust panics: with_capacity at 2^60 and usize::MAX (LF-2).
    - On-chain with_capacity sites: all constant, or bounded by checks before them; the three variable verifier sites are at most 22 and 110 (verifier.rs:179, 191, 192; the guard is at :190).
    - Round 2, the run of record (OWNER_HOME/aspis-streamb-infra/libmodel/LIBMODEL-AUDIT.md and eval-r2/table.tsv):
      - 239 names in the union: client 200, verifier 177, Pool 137.
      - 89 control functions, 345 boundary cases, both emission forms: 337 agree; LF-1 (1 case); LF-2 (2 cases); 4 not evaluable (Option<u32> equality over a bodiless external).
      - No library name used on-chain was found where the model fails and Rust succeeds, on the cases run.
      - LF-3 by reading: all 15 Enumerate uses have a slice-backed inner iterator (verifier 2 ChunksExact and 3 SliceIter; Pool 9 SliceIter).
      - Not done: 32-bit evaluation, kernel-checked evaluation, and the std externals, which are trust rows, not library definitions.

## Client of record

- Crate `aspis-r1-cost-probe` with its default features and `r1p-check` only, at the pin commit.
- **At the current pin df52e7c2fb56** (client-side prover change, owner-approved):
  - The client emission of record was produced from the candidate commit 4d19b312746, whose tree equals the pin commit's. It was not re-emitted from the pin commit (owner's instruction). Its Source comments carry that host tree's directory prefix.
  - It uses Charon 454586e9 + Aeneas 0d21a9ec with zero edits. The four modules elaborate with exit 0. The externals are 16 Aspis-named and 49 others, the same as the previous pin. The only error is the approved volatile_store.
  - Raw sha256, from the privacy lead:
    - Funs.lean 389d5f60b2b442027eaa347464a38c8754f9a833c124cd22b5827ba98d7a734e
    - Types.lean 3dfa79c3775e2eea9216974ec77cb6fc42ffb36f5e686b6055ba634b11492273
    - FunsExternal_Template.lean ed6347f30eab8ed2e9aeed645aeb39029c20de8bf5bce5f3f7e19bc5d1117b18
    - TypesExternal_Template.lean 9ea928acb0e5d0e5bfd1d47650bc43c50b75b8a149602736b4b337ee5724ac82
  - The privacy lead's results on the candidate:
    - four ELFs equal the pins;
    - no existing test outcome changed; the two known prover failures remain, and the new tests pass;
    - the fixture, retry and failing-path table hashes are unchanged, so proofs on ordinary challenges are byte-identical to the previous pin's;
    - the proof formats (57,607 and 55,815 bytes) and the 56,503-byte publication are unchanged.
  - The prover timing gate was not run for this move (owner's instruction). It is open and does not block.
  - Everything below this point describes the first pin, 3df10bfced17, and still holds for it.
- Results on ad4956469732, carried from the privacy lead's run (j9), not rerun by the lead:
  - four ELFs equal the pins;
  - whole-client translation with the unpatched pair (Charon 454586e9, Aeneas 0d21a9ec), zero edits, four Lean modules exit 0;
  - exactly 16 allowed externals;
  - the retry, failing-path and fixture tables;
  - prover suite: exit 101, from exactly the two known failures (public_bytes_match_independent_p1_fixture and equal_circle_points_reject_without_resampling). The 39 other result lines are ok. Receipt T-j9-prover: wall 1:56:17, peak RSS 2,582,128 KiB, swap 0.
  - The long prover and probe suites carry over from ad4956469732 (privacy lead).
- Re-emission from the pin commit (T-pin-reemit, privacy lead, 16 November): passed. The client emission from the pin commit is identical in every declaration to the candidate ad4956469732's. Only the source-tree directory prefix in Source comments differs, because the client driver gives Charon absolute paths.
  - Check: zero differing non-Source lines; after the tree-directory prefix is replaced, the sha256 of each file is equal; a planted one-byte non-comment change was rejected.
  - The on-chain emission does not have this property to lose: its Source paths are tree-relative ("Emission").
- Client emission of record: the pin's own emission, Charon 454586e9 + Aeneas 0d21a9ec, zero edits. Raw sha256, from the privacy lead's receipt pin-emission.sha256:
  - TypesExternal_Template.lean 9ea928acb0e5d0e5bfd1d47650bc43c50b75b8a149602736b4b337ee5724ac82
  - Types.lean 418f3df08421a82f7dba5fdf2cb8bd9f40554cf6d28908c05129f116d50ec171
  - FunsExternal_Template.lean 76edd7107f39d976583fd2b938e03eaa5523801ab6031a86e995e9870449719a
  - Funs.lean 0300f2b03698dec43ab9379be2e9eb95a75ebe5a35a02866982833cc529375a8
  - Host path: OFFLOADS/codex-pv-aspis-pin-reemit-20261116/p2-pin/noabort/raw/ProverAspis/. Evidence commit f3106168a27 on codex/pv-aspis-pin-20261116, privacy lead's branch, not pushed.
- On that emission:
  - all four modules elaborate with exit 0;
  - the externals are exactly the 16 allowed Aspis-named rows;
  - the only translation error and the only sorry body is the approved volatile_store;
  - 49 non-Aspis library externals are listed for the trust inventory.
- The client driver will run Charon from the tree root for future emissions. This emission of record stays as produced.

## Effects behind pure external signatures

- Lane EFX (`effects-audit/`) classified all 119 externals and 189 effectful call sites. The one gap was the return-data link between the verifier and the Pool, repaired by round 2i and R2I-B (on aspis-next since 15 November, d634ff96a62; records `r2i-returndata/` and `r2i-returndata/b/`; independent review V2I; F1B and F2 clean):
  - the verifier's handlers return their output as `Option<[u8; 792]>` to the entry, which makes the only set through `set_return_data_v1` (form 5, RuntimeReturnData). R2I-B replaced round 2i's Vec, removing a 792-byte heap allocation;
  - the Pool reaches the verifier through one boundary, `invoke_for_return_data_v1` (form 6: clear, invoke, get; RuntimeCpi + RuntimeReturnData), its checks after it unchanged;
  - new gates: form 5 and form 6 grammar, single sites (one set in the verifier, one get in the Pool), CPI registration and account-sensitive coverage, each with a plant that fired;
  - ELFs and emission: see "Built programs" and "Emission" above (round 2i alone had verifier 79cf2a10… / 691f463a…, Funs 45677b72…, superseded by R2I-B);
  - strengthened gates (R2I-B): R2I-sites forbids direct syscalls and renamed imports on both sides; R2I-RAC requires exactly one combined-call row with argument bindings; R2IB-output-value checks the 792-byte array types. Each fired on its plants first;
  - heap: verifier settlement high-water back to base (103,876 bytes; round 2i alone 104,668);
  - behaviour: one set on success instead of two (final return data unchanged); failing paths after stage2's first gate omit the old clear (aborted transaction, not observable).
- Accepted limits, research 0eb999b97cd:
  - The Pool's own return-data sets are not modelled. No deployed program reads them, and the boundary clears before the verifier call.
  - Logs and allocation are covered by named effect contracts only.

## Open, recorded at the pin

- Proof obligations named during extraction: O-BORROW; the stored-root/frontier Pool invariant (set at initialize, kept by check A and the append, used by settlement); the 2g append's precondition; the S1 wrapping sites (1,289); the shift-cast bounds.
- Row 33: closed at model level before the pin, under the owner's single-item exception (future-version a4ea930a10a and e14965423ad: AspisR33 top theorems with unchanged statements apart from the experiment; OLD/NEW acceptance correspondence). Open: Rust refinement of row 33, the artifact connection, campaign accounting, and downstream users still naming the old experiment.
- Owed by the privacy lead at the pin (both now closed):
  - CLOSED (16 November): the prover timing gate (+10 % stop rule) passes, recorded as NOISY-PASS.
    - Setup: base 3d700effcabe against the pin 3df10bfced17; seven interleaved pairs per case after a discarded warm-up; release build, Rust 1.94.1; each run in its own 4 GiB scope; in the quiet hour.
    - Transfer median 39.94 s → 39.78 s (ratio 0.9960). Withdrawal median 38.92 s → 39.23 s (ratio 1.0080). Ratios of the minimums: 0.9997 and 0.9992. The pin's span includes the durable nonce reservation, about 0.01 s.
    - Why "noisy": the host's 1-minute load never fell below 2 before the first run, because of the privacy lead's own proof jobs. No pair had load above 4, and none was discarded or repeated.
    - Record: PIN-TIMING.md and receipts under evidence/pv-aspis-pin-20261116/pin-timing/ on codex/pv-aspis-pin-20261116 (privacy lead's branch, not pushed). These are measurements of these runs on the build host, not a guarantee.
  - CLOSED (16 November): the candidate's release suites have all finished, the probe suites' last long case included. The only failures anywhere are the two known prover ones, and no existing test outcome changed. The three table hashes and the twelve planner cases match their pins. Evidence head 7c4ffa9d58e7 on codex/pv-aspis-cand-20261115 (privacy lead's branch, not pushed; compiled source ad4956469732, which is the pin's source outside evidence/), report FINAL2.md. This is a fixture test record and proves nothing.
- The joint import of the verifier and Pool emissions, needed before the payment-level join (refinement plan Phase 3, item 19). Lean refuses the joint import: the two external templates declare 26 identical global names. Until the joint import loads, verifier-Pool relations go through model-level statements proved in separate environments. Lane X19-PKG (16 November, `evidence/aspis-extraction-20261112/x19-pkg/`, lead review LEAD-REVIEW.md) built and gated the packaging, which shares six names. It then found a second blocker that packaging cannot reach: 16 Discriminant instances that the pinned Aeneas Lean library generates anonymously with global names, the same short names in both programs. Owner decision pending: a one-line library change to name the instances (recommended), or composition across separate environments. Nothing is installed. The packaging rules:
  - the step changes only the external templates;
  - by default each program's external declarations go in its own namespace;
  - a declaration is shared only on equal elaborated types that name no program type, the same crate and version, and the same trust row in both maps;
  - text identity is not enough: try_borrow_data's AccountInfo resolves to each program's own translated structure;
  - the step is recorded in ASPIS-PIN-RULES when it is built.
- Conditional end-to-end bound (16 November, future-version 67664850583, `lean/refine/AspisStage2Transport.lean`), on the corrected carrier:
  - rust_failure_bound_ctx: for every adversary program P, every oracle-dependent entry context and every extension outside the finite domain, the deployed stage-2 entry's failure mass (accepted while extraction fails) is at most the model's lazyMean bound, which is what failure_bound40P_model and failure_le_per_query_model bound.
  - rust_refines: stage-2 acceptance implies model acceptance, and the entry's own validation discharges the statement precondition.
  - Remaining hypotheses: the seven endpoint families of the acceptance join, in their run-guarded forms, owned by the refinement lanes, and the sliceArrayNe contract. Landed library contracts enter only through the endpoint proofs.
  - The bound needs no runtime contract, because it holds for every oracle H. RuntimeSha256Value.digest, which identifies the deployed SHA-256 with the oracle (the random-oracle step), enters only in deployed_acceptance.
  - Target not yet established: the endpoints are open.
  - Correction (16 November, P1-GEOM round 4, bafea658ea3): the bound is NOT established by this route as stated. One of its hypothesis families, the second-fold endpoint, cannot hold for every oracle H.
    - The model uses the first occurrence of a duplicate tree-2 parent's leaf payload.
    - The emitted second_fold accumulates every occurrence, and the Rust links duplicate occurrences only by equality of their 32-byte leaf digests.
    - With a leaf-digest collision (two payloads, one digest), the Rust accepts where the model's rhs2 differs. So ∀ H, RustAccepts → ModelAccepts is false off the collision-free event.
    - rust_failure_bound(_ctx) remains a correct Lean theorem, but its premises cannot all be discharged.
    - P1-GEOM round 5's site inventory (c0cb5a4d152) widens this to the FIRST-fold endpoint as well. The Rust reads every occurrence and the model the first, linked only by leaf-digest equality, at these sites:
      - tree 0: the first-fold C1 accumulation and its extension-lane tail;
      - tree 1: the C2 extension lanes;
      - tree 2: second_fold and the first-fold RHS accumulator.
      Both fold endpoints are therefore unprovable as originally stated.
    - Route A holds (R-COLL, future-version 60e27e236c4). The model reads every occurrence of all three trees on accepted runs, so one leaf-duplicate collision event over the three trees lies inside the model's binary collision event. The model's failure-or-collision mass is bounded by the UNCHANGED bound40P right-hand side, and the per-query figure (Q+1)/2^100 is unchanged.
    - What remains: collision-qualified versions of both fold endpoints, and the deployed instantiation (P1-PARSE round 15).
  - **Status after P1-PARSE rounds 15-16 (16 November): established modulo the endpoints, collision-qualified, bound unchanged.**
    - rust_failure_bound_oc (`AspisStage2TransportOC.lean`): for every adversary program with query budget Q, every oracle-dependent entry context and every extension, the deployed stage-2 entry's failure mass plus the scan term is at most kappa(Q+1111) + (Q·capMax + verifierCharge40) + 2^-126 + 2^-454. That is exactly failure_bound40P_model's right-hand side.
    - Its hypotheses are the seven endpoint families in their run-guarded forms, with both fold endpoints in collision-qualified form (FirstFoldEndpointOC and SecondFoldEndpointOC: the original endpoint under the premise of no leaf-duplicate collision over the three trees), plus sliceArrayNe. The lead checked that no original fold endpoint remains in the composition.
    - Endpoint status:
      - Public: proved.
      - Merkle: modulo DigFact_queryIdentity.
      - Weights: modulo DigFact_preparedAlignment and GeomFact_equalityTables.
      - Sem, FirstFoldOC, SecondFoldOC and FinalSumcheck: open.
    - Endpoint status after P0-DIG round 16:
      - Public: proved.
      - Merkle: proved, from the library contracts sliceArrayNe, arrayMap and chunksExactU8 only.
      - Weights: modulo GeomFact_equalityTables, plus the library contracts sliceArrayNe and unwrapOrElse.
      - FinalSumcheck: proved (P1-GEOM rounds 3-7 landed, hfinal from the two library contracts).
      - Weights: GeomFact_equalityTables follows from the landed final_equality_tables_refines after unfolding its abbreviations, but the one-line wrapper theorem is not yet compiled. Until it is, Weights stays modulo that wrapper.
      - SecondFoldOCA: with P1-GEOM.
      - FirstFoldOCA and Sem: open.
    - **Rust-level bound proved modulo six named library contracts (trust rows) only (P2-SEM round 14 and P2-SEM-B round 5, 17 November).** This supersedes the two entries below.
      - rust_failure_bound_oca_lib_ctx (`AspisStage2TransportOCALib.lean`) applies the seven-endpoint theorem with the proved SemBFact_evaluate_with_selectors (`AspisSemBEvaluate.lean`), so the kernel checks the application.
      - Its statement is textually identical to the seven-endpoint theorem's, with right-hand side exactly failure_bound40P_model's.
      - Its remaining parameters:
        - D and X;
        - the library contracts sliceArrayNe, arrayMap, chunksExactU8, unwrapOrElse, tryReserveExact and rangeClone;
        - hq.
        The deployed form, deployed_acceptance_oca_lib, also takes RuntimeSha256Value.digest.
      - The lead verified the application (lines 43-46), the parameter list, and the statement text against the seven-endpoint theorem.
      - The emitted-external axiom set is unchanged.
      - No assumption about Aspis's own code remains in this theorem.
      - It does not by itself establish the 100-bit target. Still owed:
        - the committed-tree replay: DONE (REBUILD-X20 gate approved; cutover e5c6d4de07d; this family compiles there with no linked overlay objects and with axioms equal to their records);
        - campaign accounting (D4): the metric was decided by the owner on 17 November (OWNER-DECISIONS-20261117 item 4: t/ε(t) ≥ 2^100, with t = hash invocations + submissions). MODEL campaign theorem proved (CAMPAIGN round 7, AspisCampaign.Round7.campaign: failure ≤ min 1 (kappa(Q_tot+1111k) + Q_tot·capMax + k·(verifierCharge40 + 975·21·c + 2^-126 + 2^-454)) ≤ (Q_tot+k)/2^100, adaptive, one shared oracle, explicit per-verification terminal charge of about 0.152 work units in total per submission). Owed: the attacker's on-chain view (at least eight logged error classes, compute units, logs) and the join to the pinned verifier (round 8);
        - the model accepted-run witness (P1-PARSE milestones 10-15);
        - the payment join with the Pool;
        - redirect resistance, a separate property (ONE-TRANSACTION-GAME 12.1-12.7).
    - **Rust-level bound: all seven endpoints proved; modulo one named source fact and six named library contracts (P2-SEM round 13, 17 November).**
      - rust_failure_bound_oca_seven_ctx (`AspisStage2TransportOCASeven.lean`) has the same statement as rust_failure_bound_oca_six_ctx, with exactly failure_bound40P_model's right-hand side: kappa(Q+1111) + (Q·capMax + verifierCharge40) + 2^-126 + 2^-454. hsem is discharged by applying hsem_with_library_digest directly.
      - Its remaining parameters:
        - D and X;
        - SemBFact_evaluate_with_selectors, a named source fact about the copy terminal's evaluate_with_selectors, quantified over all public inputs, and not yet proved (lane P2-SEM-B);
        - the library contracts sliceArrayNe, arrayMap, chunksExactU8, unwrapOrElse, tryReserveExact and rangeClone. rangeClone, verifier trust-row 9, is the one addition, and it concerns an external the six-endpoint theorem already reached;
        - hq.
        The lead checked the list against the recorded #check (P2-SEM-ROUND13.md) and diffed the statement text against the six-endpoint theorem: identical apart from the name.
      - deployed_acceptance_oca_seven additionally takes RuntimeSha256Value.digest.
      - The emitted-external axiom set equals the six-endpoint theorem's.
      - This proves the deployed verifier's Rust code against the model's bound. It does not, by itself, establish the 100-bit target. Still open:
        - SemBFact_evaluate_with_selectors;
        - the per-query evaluation of the bound under the contract metric;
        - the model accepted-run witness (P1-PARSE milestones 10-15);
        - the payment join with the Pool;
        - the committed-tree rebuild (REBUILD-X20).
        Redirect resistance is a separate property, not yet reachable (ONE-TRANSACTION-GAME 12.1-12.7).
    - **Rust-level bound proved modulo hsem and five named library contracts (P1-PARSE round 18, 16 November).** rust_failure_bound_oca_six_ctx (`AspisStage2TransportOCASix.lean`) states:
      - for every adversary program P with query budget Q (hq), every oracle-dependent entry context and every extension, the deployed stage-2 entry's failure mass plus the scan term is at most kappa(Q+1111) + (Q·capMax + verifierCharge40) + 2^-126 + 2^-454, exactly failure_bound40P_model's right-hand side;
      - the six proved endpoints are applied inside it;
      - its remaining parameters are D and X (the model's decoder and extractor), hsem (the semantic endpoint, open), and the contracts sliceArrayNe, arrayMap, chunksExactU8, unwrapOrElse and tryReserveExact.
      The lead checked this list against the recorded #check output (P3-JOIN-R18-STATEMENTS.txt). The axioms are propext, Classical.choice and Quot.sound plus the emitted std/SDK externals the code references; those are mapped to trust rows in the maps of record, and their behaviour enters only through the five named contracts. RuntimeSha256Value.digest, the random-oracle identification, enters only in deployed_acceptance_oca_six.
    - **Endpoint status after P0-ABS rounds 6-7 (16 November): six of seven proved, from named library contracts only.**
      - Public, Merkle, FinalSumcheck, Weights, SecondFoldOCA and FirstFoldOCA (hfirst_oca_proved) are proved. The library contracts are sliceArrayNe, arrayMap, chunksExactU8, unwrapOrElse and tryReserveExact. tryReserveExact asserts only that a returned reservation preserves the vector's contents; it makes no allocation-success assumption (LF-2).
      - Open: Sem (P2-SEM round 8 and lane P2-SEM-B). P0-DIG's share (readers, Guard, relation inputs) is landed.
    - **Endpoint status after P1-GEOM round 8 (16 November): five of seven proved, from named library contracts only.**
      - Public, Merkle, FinalSumcheck, Weights (geomFact_equalityTables, hweights_proved) and SecondFoldOCA (hsecond_oca_proved) are proved. The library contracts are sliceArrayNe, arrayMap, chunksExactU8 and unwrapOrElse.
      - Open: FirstFoldOCA (P0-ABS) and Sem (P2-SEM, with P0-DIG's relation inputs).
      - The entries above this one are superseded by this list.
    - Update (P1-PARSE round 17): the OC fold endpoints were not provable as defined. No leaf-duplicate collision gives payload equality only together with the digest equalities of a successful Merkle check. The composition now uses FirstFoldEndpointOCA and SecondFoldEndpointOCA, the original endpoint under model Merkle success and no leaf-duplicate collision; on accepted runs hmerkle supplies the Merkle success. rust_failure_bound_oca has the same right-hand side, exactly bound40P's. The OC definitions are kept for history.
    - Target not yet established.
  - Lane R-COLL (aspis/r-coll-20261116) replaces the premise with a collision-qualified refinement (Rust acceptance off a leaf-duplicate collision implies model acceptance). It first tries to keep the model bound unchanged, by showing that the model's existing collision term kappa(Q+1111) = 6(Q+1111)^2/2^256 already covers the event (failure ∨ collision). If that fails, it adds an explicit term and re-derives the per-query figure, reporting with numbers if it falls below (Q+1)/2^100 for any Q ≤ 2^150.
- Model accepted-run witness (non-vacuity of the top theorems): **proved for the Aspis model (P1-PARSE round 32, 17 November).**
  - Statement: `model_accepted_run` (`AspisHonestAcceptedRun.lean:89`) shows that for every decoder D there exist an oracle and an input with `Transport.ModelAccepts D oracle i` and the model experiment's acceptance flag true.
  - The witness is explicit:
    - the oracle is a constructed function realising the chosen challenge values consistently;
    - the input is the honest withdrawal `HonestSpend.explicitData`, with input 2, withdrawal 1, change 1 and the corrected 1,524-byte public encoding.
  - Its only parameter is D. There is no acceptance, check, semantic, collision-free, runtime or honest-run hypothesis.
  - The lead checked that ModelAccepts is the acceptance event of the model failure bound that `transport` and the Rust-level bound consume (`AspisDigTransport.lean:57-60`, `experiment_acceptance`). So the model's failure event is not vacuous on the acceptance side.
  - Scope: this is model non-vacuity only. It does not concern SHA-256, the actual pinned proof bytes or the deployed Rust verifier's acceptance.
  - **Pinned gate closed (P1-PARSE round 45, 17 November):** `pinned_model_accepted_run_of_recorded` (`AspisPinnedModelAccepted.lean:90`) gives, for every decoder D and oracle H, that RecordedAgreement H implies ModelAccepts D H pinnedInput.
    - pinnedInput is the actual recorded devnet proof.
    - RecordedAgreement H is the ONLY condition: H agrees with the 1,081 recorded F1B pairs (`AspisPinnedManifest.lean:7`).
    - That agreement with real SHA-256 is MEASURED (F1B), not proved.
    - So the unchanged model accepts a real deployed proof under any oracle consistent with the recorded hashes.
  - Earlier text, superseded: "neither model has a compiled accepted run. One OLD witness with an honest row 33 covers the NEW model (soundness lead, post-pin)."
- Model public statement corrected (16 November, lane R-BIND, future-version d8556ab09fa, `lean/refine/bind/`). The model's R0P.Public lacked the binding suffix that the deployed public_bytes carries (pool, deployment domain, destination flag and, for a withdrawal, destination: 1520 and 1524 bytes), so its strict public parse rejected every deployed statement. The PIN2 binding model (research, pin2-public-binding-20261110) is ported to 4.36:
  - R0P.Public gains `pool`, `deploymentDomain` and `destination`;
  - decodeAfter reads the suffix and then rejects trailing bytes.
  Effect on the top theorems:
  - failure_bound40P_model, failure_le_per_query_model and the 14 R33-NV theorems compile on the corrected carrier with their statement text and hypothesis lists unchanged (hq; hQ, hq). The lead checked that the two top modules are byte-identical to the earlier sources, and that no definition their hypotheses mention changed.
  - The statement text is identical, but the carrier R0P.Public is extended by three fields, and the experiment's public parse now accepts exactly the deployed layout. These are the corrected theorems, not the old ones.
  - The relation is still absorb-only on the three fields (ONE-TRANSACTION-GAME section 1.2a), so PayoutBound stays open.
  - DestinationShape is a hypothesis of five decode helpers only, discharged by their callers.
  Gates: compiled accepted parses of a recorded devnet withdrawal and transfer, decoding to the expected pool, deployment and destination; rejection teeth; and the emitted public_bytes joined with the corrected decoder. This is non-vacuity of the public-parse layer only. The full accepted-run witness above stays open.
