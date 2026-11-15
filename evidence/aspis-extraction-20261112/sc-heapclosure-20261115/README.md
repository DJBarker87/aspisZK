# Round 2f heap closure: LiteSVM and heap tests of the round 2f fix (lane sc-heapclosure)

Tool record, nothing proved. Status: target not yet established. Wording: every statement below is a test result on the
listed inputs; none is an equivalence or a proof.

Requested by zk-73 through zk-db (Stream C host worker, 15 November 2026). Host `W=~/project-offloads/future-version-20261111`,
own directory `W/sc-heapclosure`. Every run went through `W/fv_slot.sh` (8 GiB cap, `MemorySwapMax=0`) under
`flock W/sc-slot.lock`; `results/receipts/receipts.tsv` lists each scope (exit, wall, peak RSS, cgroup peak, OOM events: none).

## 1. The three Pool ELFs (none rebuilt; all found on the host and hash-checked)

| Label | Source | ELF sha256 (copy in `W/sc-heapclosure/elf`) | Found at (read only, copied) |
|---|---|---|---|
| FROZEN | 3d700effcab (deployed Pool, devnet 4hxEyoU8) | 0553a8bd5ef5c5ff93023b1923f96f9651a23f5aa4e50855baebe29109799cec | `W/x7/runs/frz-3d700effcabe/sbf/pool/artifacts` (same hash at `W/out/PL-frz-a`, `PL-nx2`, `PL3-head3`) |
| REJECTED | 17ac974ab2e | 827e5020c74a29f2642d3bc23aab5609ac2a5737f15357e8b6ab19cb5ccc3ed0 | `W/r2f/out/r2f-pool-1` |
| HEAD | 43f80fd9d67 (`origin/aspis/r2f-cpi-read-20261114`) | 5527d9504aac3b415131f1a326067f148a9af357a11054baa58e8d939b7c8c9d | `W/r2f/out/r2f-43f80fd9d67-pool-1` |
| FROZEN heap build | 3d700effcab + `r2f_heap_patch.py add` | 0f22760712d6a2159384ac572b66040eaeff5d02bb5ac302715425e8368814d7 | `W/r2f/out/r2f-frz-heap-1` |
| REJECTED heap build | 17ac974ab2e + `r2f_heap_patch.py add` | ba8c511246a95d34775b513d04b61769b5a243394843923f6dd7e93ed564a484 | `W/r2f/out/r2f-17ac-heap-1` |
| HEAD heap build | 43f80fd9d67, feature `pool-heap-measure-audit` (committed at that head) | 92fa3df84b5993c816fadc70f8400afa32a957400b6853275836016a33bb2deb | `W/r2f/out/r2f-43f80fd9d67-heap-1` |

Matching checks made here: the source-file hash list of `W/r2f/out/r2f-43f80fd9d67-pool-1` and of `r2f-pool-1` equals the same list
computed from `git archive` of 43f80fd9d674de13ff952d2b94e1be9dc2096c40 and of 17ac974ab2e1f382079a0f9e8d11938ff876a5e3 (sorted
comparison, 193 files each: identical). `origin/aspis/r2f-cpi-read-20261114` was at 43f80fd9d67 when the work started. The heap
trees differ from their plain trees only in `programs/aspis-pool/Cargo.toml` and `src/processor.rs` (`diff -rq`). All six builds
use the deployed feature list `r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`
(plus `pool-heap-measure-audit` for the heap builds), cargo-build-sbf 3.1.13, from the lanes' `cmd.txt` files.
Verifier for the settlements of section 4(b): `W/out/frz-a-dev` ELF 6f53dc5a923ad2beecc9ee11f59ce2f1c16ac388a82a5cfcd7855f31994d5890,
built (its `env_exact.txt`) with `ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1` and
`ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q`, features `aspis`, loaded at 8EEVxFAX... in the specs.
For R2G's scenarios the harness takes F3's verifier `W/f3/out/F3-vdep-6` (33d66a28..., measurement ids), as R2G did.

## 2. Tools (copied unchanged; hashes in `results/inputs-elfs-and-tools.sha256`)

- F2's `f2_pool_replay` (5017e0df...) and `f2_fixtures_r2f.py` (c1022009...): LiteSVM 0.16.0 (agave 4.2.1), signature verification
  off, devnet rent (2,540 lamports per byte-year, threshold 2.0), the instruction after a 1,400,000 compute-unit limit; the
  Aspis recorded devnet transactions (Pool 4hxEyoU8, registry 9pWwAcBg, verifier 8EEVxFAX) as base specs; one outcome file per
  case and ELF (result, return data, every instruction account after the run, cross-program calls, runtime log).
- R2F's `r2f_fixtures_fix.py` (f1bae87e...): its nine counterexample specs (registry/entry slots of 100,000 bytes; payer with
  40,000 bytes of data).
- F3's `f3_pool_sbf` (f1ae9711...) with `W/f3/inputs/aspis` and `W/devnet/PIN2_TRANSACTIONS.json`: R2G's 15 scenarios (the four
  recorded Aspis steps, constructed deposits into lanes of 1, 3, 254 and 255 leaves and the negative, the four PIN2 recordings,
  the two PIN2 settlements re-packed to the one-transaction format). It runs a second and third ELF at a raised limit (40M
  compute units, 256 KiB heap frame requested) and at 1,400,000. Here the second ELF is always the reference (FROZEN), the third
  the variant, in two runs per ELF pair (release builds; heap builds). Its first ELF is F3's instrumented measurement ELF
  (19f5104a..., not one of the three). Its comparison is that of `f3_pool_variant.py` (re-written as `host/sc_f3_tables.py`).
- R2G's `r2g_heap.py` read the same log line; `host/sc_f3_tables.py` and `host/sc_compare.py` read it here for all three ELFs.
- R2F's `r2f_litesvm_fix.sh`, `r2f_compare_fix.py`, `r2f_heap_patch.py`, `r2f_pool_build_feat.sh`, `r2f_pool_seq_heap.rs` were read and
  copied into `W/sc-heapclosure/bin` (not run in place; the first two are the pattern for `host/sc_run_cases.sh` and
  `host/sc_compare.py`).
- New here (`host/`): `sc_cases.py` (the specs of 4(c), (d), (e)), `sc_compare.py`, `sc_split.py`, `sc_f3_tables.py`,
  `sc_run_cases.sh`, `sc_run_f3.sh`, and for the stack report `sc_stacksizes_build.sh`, `sc_stacksizes_read.sh`,
  `sc_stacksizes.py`, `sc_callgraph.py`, `sc_stack.sh`, `sc_stack.py`.

Heap measurement: the SDK's `BumpAllocator` on the Pool's 32 KiB region, installed by the Pool in the `pool-heap-measure-audit` build; it
never frees, so the bytes handed out when the instruction returns are the heap high-water mark, entrypoint deserialization
included, logged as `sol_log_64(0x48454150, bytes, 0, 0, 0)`. `none` means no such line: the program aborted, or the instruction
failed before the Pool's handler (instruction data rejected at dispatch) or in a cross-program call (the runtime ends the
program without returning). The allocator's length is 32,768 whatever heap frame a transaction requests (the settlement specs request
262,144, as the recorded transactions did).

## 3. What the test found

1. R2G's 15 scenarios do not tell REJECTED from FROZEN. All 15 give the same decision, the same cross-program calls and
   byte-identical instruction accounts on FROZEN, REJECTED and HEAD, at the raised limit and at 1,400,000 (table 4(a)). They contain no
   account over 32 KiB and no payer with data, so they would not have failed on 17ac974ab2e. The cases of 4(c) and 4(d) do.
2. REJECTED (17ac974ab2e) aborts with `Program log: Error: memory allocation failed, out of memory` (SBF program panicked,
   `ProgramFailedToComplete`) on 27 of 77 cases: all 18 oversized-registry-slot cases (R1/F1; slot 0 and slot 1, every owner tried,
   transfer and withdrawal) and all 9 cases with a payer holding 40,000 bytes of data at a creation boundary (R2/F2; settlement
   marker for transfer and withdrawal, forest checkpoint, deposit page 0, initialize with all nine PDAs prefunded and with the
   master only). FROZEN and HEAD return the frozen outcome on each of the 27 (a registry error, or `ok`).
3. HEAD: on all 77 cases, result, return data, every instruction account after the run, cross-program calls and non-compute log
   lines are byte-identical to FROZEN (`head_same_all` and `head_same_state` yes on 77 of 77). Compute differs (listed per case).
4. HEAD's heap high-water mark is at most 23,983 bytes in the 77 cases (initialize with the master prefunded by 1 lamport; recorded
   initialize 23,831), 8,785 bytes under 32,768. It is lower than REJECTED's 26,160 and higher than FROZEN's 17,424 for the same case
   (section 5). A payer with 40,000 bytes of data does not change HEAD's figure: each 40k case has the same heap bytes as its
   control with an empty payer (table 4(d)).
5. The heap builds give the same result as their release ELF on all 77 cases for all three ELFs.

## 4. Per-case outcomes

Columns: result and compute units on each ELF; whether the outcome file (result, return data, each instruction account,
cross-program calls; the state column leaves out the log) matches FROZEN's; heap bytes of the three heap builds (F / R / H).
Error codes are `PoolV1ProgramError` (`programs/aspis-pool/src/error.rs`). Full file: `results/cases/compare.tsv`; the group files
`results/cases/cases-*.tsv` are the same rows split by section; `specs-sc.txt` and `specs-r2f-fix.txt` state how each constructed
spec was made from its recorded base; `spec-files.sha256` hashes the 77 spec files.

### (a) R2G's 15 scenarios, three ELFs (`results/f3/*.tsv`)

| scenario | FROZEN (CU) | REJECTED (CU) | HEAD (CU) | REJECTED same decision and state, 40M / 1.4M limit | HEAD same decision and state, 40M / 1.4M limit | heap bytes F / R / H |
|---|---|---|---|---|---|---|
| aspis:pool-initialize | ok, 96810 | ok, 102613 | ok, 100172 | yes / yes | yes / yes | 17272 / 26008 / 23831 |
| aspis:deposit-0 | ok, 1067535 | ok, 931177 | ok, 930934 | yes / yes | yes / yes | 4316 / 12902 / 12902 |
| aspis:deposit-1 | ok, 1064530 | ok, 928172 | ok, 927929 | yes / yes | yes / yes | 4316 / 12902 / 12902 |
| aspis:forest-checkpoint | ok, 1153288 | ok, 1003772 | ok, 1003554 | yes / yes | yes / yes | 7744 / 7936 / 7936 |
| aspis:deposit-0:constructed-N1 | ok, 2003710 | ok, 1742401 | ok, 1742376 | yes / yes | yes / yes | 3836 / 4166 / 4166 |
| aspis:deposit-0:constructed-N3 | ok, 2003720 | ok, 1742404 | ok, 1742379 | yes / yes | yes / yes | 3836 / 4166 / 4166 |
| aspis:deposit-0:constructed-N254 | ok, 2013261 | ok, 1751869 | ok, 1751844 | yes / yes | yes / yes | 3836 / 4166 / 4166 |
| aspis:deposit-0:constructed-N255 | ok, 2020775 | ok, 1759609 | ok, 1759367 | yes / yes | yes / yes | 4436 / 13022 / 13022 |
| aspis:deposit-0:constructed-N3:page-root-changed | Custom 0x41532003, 1992761 | Custom 0x41532003, 1729257 | Custom 0x41532003, 1729234 | yes / yes | yes / yes | 3544 / 3544 / 3544 |
| pin2:pool-initialize | ok, 104310 | ok, 110113 | ok, 107672 | yes / yes | yes / yes | 17272 / 26008 / 23831 |
| pin2:deposit-0 | ok, 1070535 | ok, 934177 | ok, 933934 | yes / yes | yes / yes | 4316 / 12902 / 12902 |
| pin2:deposit-1 | ok, 1067530 | ok, 931172 | ok, 930929 | yes / yes | yes / yes | 4316 / 12902 / 12902 |
| pin2:forest-checkpoint | ok, 1153288 | ok, 1003772 | ok, 1003554 | yes / yes | yes / yes | 7744 / 7936 / 7936 |
| pin2:transfer-settlement-one-tx | ok, 1234154 | ok, 1233895 | ok, 1233043 | yes / yes | yes / yes | 13160 / 13160 / 11984 |
| pin2:withdrawal-settlement-one-tx | ok, 1240674 | ok, 1242082 | ok, 1241234 | yes / yes | yes / yes | 14058 / 14388 / 13212 |

At the real 1,400,000 limit the deposits into lanes holding 1, 3, 254 or 255 leaves end `ProgramFailedToComplete` (compute) on all three
ELFs (the compute shortfall of R2G's section 4, not a heap result; the same decision is recorded on each).

### (b) One-transaction settlements with the Aspis ids (Pool 4hxEyoU8, registry 9pWwAcBg, verifier 8EEVxFAX)

The recorded Aspis settlements `transfer-settle` and `withdrawal-settle` (one transaction, 256 KiB heap frame requested, proof buffer
56,503 bytes, verifier ELF built with the Aspis ids), their recorded replays and the four recorded rejections.

| case | FROZEN | REJECTED | HEAD | REJECTED state same as FROZEN | HEAD state same as FROZEN | heap bytes F / R / H |
|---|---|---|---|---|---|---|
| transfer-cert-settle | err InvalidInstructionData, 1018909 | err InvalidInstructionData, 1018594 | err InvalidInstructionData, 1017734 | yes | yes | none / none / none |
| transfer-node-settle | err InvalidInstructionData, 1089431 | err InvalidInstructionData, 1089116 | err InvalidInstructionData, 1088256 | yes | yes | none / none / none |
| transfer-replay | NullifierAlreadyConsumed 0x41532026, 18983 | NullifierAlreadyConsumed 0x41532026, 19164 | NullifierAlreadyConsumed 0x41532026, 19083 | yes | yes | 2952 / 2952 / 2952 |
| transfer-settle | ok, 1234348 | ok, 1234089 | ok, 1233237 | yes | yes | 13160 / 13160 / 11984 |
| withdrawal-cert-settle | err InvalidInstructionData, 1024262 | err InvalidInstructionData, 1024762 | err InvalidInstructionData, 1023906 | yes | yes | none / none / none |
| withdrawal-node-settle | err InvalidInstructionData, 1093517 | err InvalidInstructionData, 1094017 | err InvalidInstructionData, 1093161 | yes | yes | none / none / none |
| withdrawal-replay | NullifierAlreadyConsumed 0x41532026, 20584 | NullifierAlreadyConsumed 0x41532026, 20715 | NullifierAlreadyConsumed 0x41532026, 20634 | yes | yes | 3552 / 3552 / 3552 |
| withdrawal-settle | ok, 1238934 | ok, 1240342 | ok, 1239494 | yes | yes | 14058 / 14388 / 13212 |

### (c) Oversized registry slot, wrong owner (and right owner), slots 0 and 1

Instruction account 7 (slot 0) or 8 (slot 1) of each settlement replaced by 40,960 zero bytes (`sc-c-*`; owner the upgradeable loader,
System, or the registry program), plus R2F's 100,000-byte cases (`r2f-fix-*`).

| case | FROZEN | REJECTED | HEAD | REJECTED state same as FROZEN | HEAD state same as FROZEN | heap bytes F / R / H |
|---|---|---|---|---|---|---|
| r2f-fix-transfer-entry-foreign | InvalidVerifierEntry 0x4153200D, 28209 | ABORT (heap OOM), 18601 | InvalidVerifierEntry 0x4153200D, 27355 | NO | yes | 3756 / none / 3964 |
| r2f-fix-transfer-entry-oversized | InvalidVerifierEntry 0x4153200D, 29818 | ABORT (heap OOM), 18601 | InvalidVerifierEntry 0x4153200D, 28962 | NO | yes | 3756 / none / 3964 |
| r2f-fix-transfer-registry-foreign | InvalidVerifierRegistry 0x4153200C, 24627 | ABORT (heap OOM), 18537 | InvalidVerifierRegistry 0x4153200C, 23821 | NO | yes | 3756 / none / 3964 |
| r2f-fix-transfer-registry-oversized | InvalidVerifierRegistry 0x4153200C, 27752 | ABORT (heap OOM), 18537 | InvalidVerifierRegistry 0x4153200C, 26922 | NO | yes | 3756 / none / 3964 |
| r2f-fix-withdrawal-entry-oversized | InvalidVerifierEntry 0x4153200D, 36290 | ABORT (heap OOM), 25707 | InvalidVerifierEntry 0x4153200D, 36253 | NO | yes | 4502 / none / 4710 |
| r2f-fix-withdrawal-registry-oversized | InvalidVerifierRegistry 0x4153200C, 34224 | ABORT (heap OOM), 25643 | InvalidVerifierRegistry 0x4153200C, 34213 | NO | yes | 4502 / none / 4710 |
| sc-c-transfer-slot0-rightowner-40k | InvalidVerifierRegistry 0x4153200C, 27752 | ABORT (heap OOM), 18537 | InvalidVerifierRegistry 0x4153200C, 26922 | NO | yes | 3756 / none / 3964 |
| sc-c-transfer-slot0-system-40k | InvalidVerifierRegistry 0x4153200C, 24627 | ABORT (heap OOM), 18537 | InvalidVerifierRegistry 0x4153200C, 23821 | NO | yes | 3756 / none / 3964 |
| sc-c-transfer-slot0-upgradeable-40k | InvalidVerifierRegistry 0x4153200C, 24627 | ABORT (heap OOM), 18537 | InvalidVerifierRegistry 0x4153200C, 23821 | NO | yes | 3756 / none / 3964 |
| sc-c-transfer-slot1-rightowner-40k | InvalidVerifierEntry 0x4153200D, 29818 | ABORT (heap OOM), 18601 | InvalidVerifierEntry 0x4153200D, 28962 | NO | yes | 3756 / none / 3964 |
| sc-c-transfer-slot1-system-40k | InvalidVerifierEntry 0x4153200D, 28209 | ABORT (heap OOM), 18601 | InvalidVerifierEntry 0x4153200D, 27355 | NO | yes | 3756 / none / 3964 |
| sc-c-transfer-slot1-upgradeable-40k | InvalidVerifierEntry 0x4153200D, 28209 | ABORT (heap OOM), 18601 | InvalidVerifierEntry 0x4153200D, 27355 | NO | yes | 3756 / none / 3964 |
| sc-c-withdrawal-slot0-rightowner-40k | InvalidVerifierRegistry 0x4153200C, 34224 | ABORT (heap OOM), 25643 | InvalidVerifierRegistry 0x4153200C, 34213 | NO | yes | 4502 / none / 4710 |
| sc-c-withdrawal-slot0-system-40k | InvalidVerifierRegistry 0x4153200C, 31099 | ABORT (heap OOM), 25643 | InvalidVerifierRegistry 0x4153200C, 31112 | NO | yes | 4502 / none / 4710 |
| sc-c-withdrawal-slot0-upgradeable-40k | InvalidVerifierRegistry 0x4153200C, 31099 | ABORT (heap OOM), 25643 | InvalidVerifierRegistry 0x4153200C, 31112 | NO | yes | 4502 / none / 4710 |
| sc-c-withdrawal-slot1-rightowner-40k | InvalidVerifierEntry 0x4153200D, 36290 | ABORT (heap OOM), 25707 | InvalidVerifierEntry 0x4153200D, 36253 | NO | yes | 4502 / none / 4710 |
| sc-c-withdrawal-slot1-system-40k | InvalidVerifierEntry 0x4153200D, 34681 | ABORT (heap OOM), 25707 | InvalidVerifierEntry 0x4153200D, 34646 | NO | yes | 4502 / none / 4710 |
| sc-c-withdrawal-slot1-upgradeable-40k | InvalidVerifierEntry 0x4153200D, 34681 | ABORT (heap OOM), 25707 | InvalidVerifierEntry 0x4153200D, 34646 | NO | yes | 4502 / none / 4710 |

### (d) Payer with data over 32 KiB at a creation boundary

Pool payer replaced by a System-owned signer with 40,000 bytes of data (`sc-d-*payerdata40k`, `r2f-fix-*payer-data*`); the created
account (or, for initialize, the PDAs named) prefunded with its full rent, so the creation is Allocate and Assign. Each `sc-d` case has a
control with the same shape and an empty payer (`*payernodata`); REJECTED succeeds on every control. For initialize the vault is the
recorded initialized vault (a vault creation by cross-program call needs a Transfer, which a payer with data cannot make).

| case | FROZEN | REJECTED | HEAD | REJECTED state same as FROZEN | HEAD state same as FROZEN | heap bytes F / R / H |
|---|---|---|---|---|---|---|
| r2f-fix-checkpoint-payer-data-prefunded | ok, 1154568 | ABORT (heap OOM), 1004074 | ok, 1004839 | NO | yes | 7736 / none / 7928 |
| r2f-fix-deposit0-payer-data-page-prefunded | ok, 1068792 | ABORT (heap OOM), 927676 | ok, 932196 | NO | yes | 4308 / none / 12894 |
| r2f-fix-transfer-payer-data-marker-prefunded | ok, 1236830 | ABORT (heap OOM), 25113 | ok, 1235708 | NO | yes | 13464 / none / 12288 |
| sc-d-checkpoint-payerdata40k | ok, 1154568 | ABORT (heap OOM), 1004074 | ok, 1004839 | NO | yes | 7736 / none / 7928 |
| sc-d-checkpoint-payernodata | ok, 1154568 | ok, 1005039 | ok, 1004839 | yes | yes | 7736 / 7928 / 7928 |
| sc-d-depositpage-payerdata40k | ok, 1068792 | ABORT (heap OOM), 927676 | ok, 932196 | NO | yes | 4308 / none / 12894 |
| sc-d-depositpage-payernodata | ok, 1068792 | ok, 932421 | ok, 932196 | yes | yes | 4308 / 12894 / 12894 |
| sc-d-initialize-all9-prefunded-payerdata40k | ok, 99312 | ABORT (heap OOM), 63996 | ok, 102725 | NO | yes | 16752 / none / 23152 |
| sc-d-initialize-all9-prefunded-payernodata | ok, 99312 | ok, 104725 | ok, 102725 | yes | yes | 16752 / 25160 / 23152 |
| sc-d-initialize-master-prefunded-payerdata40k | ok, 96233 | ABORT (heap OOM), 64519 | ok, 67611 | NO | yes | 14896 / none / 15152 |
| sc-d-initialize-master-prefunded-payernodata | ok, 96233 | ok, 69392 | ok, 67611 | yes | yes | 14896 / 17160 / 15152 |
| sc-d-marker-transfer-payerdata40k | ok, 1236830 | ABORT (heap OOM), 25113 | ok, 1235708 | NO | yes | 13464 / none / 12288 |
| sc-d-marker-transfer-payernodata | ok, 1236830 | ok, 1236561 | ok, 1235708 | yes | yes | 13464 / 13464 / 12288 |
| sc-d-marker-withdrawal-payerdata40k | ok, 1241416 | ABORT (heap OOM), 32219 | ok, 1241965 | NO | yes | 14354 / none / 13508 |
| sc-d-marker-withdrawal-payernodata | ok, 1241416 | ok, 1242814 | ok, 1241965 | yes | yes | 14354 / 14692 / 13508 |

### (e) Registry states

Registry flags paused; entry status Pending and Paused (both `VerifierEntryInactive`); retirement slot = clock slot; activation slot
after the clock slot (not requested; same family).

| case | FROZEN | REJECTED | HEAD | REJECTED state same as FROZEN | HEAD state same as FROZEN | heap bytes F / R / H |
|---|---|---|---|---|---|---|
| sc-e-transfer-entry-notactiveyet | VerifierEntryNotActiveYet 0x41532010, 31853 | VerifierEntryNotActiveYet 0x41532010, 31894 | VerifierEntryNotActiveYet 0x41532010, 31014 | yes | yes | 3756 / 5140 / 3964 |
| sc-e-transfer-entry-pending | VerifierEntryInactive 0x4153200F, 31850 | VerifierEntryInactive 0x4153200F, 31890 | VerifierEntryInactive 0x4153200F, 31010 | yes | yes | 3756 / 5140 / 3964 |
| sc-e-transfer-entry-retired | VerifierEntryRetired 0x41532011, 31856 | VerifierEntryRetired 0x41532011, 31897 | VerifierEntryRetired 0x41532011, 31017 | yes | yes | 3756 / 5140 / 3964 |
| sc-e-transfer-entry-statuspaused | VerifierEntryInactive 0x4153200F, 31850 | VerifierEntryInactive 0x4153200F, 31890 | VerifierEntryInactive 0x4153200F, 31010 | yes | yes | 3756 / 5140 / 3964 |
| sc-e-transfer-registry-paused | VerifierRegistryPaused 0x4153200E, 28203 | VerifierRegistryPaused 0x4153200E, 28237 | VerifierRegistryPaused 0x4153200E, 27349 | yes | yes | 3756 / 5140 / 3964 |
| sc-e-withdrawal-entry-notactiveyet | VerifierEntryNotActiveYet 0x41532010, 38325 | VerifierEntryNotActiveYet 0x41532010, 39181 | VerifierEntryNotActiveYet 0x41532010, 38305 | yes | yes | 4502 / 5892 / 4710 |
| sc-e-withdrawal-entry-pending | VerifierEntryInactive 0x4153200F, 38322 | VerifierEntryInactive 0x4153200F, 39177 | VerifierEntryInactive 0x4153200F, 38301 | yes | yes | 4502 / 5892 / 4710 |
| sc-e-withdrawal-entry-retired | VerifierEntryRetired 0x41532011, 38328 | VerifierEntryRetired 0x41532011, 39184 | VerifierEntryRetired 0x41532011, 38308 | yes | yes | 4502 / 5892 / 4710 |
| sc-e-withdrawal-entry-statuspaused | VerifierEntryInactive 0x4153200F, 38322 | VerifierEntryInactive 0x4153200F, 39177 | VerifierEntryInactive 0x4153200F, 38301 | yes | yes | 4502 / 5892 / 4710 |
| sc-e-withdrawal-registry-paused | VerifierRegistryPaused 0x4153200E, 34675 | VerifierRegistryPaused 0x4153200E, 35524 | VerifierRegistryPaused 0x4153200E, 34640 | yes | yes | 4502 / 5892 / 4710 |

The remaining 26 recorded and constructed initialize, deposit and checkpoint cases of F2 and R2F (`cases-r-*.tsv`) are the same on
FROZEN, REJECTED and HEAD in result and state; compute figures there agree with R2F's `litesvm-43f80fd9d67-1/compare.tsv`.

## 5. Heap high-water per handler, HEAD (measure build 92fa3df8), with the other two ELFs

From `results/cases/compare.tsv` (Aspis ids, recorded or constructed states) and `results/f3/heap-head.tsv` (R2G's constructed deposits).

| Handler / case | FROZEN | REJECTED | HEAD | HEAD headroom of 32,768 |
|---|---|---|---|---|
| initialize, recorded (all created) | 17,272 | 26,008 | 23,831 | 8,937 |
| initialize, master prefunded 1 lamport (largest of the 77) | 17,424 | 26,160 | 23,983 | 8,785 |
| initialize, master and lanes precreated | 14,664 | 16,544 | 14,536 | 18,232 |
| initialize, nine PDAs prefunded (payer: no data / 40,000 B data) | 16,752 | 25,160 / abort | 23,152 / 23,152 | 9,616 |
| deposit, genesis page created (recorded) | 4,316 | 12,902 | 12,902 | 19,866 |
| deposit, same page (lanes of 1, 3, 254 leaves) | 3,836 | 4,166 | 4,166 | 28,602 |
| deposit, page rollover (lane of 255 leaves, page created) | 4,436 | 13,022 | 13,022 | 19,746 |
| deposit rejected (changed page root) | 3,544 | 3,544 | 3,544 | 29,224 |
| forest checkpoint, recorded | 7,744 | 7,936 | 7,936 | 24,832 |
| transfer settlement (one transaction) | 13,160 | 13,160 | 11,984 | 20,784 |
| withdrawal settlement (one transaction) | 14,058 | 14,388 | 13,212 | 19,556 |
| settlement rejected at the registry (oversized slot, either slot) | 3,756 / 4,502 | abort | 3,964 / 4,710 | 28,804 / 28,058 |
| settlement rejected for registry state (paused, inactive, retired) | 3,756 / 4,502 | 5,140 / 5,892 | 3,964 / 4,710 | 28,804 / 28,058 |

The deposit, checkpoint and settlement figures of HEAD equal the figures R2G recorded for 093bd37aef4 (13,022 at rollover, 12,902,
4,166, 7,936, 11,984, 13,212, 23,831). These are the account lists of the recorded and constructed runs and of the cases above; an
adversarial account list beyond those tested here was not examined.

## 6. SBF stack report

Method: cargo-build-sbf prints `Stack offset of N exceeded max offset of 4096` only for frames over 4096 bytes. Those messages were
collected from the build logs (HEAD: `R2F-43f80fd9d67-builds-1` stderr, three builds; FROZEN: the X7 build log `stack.txt`;
REJECTED: `R2F-builds-1` stderr) and from this lane's own three rebuilds (below). For the frame of functions under the limit, each of
the three Pool trees was built once more with the deployed recipe plus only `-Z emit-stack-sizes` (`RUSTC_BOOTSTRAP=1`; script
`host/sc_stacksizes_build.sh`; 1:34 to 1:54 each, cgroup peak 1.2 GB), and LLVM's `.stack_sizes` section was read from the linked
unstripped ELF. `llvm-objcopy --strip-all` of each unstripped ELF reproduces the released ELF's hash (FROZEN 0553a8bd, REJECTED
827e5020, HEAD 5527d950; `own-build-*-record.txt`), so these are the frames of the released code. The section's addresses sit
in the upper four bytes of each 8-byte slot (checked: sorted, increasing, matched to symbols; `host/sc_stacksizes.py`).

- Warnings: 28 functions on each build (26 in `aspis_core`, `core::array::try_from_fn`, `Vec::extend_trusted`), identical in name, offset and estimated frame size
  between FROZEN, REJECTED and HEAD, and between the earlier logs and the lane's own builds; plus 23 "function call overwrites values
  in the frame" lines per build with the same functions (`warnings-compare.txt`). No function of `aspis_pool` is among them: none
  of the three builds has a frame over 4096 bytes in the Pool crate, `create_initialize_accounts_v1` included.
- `create_initialize_accounts_v1`: HEAD 1,088 bytes; REJECTED 1,472 bytes; FROZEN has no function of that name (the same work is
  inside `process_pair_forest_initialize_with_runtime_v1`, 448 bytes, and `create_or_allocate_pda`, 448 bytes). In HEAD the
  chain below it is `create_initialize_accounts_v1` 1,088, `create_initialize_lane_if_needed_v1` 256, `create_or_allocate_pda_copy_owner_and_account_v1`
  576, then `invoke` / `invoke_signed` / `invoke_signed_unchecked` (0, 128, 192): at most 2,240 bytes of frames and 15 nested
  frames (`results/stack/cgi-head.txt`; REJECTED 2,944 bytes, `cgi-rejected.txt`). The deepest single frame in HEAD is 3,328
  bytes (`plan_pair_forest_checkpoint_accounts_v1`; FROZEN 3,264, REJECTED 3,328); the call chain from `process_instruction` is 16
  nested frames in all three (static `call` edges; `callx` not followed).
- Differences from FROZEN in HEAD (`frames-aspis_pool-differing.tsv`): the handlers `process_pair_forest_*_with_runtime_v1` and
  `..._terminal_with_verifier_v1` are not separate functions in REJECTED and HEAD and sit inside `process_instruction`, whose frame is
  3,008 bytes against FROZEN's 128 (FROZEN's `process_pair_forest_checkpoint_with_runtime_v1` is 2,176, `..._terminal_with_verifier_v1` 2,048,
  `..._deposit_with_runtime_v1` 1,152). Under 4096-byte fixed frames the limit is per frame and per nesting depth, and no frame passes 4096;
  the sum of frame sizes along a chain is 15,424 (HEAD, REJECTED) against 15,488 (FROZEN) bytes, not a runtime limit.

## 6b. Comparison with R2F's three stated figures

R2F's record is `origin/future-version:evidence/aspis-extraction-20261112/r2f-cpi-read/fix/README.md`. These runs are independent: own
spec generation (R2F's generator and nine counterexample specs copied, plus the lane's), own replay, own stack builds. The 43f80fd9d67
head is the same (zk-73 confirmed no later commit).

| R2F figure | This lane | Agree? |
|---|---|---|
| 47 LiteSVM cases identical to frozen; 17ac974ab2e aborts in 9 (six registry, three data-carrying payer) | 77 cases (R2F's set: F2's 34 generated specs, its nine counterexamples, plus 34 of this lane; R2F's four sequence steps were not rerun). HEAD identical to FROZEN in result and state on 77 of 77; REJECTED aborts in 27 (18 registry/entry slot cases including R2F's six; 9 payer-data cases including R2F's three). On R2F's own nine, the same nine abort and the same results appear. The 34 shared generated specs give the same results and compute as R2F's `compare.tsv` | Agree on the nine and on identity; the count of 27 differs only because of the added cases |
| Initialize heap 23,983 of 32,768 | HEAD initialize, master prefunded 1 lamport: 23,983; recorded initialize 23,831; largest of the 77 is 23,983. FROZEN 17,424, REJECTED 26,160 for that case | Agree (same figures) |
| No new stack-frame warning, 28 of 28 Pool functions unchanged | Same 28 warnings (name, offset, frame) on FROZEN, REJECTED and HEAD in the logs and in three own rebuilds; none in `aspis_pool`. In addition `.stack_sizes` frames: `create_initialize_accounts_v1` 1,088 bytes (HEAD), 1,472 (REJECTED), absent in FROZEN; `process_instruction` frame 3,008 against FROZEN's 128 | Agree on the warnings; the frame comparison is new |

Priority cases R2F did not run, this lane did: the Aspis-id one-transaction settlement (4(b); both ELFs and heap builds), prefunded
creation for the page and for the marker with data-carrying payers, including a control with an empty payer (4(d)), the inactive,
paused, retired and not-yet-active entries (4(e); all three ELFs agree in error code, and REJECTED differs only in heap, 5,140 / 5,892 against
3,756 / 4,502), and the three-ELF comparison on R2G's 15 scenarios (4(a)). Where this lane's figures differ from R2F's: R2F's heap
list gives REJECTED's initialize heap as 26,008 and HEAD's as 23,831 for the recorded case, the same here; no difference in a shared figure was found.

## 7. What could not be run, and limits

- No Pool ELF was rebuilt for the outcome and heap tests (all six exist and match their records). The only builds are the three
  stack-size rebuilds of section 6, whose stripped output equals the released ELFs.
- The REJECTED heap build and FROZEN heap build are the plain trees with R2F's heap block added; outcomes were also run on the
  release ELFs, and all 77 results agree between a release ELF and its heap build.
- Initialize with a payer holding data was run with the vault precreated and the PDAs prefunded or precreated (a creation of the
  vault or of a PDA by Transfer cannot be made by a payer that carries data, so that shape ends in a System error before any Pool
  code of interest; it was not separately recorded).
- The lead may send a new final hash; none arrived. A run needs only `host/sc_run_cases.sh` and `host/sc_run_f3.sh` with the new
  ELFs in `elf/`, restricted to the handlers whose code changed.
- Sequence specs (256 deposits), `one_tx_worst`, mutants and the X7 driver were not part of this request and were not run.
- Superseded runs (not in this record): `sc-heap-stack-1` and `sc-heap-stack-2` estimated frames from the disassembly's `[r10 - N]`
  accesses (first parser did not match the syntax; second capped at 4096 for many functions, uninformative); `sc-heap-disasm-1` exited 127 (a wrong
  path in my command; rerun as `-2`). The `.stack_sizes` method of section 6 replaced them.

## 8. Files

- `host/`: scripts of this lane (section 2). `results/cases/`: `compare.tsv`, `cases-*.tsv`, `spec-files.sha256`, `inputs.sha256`,
  `specs-sc.txt`, `specs-r2f-fix.txt`. `results/f3/`: variant and heap tables, `runs-json.sha256`, `inputs.sha256`.
  `results/stack/`: frames, call chains, warnings comparison, build records. `results/receipts/receipts.tsv`.
  `results/inputs-elfs-and-tools.sha256`.
- Full outputs (outcome files, runs.json, specs, 11 MB of specs) stay on the host in `W/sc-heapclosure/runs/{cases-1,f3-1,stacksizes-*}`.

Target not yet established.
