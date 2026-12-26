# The SPL vault authority and the payment budget

I repeated the [PIN-6 withdrawal](CUBUDGET.md) that cost 1,318,917 CU. With the same mint, proof and prefunded marker, verification and settlement cost 1,276,979 CU in a single signed LiteSVM transaction. The highest cost I measured for the [PIN-7 candidate](vaultbump/candidate.py) was 1,278,289 CU, including both token transfers. Every payment had a signed limit of 1,299,999 CU after staging.

## How the Pool authenticates the authority

During SPL initialisation the Pool derives the canonical master from the mint. It then calls `find_program_address` once with the vault authority seed and the master key. For an existing vault the Pool compares the token account's owner field with the resulting public key. For a fresh vault the Pool supplies the same key to `InitializeAccount3` and checks the token account again after the call. The Pool records the bump in byte 50 of the 384-byte master. Native SOL pools record zero and retain their direct lamport transfers.

I changed the master version from 4 to 5 at offset 4 and in the format binding at offset 20. Both the Pool and the verifier reject an old master, whose zero at offset 50 was padding. Bytes 51 through 63 and 312 through 319 must still be zero. New pools start from empty accounts. This candidate has no migration instruction for existing funds.

A checkpoint copies the bump into the next master image. Deposits and payments leave the master unchanged. For each SPL deposit, withdrawal or fee the Pool calls `create_program_address` with the stored byte and rejects an on-curve result. For each payout the Pool also compares the hint with the stored byte, compares the authority account and the vault's token authority with the derived key, and signs with the stored byte. A caller who supplies a different valid address and its bump cannot choose the signer.

Canonicality follows from initialisation and preservation of the Pool-owned master under the [owner and account-write contracts](TRUST-V2.md). A single address derivation alone cannot distinguish the highest valid bump from another valid bump. For an accepted withdrawal with a fee, the two authority calls cost 3,000 CU for every mint under the [Agave 4.2.1 schedule](CUBUDGET.md). At bump 241 the previous charge was 45,000 CU. The measured saving of 41,938 CU includes a net increase of 62 CU elsewhere in the transaction.

## Other addresses on the payment path

I found two more unconditional searches in the Pool's V1 registry branch. Registry initialisation and scheduling already record canonical bumps, and the registry program rechecks them when reading the accounts. The Pool now checks the owner, decodes the record and derives each registry and entry address once in both formats. I removed the V2 fallback searches on mismatches. A malformed record can now produce a format error before an address error, and a wrong stored bump produces an address error. The verifier already derives the same addresses from the records.

The table gives line numbers in the reconstructed [PIN-6 sources](pin18/pin18-sources.sha256). The overlay edits the existing handlers in place. The dispatch table, payment request, expiry comparison, proof and settlement instructions are unchanged.

| PIN-6 source | Checks and derivations |
|---|---|
| `crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs:204–305` | Master length, magic, version, lane count, digest encoding, reserved bytes, binding, Boolean, identity, policy and checkpoint consistency. |
| `programs/aspis-pool/src/pair_forest_w24.rs:2093–2153, 2229–2329, 2429–2610, 3460–3580` | Canonical master, fresh accounts, mint and token program, zero images, write sizes and checkpoint preservation. |
| `processor.rs:934–1013, 1114–1186` | Token program and loader, vault address, owner and flags, mint, authority, zero balance, no delegate, native reserve or close authority, and the same checks on CPI readback. |
| `vault.rs:233–273, 319–439, 460–488, 505–725, 751–823` | Exact distinct accounts, amount, token program, mint and destination, signer and writable flags, non-executable empty System authority, hint, vault key, token ownership, configuration, scaling, checked balances and exact deltas. |
| `pair_forest_w24.rs:1218–1401, 1577–1594, 1751–1765, 2863–2899` and `vault.rs:653–672, 974–1024` | Payment layout, unused hints, native rent, fee after withdrawal, signer seeds and settlement. Both payout planners receive hints, so the no-hint vault searches are unreachable from ASQ2. |
| `pair_forest_w24.rs:378–414, 652–686, 807–925, 965–1069, 1150–1199` and `history.rs:126–148` | Master, checkpoint, lane and current or next page each have a bump. The marker uses `create_with_seed` and has no bump. |
| `registry.rs:140–283, 286–490` and `pair_forest_w24.rs:1624–1676` | Readonly owner, registry and entry seeds, policy, immutable flags, pause, selection, activation and retirement, loader and ProgramData, verifier and proof accounts. |
| `programs/aspis-registry/src/processor.rs:387–510, 660–684, 733–765, 934–963, 1023–1060` | Canonical creation and subsequent validation of the registry and entry bumps. |
| `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs:153–345, 562–640` | The verifier derives the master, checkpoint, lane, registry, entry and, in V2, two ProgramData addresses with explicit bumps. |

Initialisation, deposits and checkpoints still search for other canonical addresses outside ASQ2. The [lifecycle probes](vaultbump/receipts/probes.json) cost at most 131,999 CU for initialisation, 761,302 CU for a deposit and 272,237 CU for a checkpoint.

## Signed measurements

I used the original mint (bump 254) and mint 64,114 from the 65,536-address enumeration (bump 241). For each registry format I started with no Pool accounts, initialised the pool, made nine deposits, checkpointed, settled four payments and checkpointed again for each asset. I compared the proof and return-data digests with PIN-6. At clock slot 150 the statements expire at slot 300. The same proofs also passed at slot 300, failed at 301 and failed after changing the proved expiry. Replays and rejections preserved the protected accounts.

| Payment | V1, 254 | V1, 241 | V2, 254 | V2, 241 |
|---|---:|---:|---:|---:|
| SOL transfer | 1,239,301 | 1,239,301 | 1,246,053 | 1,246,053 |
| SOL transfer, fee 37 | 1,240,277 | 1,240,277 | 1,247,029 | 1,247,029 |
| SOL withdrawal | 1,243,757 | 1,243,757 | 1,250,509 | 1,250,509 |
| SOL withdrawal, fee 37 | 1,243,474 | 1,243,474 | 1,250,226 | 1,250,226 |
| SPL transfer | 1,242,385 | 1,237,657 | 1,249,137 | 1,244,409 |
| SPL transfer, fee 37 | 1,249,998 | 1,241,839 | 1,256,750 | 1,248,591 |
| SPL withdrawal | 1,248,605 | 1,249,361 | 1,255,357 | 1,256,113 |
| SPL withdrawal, fee 37 | 1,258,980 | 1,260,847 | 1,265,732 | 1,267,599 |

The [PIN-6 suite](vaultbump/receipts/negative.json) passed 176 rejections and 22 controls. The [record suite](vaultbump/receipts/record.json) passed 87 rejections and eight controls. The [additional signed tests](vaultbump/matrix.py) rejected 32 individual changes for each mint and registry combination. I checked the expected Pool error before the verifier call and compared every instruction account other than the fee payer before and after rejection.

| Change in the signed test | Cases per combination |
|---|---:|
| Existing empty vault with an alternative authority at initialisation | 1 |
| On-curve or different valid stored bump at deposit | 2 |
| On-curve or different valid stored bump, incorrect hint, alternative authority key, writable authority, wrong owner, nonempty authority or wrong token authority, each on fee-only, withdrawal-only and combined payments | 24 |
| Incorrect master version, format binding, reserved byte, registry bump or entry bump | 5 |

## Search over proofs

I repeated the [eleven PIN-6 measurements](vaultbump/receipts/search.json) at zero, five and 127 leaves, with 1,500,000 trials per shape. For the rollover from 127 to 128 leaves I then measured every rank-valid proof at the maximum sibling counts 347, 347 and 307. Each search used 1,500,000 trials, a prefunded marker, a withdrawal with fee 37 and both registry formats. For each combination I also measured an ordinary proof, which I excluded from the maximum-capacity count.

| Bump | Carrier bytes | Maximum-capacity proofs | Peak CU | Counter |
|---|---:|---:|---:|---:|
| [254](vaultbump/receipts/rollover-254-400.json) | 400 | 15 | 1,277,169 | 399144 |
| [241](vaultbump/receipts/rollover-241-400.json) | 400 | 14 | 1,276,979 | 663304 |
| [254](vaultbump/receipts/rollover-254-2700.json) | 2,700 | 14 | 1,278,289 | 222684 |
| [241](vaultbump/receipts/rollover-241-2700.json) | 2,700 | 18 | 1,278,159 | 181109 |

The largest sample leaves 21,711 CU below 1,300,000. A uniform upper bound still requires joint accounting for arithmetic branches, sampling retries, ordering and every accepted settlement state described in [the cost analysis](CUBUDGET.md). The proof system, soundness parameters and grinding policy are unchanged.

## Source and proof work for adoption

The [candidate overlay](vaultbump/candidate.py) applies to the [PIN-6](V2-PIN-6.md) reconstruction from base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. The [source hashes](vaultbump/src6.sha256) include two retired callers that Rust still type-checks. I built the Pool with the PIN-6 features and the verifier with profile N, using SBF v3 and tools v1.57. The compiler reported 28 frame diagnostics for the Pool and zero for the verifier, as on PIN-6.

| Candidate ELF | Bytes | SHA-256 |
|---|---:|---|
| Pool | 313,712 | `6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a` |
| Verifier | 979,976 | `2c304c5deb4824ae083f724b0e9a217eb351b748664312ea2b3d79ca2a1b1660` |

The [overlay for R13](vaultbump/client.py) updates both command-line readers and the demo server to require version 5. The keeper includes the bump in its static master digest under a new domain. I compiled both command-line wallets and ran all four keeper tests successfully. The signed measurements use the PIN-6 simulator harness. Client integration still requires the browser and relayer suites with the candidate programs.

I estimate **22 to 34 job-hours** for the proof work. These estimates include the following dependencies.

| Estimated hours | Work |
|---:|---|
| 2–4 | Regenerate the Pool and verifier translations and compare declarations against `3083671b` and `6449e344`. Both include the master decoder. Compare the prover, client and browser emissions with `16506334`, `83aeeae3` and `cc3f06a0` after updating the shared source manifests. The proof arithmetic and transcript have no source changes. |
| 8–12 | Prove that successful initialisation writes the canonical pair, the master codec preserves the byte and every reachable checkpoint retains it. Connect the canonical result to address creation, the SPL plans, signer seeds and readback in [OrderedHistory](funds11/OrderedHistory.lean), [RuntimeLinks](funds11/RuntimeLinks.lean) and [PoolOpsRef](funds11/PoolOpsRef.lean). |
| 6–10 | Recheck the verifier account decoder, both registry branches and canonical registry creation, including the V1 owner invariant. Update the [codec](compose6/Codecs.lean) and [registry witnesses](compose6/RegistryAuth.lean), the custody and CPI refinements and the concrete master fixtures. |
| 6–8 | Recompose both [Pool headlines](closeout/Pool6.lean), including expiry, and audit the axioms against [the 86-name baseline](auditfix/axioms-pin6.tsv). Allow for one full dependency replay after focused checks. The [PIN-6 replay](REDO6.md) took 1 h 55 min elapsed and 14,182 seconds summed across modules. |

For a new pin, regenerate the source, LLBC, Lean, ELF and client records corresponding to [pin18](pin18), [the R12 checker](pin_check19.sh) and [pin20](pin20), including the shared [client closure](xclient6/closure-sources6.sha256). Recheck the registry and upload ELF hashes against PIN-6 and refresh the deployment certificates and digest-dependent fixtures. Of the four on-chain programs I rebuilt the Pool and verifier. I added no Lean axioms or cryptographic assumptions.

## Reproduction

Run `python3 -B docs/v2-128/vaultbump/check.py` from the repository root to compare the candidate receipts with the PIN-6 cases, proof digests and query orders. On BUILD_HOST the [replay](vaultbump/replay.sh) takes the prepared PIN-6 workspace and the repository's `docs/v2-128/pin20` directory. It copies the source trees and release caches into a new sibling. Each build and simulator command runs with at most two workers, 6 GiB memory high, 8 GiB maximum and zero swap allowance.

The [focused Rust tests](vaultbump/units.sh) passed 13 codec cases, eight registry cases, two comparisons with the frozen vault initialisation code and the alternative signer test. I compiled the codec as an integration test because unrelated field types in the PIN-6 `point_copy` unit tests disagree. The [unit fixtures](vaultbump/units.py) supply canonical V1 bumps in place of zero placeholders and expect the address error on a V2 bump mismatch.

The [measurements](vaultbump/receipts/times.tsv) record individual commands. I reused the statement-indexed proof caches for the matrix and record cases. The search runs generated their proofs again. The first Pool compile required edits to retired callers. The first extended search omitted the staged proof account while replacing the registry fixtures, so I restored the account before collecting the results. I corrected a shell driver after editing the running copy. Each of the four standard commands exited zero and wrote its result before the driver exited 2.
