# Aspis V1 to V2 parity on PIN-6 and client R13

We compare the 82 items of PARITY3 with [V2-PIN-6](V2-PIN-6.md) and [R13](WALLET13.md). The Rust base is `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. The program overlay is in `pin18` and the wallet overlay in `pin20`. We checked all eight items of `pin20/pin_check20.sh`, including agreement on the 419 files used for the R12 client translation. The browser, service and CLI crates lie outside that list. We therefore emitted the browser wrapper again from R13.

In [Single7.lean](closeout7/Single7.lean) I proved the per-payment results for native SOL and legacy SPL vaults. Each theorem covers soundness, custody, redirect resistance, wallet and framed browser privacy, fresh verifier acceptance and the Pool clock check. The [proof notes](CLOSEOUT7.md) distinguish the experiments and give the assumptions and reproduction commands.

## Complete ledger

The evidence column distinguishes theorems, implementation records and measured results. Measurements come from the cited runs. The devnet figures refer to the recorded deployment dates. Earlier tests retain their original version where the current pin lacks a corresponding run.

### A. Programs and accounts

| Row | V1 function | PIN-6 evidence and remaining work |
|---|---|---|
| A1 | Circle STARK verifier | `programs/r1-cost-probe`, variant N, 979,976 bytes, SHA-256 prefix `e164995b` in [the ELF list](pin18/pin18-elf.tsv). |
| A2 | Verifier registry | Registry `0ff3ed91`, 179,312 bytes. The version 1 registry format remains in use for profile activation and freeze in [DEVNET6](DEVNET6.md). |
| A3 | Proof staging | Upload `cd59a36c`, 19,512 bytes. Each staged account carries an 848-byte live tree and a 65,372-byte proof, 66,220 bytes in total. |
| A4 | Initialise SOL and SPL | Pool `74863c57`, 313,088 bytes. We derive genesis from AS2I in [ComposedSoundness](funds12/ComposedSoundness.lean). Both pools ran in DEVNET6. |
| A5 | Deposit | AS2D v2 accepts up to 512 carrier bytes. The PIN-6 lifecycle probe measured a peak of 762,756 CU. |
| A6 | Checkpoint | AS2C covers eight lanes. The same probe measured 272,221 CU. |
| A7 | Withdrawal and transfer | After staging, one ASQ2 transaction verifies and settles each payment, including Pool operations. The signed PIN-6 matrix measured a peak of 1,268,670 CU. See F4 for the search. |
| A8 | Multiple pools | The two DEVNET6 pools have distinct masters and vaults under the same four programs. |
| A9 | Layouts | The master, lane, checkpoint and page retain ASM8, ASPF24L1, ASPF24C3 and ASP2. DEVNET6 records 48-byte markers and 888-byte returns. The 316-byte payment now includes little-endian expiry at offsets 312 through 315. |
| A10 | Retire width 8 | The release excludes `legacy-width8`. The four old Pool and three verifier routes rejected direct calls. [REDO6](REDO6.md) covers the four remaining Pool dispatch cases. |
| A11 | Bind program IDs | DEVNET6 used verifier `09d206e9`. All 63 bytes differing from the canonical verifier lie in the two 32-byte ID fields. |
| A12 | Authority and immutability | DEVNET6 used four upgradeable programs. Immutable deployment needs an authorised finalisation and a recorded authority check. |
| A13 | Recover rent | PIN-6 retains checkpoint and upload closure. DEVNET6 §§7–9 record sweeps and the return of the previous deployment's rent. |
| A14 | Deployment record | DEVNET6 records PIN-6 on 24 December, including closure of PIN-5. [EDGENET6](EDGENET6.md) used a different Pool for carrier delivery. |
| A15 | Workspace | The browser and service are workspace members. [RELOCATE](RELOCATE.md) records a separate layout exercise with R12 and standalone crates. Its client build predates R13. |

### B. Notes

The PIN-6 changes to expiry and dispatch leave the AIR and payment relation intact. The construction below follows [FAERIE-V2](FAERIE-V2.md), [SENTINEL](SENTINEL.md) and the statement sources identified in [the client manifest](xclient6/closure-sources6.sha256).

| Row | V1 function | PIN-6 evidence and remaining work |
|---|---|---|
| B1 | Note format | The width-24 statement types use ten field limbs per 40-byte digest. |
| B2 | Commitment | `poseidon24.rs` uses two width-24 permutations and the fifth-power S-box for a note commitment. |
| B3 | Nullifier | `derive_nullifier_24` uses the nullifier domain. D7 specifies the work assumptions. |
| B4 | Output salts | D1 uses parallel squeezes with domains `0x41530007` and `0x41530008` in blocks 29 and 32. |
| B5 | Occupancy | B3 puts the second occupancy bit in lane 22 under `0x41531006`. A zero final limb incurs no sentinel refusal. |
| B6 | Change and recipient notes | D1 separates the two output salts. [B3REPLAY](B3REPLAY.md) includes the zero-change case and REDO6 preserves the relation. |
| B7 | Deposit salt and lane | The Pool derives the salt from the lane and expected leaf index and checks stale indices on AS2D. See `pair_forest_w24.rs`. |
| B8 | Withdrawal change | The regression at `a323335c43d` uses `dupnf.js` and `dupnf-check-v2.test.mjs`. R13 ran all 40 Node tests. |

### C. Clients

| Row | V1 function | R13 evidence and remaining work |
|---|---|---|
| C1 | SIMD and threaded prover | The R13 WebAssembly hash starts `b717ef30`, identical to R12. WALLET-PARITY2 records the earlier CLI and one, two, four and eight thread byte comparisons. |
| C2 | Browser and wallet adapter | [WALLET13](WALLET13.md) records three signing modes, migration, expiry, plan cancellation, interrupted sends and SPL drain in LiteSVM. |
| C3 | Scan and finalised indexer | DEVNET6 includes fresh-profile rescans. [INDEXER](INDEXER.md) covers the standalone indexer on PIN-5R. Reconcile that indexer against PIN-6 histories with expiry. |
| C4 | Key derivation | [KEYS](KEYS.md) describes phrase, password plus signature, legacy signature and viewing modes. REDO6 includes [the key proofs](KEYSPROOF.md). R13 ran the CLI key tests. |
| C5 | Encrypted delivery | [WALLET-PARITY](WALLET-PARITY.md) describes X-Wing and the ASC8 and ASNE carriers. Carrier confidentiality is a D4 premise. |
| C6 | Durable nonce store | Browser reservations use OPFS. [CLIWALLET](CLIWALLET.md) covers intent replay and torn writes. R13 tests interrupt a payment after reservation. |
| C7 | Retry and refusal | D11 covers the internal eight attempts. R13 stops an interrupted plan and requires reconciliation before resuming. GATES6 records a timeout with unknown outcome for the CLI expiry case. Report the expiry cause when confirmed. |
| C8 | Duplicate nullifiers | `received_v2.rs`, `balance_summary_v2.rs` and `dupnf.js` implement deduplication. See B8 for the test. |
| C9 | Balance and approval | R13 selects the least feasible number of distinct inputs, displays per-payment fees and journals the approved plan. Timing and common withdrawal addresses can reveal grouping. |
| C10 | Relayer protocol | R13 ran 31 service tests. [RELAYDEST](RELAYDEST.md) describes the destination query. H1–H4 distinguish the separate service overlay. |
| C11 | Solflare acceptance | DEVNET6 used headless Chromium, a test signer and phrase mode. Exercise a physical wallet and the Solflare adapter together. |
| C12 | Mobile and QR | WALLET-PARITY2 measured CPU quota emulation. Physical Android and iOS timings and the QR kit remain to be collected. |
| C13 | CLI, witness store and keeper | R13 ran ten CLI tests, eight signed matrix cases and interruption and resume tests on the encrypted store. RELOCATE records the R12 keeper build. |

### D. Formal results

| Row | V1 claim or check | Evidence and scope on PIN-6 and R13 |
|---|---|---|
| D1 | Knowledge soundness | For one submission with no prior queries and the [parsed call counts](CLOSEOUT7.md#counting-the-verifier-calls), I proved extraction error below `2^(-133)` in the classical random-oracle model without grinding. |
| D2 | Wallet privacy | For one payment the [statistical distance](closeout7/Bounds7.lean) is at most `620901 / 10^45 + 2^(-211) < 2^(-130.24)`. |
| D3 | Prover and wallet refinement | I proved the [joint comparison](closeout7/Wallet7.lean) under uniform seeds, query coverage, recorded wallet execution, honest inputs, durable publication and allocation success. |
| D4 | Browser page | [browser_privacy7](closeout7/Browser7.lean) gives D2 for the full AS2REL01 body under [fixed preparation across oracle tables](AUDIT6.md#the-browser-quantifiers) and receipt verification. The recorded withdrawal witnesses one receipt. Applying this to a running page requires public or simulatable framing data, secure encryption, durable exclusive storage, faithful JavaScript and transport, authentic WebAssembly and hash fidelity. R13 plan selection and timing lie outside this experiment. |
| D5 | Native SOL conservation | `native_pool7` includes A5 from AS2I through the ordered spend history. We assume SDK and physical execution rows, logged verifier queries and the correspondence between spends and submissions. |
| D6 | Legacy SPL conservation | `spl_pool7` uses the SPL custody specification and mint and token runtime conditions. For both vaults the [metered ledger game](funds11/OrderedHistory.lean#L599) tests collisions and zero images on the full list of created and spent pairs. |
| D7 | Redirect resistance | [redirect_of_wallet](closeout7/Redirect7.lean) bounds the executed event by the D2 loss, simulator tape and extraction losses and twice `level(work)`. It assumes metered work, uniform keys, owner preimage resistance and nullifier collision resistance. |
| D8 | Double spending | The A5 marker field gives uniqueness, retention and freshness. Replaying each of the eight signed PIN-6 settlements left state unchanged. |
| D9 | Physical custody | Both theorems include vault accounting via `physical_custody_w24` on the same history. The SDK and CPI conditions are those of [FUNDS17](FUNDS17.md) with PIN-6 dispatch. |
| D10 | Non-vacuity | I checked the [one-payment wallet equations](closeout7/Scope7.lean) with zero queries and with adaptive queries. REDO6 includes the slot-zero settlement fixture. See [remaining obligations](CLOSEOUT7.md#remaining-obligations) for the joint spending instance. |
| D11 | Fresh completeness | [pinned_row_refines](closeout/Retry6.lean) proves `RefinesAttemptAt` on each live translated row with the actual derived seed and balanced guard. In `fresh_bound` we proved exhaustion below 4.2078 × 10⁻⁹ and absence of verifier-accepted publication below 4.208 × 10⁻⁹ per fresh honest call. Settlement also needs a live request and successful submission. |
| D12 | Extraction cost | [XCOST3](XCOST3.md) counts 99,014,690,126 operations per acceptance, below 2³⁷. REDO6 includes the cost modules. |
| D13 | Charon and Aeneas | Translation prefixes are `6449e344` verifier, `16506334` prover, `3083671b` Pool, `83aeeae3` client and `cc3f06a0` [R13 wrapper](closeout/raw.sha256). |
| D14 | Selection and axiom audit | The [focused checks](closeout7/check.py) compare all 86 names for each pool theorem against the PIN-6 baseline. The [previous selection](closeout/verify.py) includes additional driver and wrapper helpers. |
| D15 | Public checker | [REVIEW-V2](REVIEW-V2.md) describes the PIN-5/R9 bundle. Retarget the public entrypoint to the R13 pin check and D14 tables. |
| D16 | Clean replay | REDO6 at `99a3fd1974d` compiled 2,788 modules from empty directories. The [focused receipts](closeout7/runs.tsv) cover the new proofs and nine dependencies. A clean replay of the combined selection remains for the main candidate build. |

### E. Documentation

| Row | V1 publication | V2 evidence and remaining work |
|---|---|---|
| E1 | Soundness exposition | [SOUNDNESS-V2](SOUNDNESS-V2.md) gives the model. Use D1 and D7 for the current executed statements when replacing the root account. |
| E2 | Trust boundaries | TRUST-V2 describes the cryptographic and platform assumptions. Its binary sizes and deployment discussion need the A1–A4 and A11 figures. |
| E3 | Coverage table | [COVERAGE-V2](COVERAGE-V2.md) predates D4, D7 and D11. Use D14 for the declaration lists at cutover. |
| E4 | Technical paper | The V1 verifier paper needs a V2 treatment of the AIR, oracle experiment and settlement. |
| E5 | System overview | Adapt the root overview to ASQ2, expiry and R13 approval and recovery. See V2-PIN-6 and WALLET13. |
| E6 | Engineering history | [ELFSIZE](ELFSIZE.md) and V2-PIN-6 record the size and compute measurements for a V2 engineering account. |
| E7 | Reproduction guide | The branch contains the guide and bundle in REVIEW-V2. D15 covers the version change. |
| E8 | Root introduction | The branch README describes V2 with PIN-5 figures. Replace those figures with F4 and F5 at cutover. |
| E9 | Website and demo | The repository evidence covers the browser wallet. Publishing a matching external site and recordings is a separate release task. |

### F. Measurements and tests

| Row | V1 test | PIN-6 evidence and remaining work |
|---|---|---|
| F1 | Signed LiteSVM negatives | V2-PIN-6 records 176 rejections and 22 acceptances. [GATES6](GATES6.md) adds a record suite with 87 rejections preserving state and eight acceptances. Both pools accept equality at expiry. |
| F2 | Single-check mutations | GATES6 records 77 of 80 killed, all three forged-proof gates passed and 693 native mutations rejected per fixture. X06, X07 and X09 preserve raw-slice hashing on SBF. A two-sided expiry omission test remains. |
| F3 | Fuzzing | FUZZ2 records 41 million executions on PIN-5R. Repeat coverage of the changed parser and dispatch on PIN-6. |
| F4 | Matrix and CU search | Eight signed cases passed. The eleven-case search measured 1,280,107 CU at most, 19,893 below 1,300,000. WALLET13 measured a maximum of 1,265,556 CU per part. Each part is an ordinary payment with one verification and settlement transaction. |
| F5 | Devnet | DEVNET6 records peaks of 1,257,403 CU for eight helper payments, 1,260,937 for eight CLI payments and 1,259,375 for headless Chromium on R12. Expired requests failed before the verifier. The equality case ran locally. |
| F6 | Reproducible builds | RELOCATE records matches for the four canonical ELF hashes. R13 preserves the R12 WebAssembly bytes. The current static check is `pin20/pin_check20.sh`. |
| F7 | Prover and phase timings | WALLET-PARITY2 contains older timings. Retarget the PIN-2 phase profiler in `profile` to variant N. |

### G. Operations

| Row | V1 operation | Evidence and remaining work |
|---|---|---|
| G1 | Deployment and freeze | DEVNET6 §11 lists the PIN-6 preparation and run scripts. A12 covers finalisation. |
| G2 | Authority and signer handling | DEVNET6 distinguishes upgrade and registry authority. KEYS describes the derivation and migration choices. H2 covers service signing. |
| G3 | SOL and rent recovery | [OPS2](OPS2.md) records the earlier rehearsal of `ops/recover.py`. DEVNET6 records the later sweeps and program closures. |
| G4 | Monitoring | `ops/authorities.py` and the keeper and relayer health endpoints support manual checks. Schedule the audit and configure alerts for an operated deployment. |

### H. Service and client safeguards

[HARDENWIRE](HARDENWIRE.md) records 38 service tests on a separate PIN-5 overlay. The R13 client overlay leaves the R12 service in place. H1–H4 require integration and tests on the service selected for release.

| Row | V1 safeguard | Evidence and remaining work |
|---|---|---|
| H1 | RPC quorum and HTTPS | The overlay checks agreement and refuses conflicting simulations. Its two local endpoints shared a simulator. Deployment needs independent providers. |
| H2 | Unix socket signer | The overlay isolates funding and sponsorship and tests refusal when the signer is unavailable. The staging key stays in the relayer. |
| H3 | Journal and finality | The overlay journals signed submissions and reconciles interrupted finality polling. R13 has a separate wallet plan journal. |
| H4 | TLS and limits | The overlay validates proxy configuration and limits requests by address. An operator must supply the TLS terminator. |
| H5 | Encrypted CLI store | CLIWALLET describes the identity and witness stores. WALLET13 covers plan persistence and recovery after interruption. |
| H6 | Quiet reads | RELAYDEST routes destination reads through the relayer by default in both wallets. This still discloses the destination to the relayer. Check all CLI and library reads against the bulk scan policy. |
| H7 | Conflict corpus | The CLI recovery tests include conflicting intents. A pinned width-24 corpus spanning both clients and service conflicts remains to be assembled. |
| H8 | Old verifier crate | RELOCATE retains `programs/aspis-verifier` for V1. The V2 verifier is A1. |
| H9 | Mainnet recovery | A13 and G3 cover local and devnet operations. Mainnet recovery procedures require a separate authorised rehearsal. |

### N. Additional V2 obligation

| Row | Property | Evidence and remaining work |
|---|---|---|
| N1 | Binary correspondence and compute ceiling | F6 links source and binary by reproducible build. In [ELFCORR](ELFCORR.md) I proved local equivalences for six verifier blocks and compared four complete functions on test inputs. The remaining work covers the full ELFs and the analytical worst-case bound for verification and all Pool operations. F4 is a measured maximum. |
