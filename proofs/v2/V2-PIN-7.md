# V2-PIN-7 and the SPL vault authority

At initialisation the Pool derives the canonical SPL vault authority from the master address and records the bump in byte 50 of the 384-byte master. For each payout the Pool derives the address once with the stored bump, checks the hint and the vault's token authority, then signs with the same bump. The mint therefore has no effect on the number of authority derivations during settlement. The Pool and verifier require version 5 at offsets 4 and 20. Native pools store zero at offset 50. Existing version 4 pools have no migration instruction.

Both registry formats now require the owner and the address derived from each stored bump. Canonicality depends on how the Pool and registry initialise and preserve their accounts. The [source comparison](VAULTBUMP.md#other-addresses-on-the-payment-path) lists the corresponding checks by file and line. The [expiry comparison and retired instructions](V2-PIN-6.md#retired-instructions) are unchanged. After staging the 65,372-byte proof and 848-byte afterstate, the Pool verifies and settles the payment in one transaction.

## Programs

I built all four programs for SBF v3 with tools v1.57. The Pool retains its release profile and the other three programs use [profile N](ELFSIZE.md). The Pool compiler reported 28 frame diagnostics. The other builds reported none.

| Program | Bytes | SHA-256 prefix |
|---|---:|---|
| Pool | 313,712 | `6e7e3627` |
| Verifier | 979,976 | `2c304c5d` |
| Registry | 179,312 | `0ff3ed91` |
| Upload | 19,512 | `cd59a36c` |
| Total | 1,492,512 | |

The [program manifest](pin21/pin21-elf.tsv) gives the full digests and features. The registry and upload binaries agree byte for byte with PIN-6.

## Signed LiteSVM measurements

I ran the eight SOL and SPL transfers and withdrawals with fees of 0 and 37 for each registry format and each mint. The second mint had the lowest authority bump in the [65,536-mint sample](CUBUDGET.md). Each row started with empty Pool accounts. The signed limit after staging was 1,299,999 CU.

| Authority bump | Registry format | Payments | Rejections with unchanged state | Peak payment CU |
|---:|---:|---:|---:|---:|
| 254 | 1 | 8 | 32 | 1,258,980 |
| 254 | 2 | 8 | 32 | 1,265,732 |
| 241 | 1 | 8 | 32 | 1,260,847 |
| 241 | 2 | 8 | 32 | 1,267,599 |

The [four receipt hashes](pin21/receipts/matrix.sha256) match the [candidate results](vaultbump/receipts), including the proof and return-data digests, expiry checks and replay outcomes. The peak leaves 32,401 CU below 1,300,000. The [larger candidate search](VAULTBUMP.md#search-over-proofs) reached 1,278,289 CU. Both figures are measurements.

I repeated the [FUZZ6 cases](FUZZ6.md) with the new ELF digests and the original seed. Of 3,056 signed transactions, 82 succeeded and 2,974 failed with protected state unchanged. No rejection exhausted the compute budget. A fee-paying withdrawal with a zero-decimal SPL mint cost the most at 1,268,385 CU. The [receipt](pin21/receipts/fuzz6.json) records the counts by family and the cost of every accepted case.

I also repeated the signed rejection and record suites. All 176 and 87 rejections respectively preserved state, and all 22 and eight controls succeeded. The [two receipt hashes](pin21/receipts/rejections.sha256) match the [instruction](vaultbump/receipts/negative.json) and [record](vaultbump/receipts/record.json) cases after removing diagnostic text.

## Observed withdrawal

I ran the signed SPL chain fixture with slot and expiry both zero to retain the payment bytes used in the earlier codec calculation. The transfer cost 1,254,710 CU. The withdrawal cost 1,265,595 CU including settlement. In the six calls I recorded the carrier, Pool, marker, verifier and two token transfers before and after execution. The verifier received the first 429 bytes of the Pool request and returned 888 bytes. The vault held 970,000 base units before settlement, 720,000 after the recipient transfer and 683,000 after the fee. Replays preserved state.

The [trace digest](pin21/receipts/observation.json) covers all twelve instruction contexts with hashes of the account contents. The [reconstruction](pin21/snapshot.py) reuses the [earlier images](compose6/evidence). The only differences are the three master bytes at offsets 4, 20 and 50, the Pool and verifier digests in the two registry records, the simulator payer and its two occurrences in the instruction sysvar. I compared the reconstructed trace and all 32 distinct byte strings with the new observation. The staged proof SHA-256 is `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f`. In `Observed7` we proved the six decoded master, registry and entry values for the Pool and verifier on these bytes.

## Reproduction

Run `bash docs/v2-128/pin_check21.sh .` at the repository root. Pass `--elf-dir DIR` to compare all four binaries. The [source recipe](pin21/prepare.sh) reconstructs the Rust trees from `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through the PIN-6 overlays, then applies the [seven source changes](vaultbump/src6.sha256). The prover retains its 854 PIN-6 inputs. For client R13 I applied the [version 5 readers and keeper digest](vaultbump/client.py) after the wallet overlay. The only changed file in the client proof source manifest is the shared master codec.

On BUILD_HOST I used a fresh sibling of the prepared PIN-6 workspace and copied the source trees, harness, release cache and proof caches as in [the candidate recipe](vaultbump/replay.sh). After `vaultbump/build.sh`, run `bash sbf.sh . src6n candidate PROGRAM fat 1 2` for each of `registry` and `upload`, then copy the two shared objects into `elf/`. Run [signed.sh](pin21/signed.sh) with the prepared workspace as its argument and then run [capture.sh](pin21/capture.sh), [rejections.sh](pin21/rejections.sh), [observe.sh](pin21/observe.sh), [trace.py](pin21/trace.py) and [collect.py](pin21/collect.py) in the new workspace. Use the candidate's three fixture caches and two auxiliary programs. Only the final observer build changes the private simulation runtime. The [build and run measurements](pin21/receipts/signed.tsv) give exit status, wall seconds, peak process RSS in KiB and swaps. Each scope had memory high at 6 GiB, a maximum of 8 GiB and swap disabled.

## Translations

I regenerated the Pool and verifier with Charon 0.1.315, Aeneas `0d21a9ec`, Rust nightly 2026-09-17 and Lean 4.36.0-rc2. Both strict translations and the Lean checks returned zero. The verifier changes cover the version constant, the master type and its decoder. In the Pool the new field also affects initialisation, master encoding, deposits and payout planning. The Pool now derives both registry addresses from the records in each format.

| Namespace | PIN-6 Funs | PIN-7 Funs | PIN-7 Types | Charon functions |
|---|---|---|---|---:|
| Pool | `3083671b` | `25c09b9f` | `02421c92` | 772 |
| Verifier | `6449e344` | `34321ed9` | `7d48aec5` | 1,555 |

From the reconstructed workspace run [emit.sh](pin21/emit.sh) with arguments `pool verifier` and the tool variables from the [extraction recipe](pin5/emit_v2_pin5.sh). The [LLBC hashes](pin21/pin21-llbc.tsv) include a second digest after replacing the source and output paths. The [raw Lean hashes](pin21/pin21-raw-lean.sha256) include the external templates and the unchanged prover. Pass `--emission-dir emit` to the checker in the original build workspace to compare the two LLBC files and raw translations, or `--lean-dir joint/src` to compare all six types and functions files. The [measurements](pin21/receipts/emission.tsv) cover each translation and the standalone Lean checks.

For the shared declarations run [joint.py](pin21/joint.py) with the prepared prover source directory that contains `AspisV2Prover/` for [externals10.py](clientproof10/externals10.py). The [joint manifest](pin21/joint.sha256) pins the concrete standard library definitions and the common SDK declarations. The program types and function bodies remain byte-identical to the raw emissions.

## Master records, custody and registry

For a fixed master, `V2.Pin7.initial_spl` relates successful SPL initialisation to the two address searches, account creation and the encoded master write. Byte 50 contains the vault search bump. In `checkpoint_update` we extracted the old bytes and new encoded master from each successful checkpoint handler branch. By induction in `images_bump`, the byte stays constant through any sequence of these updates. The relation `Images` requires the next read to use the previous written image of that account.

In `Custody.canonical_settlement` we used the canonical search result, the byte invariant, successful decoding, withdrawal planning with a hint and successful settlement. The hint, plan and signing seeds use the same bump. The signed call returns both copies used for the exact balance check. The explicit SDK premises are public key equality and `SearchCreates`, agreement of address creation with a successful search on the same seeds. In `Registry.both_formats` we derived ownership, account flags and both address checks from successful registry selection. The two stored bumps come from the decoded records.

In `Init.initial_vault` we used the master and mint keys at account indices 0 and 9, and the legacy token program ID. For an existing vault the Pool reads account 10 directly. For a fresh vault it passes the search result to `InitializeAccount3` and reads back the copy returned by that call. In either case the decoded mint and authority agree with the inputs, the amount and delegated amount are zero and the vault has no delegate, native flag or close authority. In `Header.encode_master_bytes_0_2` we proved preservation of the master magic bytes at offsets 0 and 2. In `Header.decode_pool_v1_pair_forest_master_v1_asset_can` we proved that the asset identifier of a successfully decoded master is less than $2^{31}-1$.

In `Credit.canonical_deposit` the SPL vault record at index 3 of the five transfer accounts has the canonical authority. The planned increase is the deposit amount times the base unit scale. In `Payout.plan_custody_transfers_w24_payout_eq` the withdrawal and fee amounts use 1,000,000 lamports per SOL value unit and $10^{\max(0,d-3)}$ base units per SPL value unit for a mint with $d$ decimals. Both SPL legs retain the authority and bump when the Pool adjusts the fee plan's starting balance.

In [Payment7.lean](pin21/proofs/Payment7.lean) we proved `Payment.terminal` for successful ASQ2 handler calls. It relates the decoded request and expiry to the borrowed master, registry authentication, the call to the selected verifier, its return data and both settlement legs. We used the SDK premises on equality, lamports and empty account data. In `Payment.from_initialisation` we applied this result after successful SPL initialisation. Given `ReadsFrom` for the written master and `SearchCreates`, every SPL leg used the canonical authority and bump. The read premise requires the same account key and a chain of master images.

In `JointCalls.shared_bump` we proved that if the verifier and Pool successfully decode the same slice, both read the same vault authority bump. In `Cpi.terminal_calls_exact` we retained the exact verifier call from a successful terminal execution, including the request bytes, seven read-only account metas, eight account handles and the returned bytes. The same handler execution supplied the checked expiry, registry selection, custody plans, settlement and terminal write. In `Cpi.terminalVerifierCpiReturn24_unique` we proved uniqueness of the returned bytes for fixed accounts, request and layout.

I captured [three master images](pin21/receipts/masters.txt) after checkpoint zero in the signed format 2 runs. Both translated decoders returned the complete expected records with bumps 0, 241 and 254. For each of the six equations Lean reported only `propext`, `Classical.choice` and `Quot.sound`. To reproduce the capture run [capture.sh](pin21/capture.sh) after the matrices and before collecting receipts. Compare the resulting `receipts/masters.txt` with the committed images.

After generating the joint sources run [proofs.sh](pin21/proofs.sh). Use [one.sh](pin21/one.sh) for one module at a time, with fresh object directories. For the verifier, prover and Pool in that order, check `TypesExternal`, `Types` and `FunsExternal`, followed by `Funs` for the verifier and Pool. Check the Pool's `JointAliases` after its `Funs`. The proof order is `Vault7`, `Master7`, `Writes7`, `Canonical7`, `Custody7`, `Registry7`, `Codec7`, `Witness7`, `Credit7`, `Payout7`, `Legs7`, `Inputs7`, `Terminal7`, `Payment7`, `Observed7`, `Init7`, `InitialVault7`, `Header7` and `JointCalls7`. The [focused measurements](pin21/receipts/joint.tsv) identify the exact module sources by SHA-256. Run [audit.py](pin21/audit.py) with `--collect WORKSPACE` to extract the [axioms by theorem](pin21/receipts/axioms.tsv) from the logs. The pin checker regenerates the sources and compares the names with the [86-name baseline](auditfix/axioms-pin6.tsv).

I stopped the first combined terminal check (source `80d3f447`) at 100.11 s, peak 5,315,144 KiB, exit 143, zero swaps. I corrected the registry selection type and separated the input equations from the handler inversion. The two checks used 1.33 s and 1.62 s with peak RSS at most 2,807,264 KiB. Substitution of either PIN-6 function file in the PIN-7 tree failed the source check.

## Run totals

For revision `405343dc6f8bf404fd1e4ca2448854d2848d5772` I summed the wall times of the recorded successful commands in each group and took the largest individual peak RSS. The first three groups ran on BUILD_HOST. I ran the source and receipt check locally with the ELF, joint and cone inputs. The per-module source hashes identify the generated files used in the Lean checks.

| Group | Commands | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|---:|
| [Programs, harnesses and signed transactions](pin21/receipts/signed.tsv) | 19 | 0 | 377.86 | 656,336 | 0 |
| [Translation and standalone modules](pin21/receipts/emission.tsv) | 14 | 0 | 731.11 | 4,809,556 | 0 |
| [Shared declarations and focused Lean files](pin21/receipts/joint.tsv) | 31 | 0 | 197.27 | 4,258,604 | 0 |
| [Pin checker](pin_check21.sh) | 1 | 0 | 8.58 | 112,464 | 0 |

## Proof sources for the joint histories and Pool theorems

From the workspace run `python3 -B pin21/cone.py MAIN_SRC joint/src OUTPUT`. Here `MAIN_SRC` is the source directory of the PIN-6 R13 `main_cone10` package, identified by the [input hashes](pin21/cone-inputs.sha256), and `OUTPUT` is a new directory. To repeat the comparison pass `--lean-dir joint/src --cone-src MAIN_SRC` to the pin checker. I reproduced all [52 output hashes](pin21/cone-output.sha256).

The overlay includes the 13 joint translation files, `Vault7` and 13 replacements in `f10`, `funds11`, `compose5` and `compose6`. It carries the initial search result into the token CPI, passes the bump to the deposit and withdrawal planners and rebuilds the snapshot from the observed bytes. The concrete authority call in `compose5/Mint.lean` uses the three seeds supplied to address creation. The eight `jointwit` files and 17 `closeout7` files are unchanged. Each group needs its own source root because the files import siblings by module name. Keep the joint translations in their respective packages. The two groups depend on the rebuilt common proofs and the R13 wallet and browser results.

The [57 focused results](pin21/receipts/axioms.tsv) used 57 of the 86 baseline names. To extend those results to the Pool theorems, compile the physical history and wallet dependencies against PIN-7, check the joint instances and the four general and single-submission declarations in `Pool7` and `Single7`, then replay the closure from fresh objects and compare the axiom sets. The [campaign obligations](CLOSEOUT7.md#remaining-obligations) apply separately. A uniform transaction cost bound must also cover every admitted proof and Pool layout.
