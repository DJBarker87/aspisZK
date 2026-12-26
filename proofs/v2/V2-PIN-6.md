# V2-PIN-6: expiry slot, width-8 instructions removed from the build, ELFSIZE variant N

V2-PIN-6 is the candidate program set for the V2 release. It differs from V2-PIN-5 in three ways. Every payment statement carries an expiry slot that the Pool checks against the clock before any state change. The width-8 (V1) instructions that were still compiled into the Pool and the verifier are behind a cargo feature that is off in the release build. The verifier, registry and upload programs are built with ELFSIZE variant N, which is described in [ELFSIZE.md](ELFSIZE.md). The client changes for the expiry slot are client R12.

Artefacts are in [pin18](pin18) (the directory name follows the repository's numbering of pins and client records; the existing `pin6` directory belongs to V2-PIN-5R). The checker is [pin_check18.sh](pin_check18.sh), the measurements are in [v2-pin6-evidence](v2-pin6-evidence). The overlay [pin18/v2_pin6.py](pin18/v2_pin6.py) is applied to the V2-PIN-5 source trees prepared by `pin5/prepare_v2_pin5.sh` and `pin5/prepare_v2_pin5_prover.sh`; it asserts the exact V2-PIN-5 text of every region it edits. Nothing here is deployed. The base commit is `43efee80665356da7e07ca4cbb9617f7f1f01cbc`.

## Retired instructions

| Program | Instruction | Discriminator | State in V2-PIN-6 |
|---|---|---|---|
| Pool | width-8 initialise (`AS8I`) | bytes `41 53 38 49` | gated by feature `legacy-width8`, off; rejected with `InvalidInstructionData` |
| Pool | width-8 checkpoint (`AS8C`) | bytes `41 53 38 43` | same |
| Pool | width-8 deposit (`AS8D`) | bytes `41 53 38 44` | same |
| Pool | width-8 settlement (`ASQ8`) | bytes `41 53 51 38` | same |
| Verifier | stage 1 of the width-8 flow | `[3, 10]` | gated by `legacy-width8`, rejected with `InvalidInstructionData` |
| Verifier | stage 1 of the width-8 flow | `[3, 11]` | same |
| Verifier | width-8 settlement (`ASQ8`) | bytes `41 53 51 38` | same |

The V2 lifecycle that remains is the Pool's `AS2I`, `AS2D`, `AS2C` and `ASQ2`, the verifier's `ASQ2` settlement adapter and `close_checkpoint` (`[7, seed_len, seed]`), the registry, and the upload program (write `0x01`, close `0x02`). The afterstate instructions (`ASF8` and its relatives) and verifier tags 4, 5 and 6 were already outside the one-transaction build at V2-PIN-5 and are rejected there as before. The registry's "version 1" is a registry format, not the width-8 protocol; the devnet deployment uses the version 1 branch (programs not finalised, flag `IMMUTABLE_REGISTRY`), so that branch is kept. Retiring it would be a change of deployment mode and is outside this pin. The upload program has no width-8 instruction.

## Expiry slot

The payment statement is 316 bytes in both layouts, with a 4-byte zero pad at bytes 312 to 315. In V2-PIN-6 that pad is `expiry_slot`, a little-endian `u32`. The statement bytes enter the Fiat-Shamir transcript as public bytes, in the same way as the delivery digest, so changing the field after proving makes the proof fail in the verifier. The AIR and the payment relation are unchanged; the expiry slot is a public input that no constraint reads, like the fee payout and the destination. The proof stays at 65,372 bytes.

The Pool compares the clock slot with the field right after the stage-1 decode of the request in `process_pair_forest_terminal_w24`, before layout planning, carrier checks, custody, the nullifier marker, the verifier CPI and every write. A payment is accepted when the clock slot is at most `expiry_slot`, and rejected with `PaymentExpired` (`0x4153_203B`, decimal 1,095,966,779) otherwise. A `u32` slot covers about 54 years at 400 ms per slot. `DEFAULT_EXPIRY_WINDOW_SLOTS_24` is 150, `EXPIRY_SLOT_NEVER_24` is `u32::MAX`, and `expiry_slot_after_24(current_slot, window)` saturates.

Client R12 adds the field to the wallet statement assembly (`PrepareInput24.expiry_slot`, read from the payment JSON, rejected when missing or above `u32::MAX`). The two CLI wallets take `--expiry-window N` (default 150) and set the field from `getSlot` at the confirmed commitment plus the window. The browser flow sets it from a fresh confirmed slot read at payment time plus `expiry_window` (default 150), so the browser window starts when the payment is prepared and the proving time comes out of it. The first R12 text used the slot of the last balance scan; GATES6.md records why that was replaced. The relayer's `/account-facts` endpoint and the destination-read behaviour of client R11 are not touched; the overlay only adds the expiry lines around the existing statement construction and the relayer's test statements.

## Sizes and rent

Measured with cargo-build-sbf tools v1.57, arch v3, offline, locked, `-j3`, in a capped scope with swap off. The Pool stays at the pinned profile; verifier, registry and upload use variant N. Two builds of the N verifier agree bit for bit.

| Program | V2-PIN-5 bytes | V2-PIN-6 bytes | Change | V2-PIN-6 sha256 (first 8 hex) |
|---|---|---|---|---|
| Pool | 505,272 | 313,088 | -192,184 | `74863c57` |
| Verifier | 1,761,064 | 979,976 | -781,088 | `e164995b` |
| Registry | 182,736 | 179,312 | -3,424 | `0ff3ed91` |
| Upload | 22,152 | 19,512 | -2,640 | `cd59a36c` |
| Total | 2,471,224 | 1,491,888 | -979,336 | |

Full hashes are in [pin18/pin18-elf.tsv](pin18/pin18-elf.tsv). Without variant N (pinned profile for all four) the verifier is 1,023,136 bytes (`d7193f94…`) and registry and upload are unchanged from V2-PIN-5; the removal of the width-8 code accounts for 737,928 verifier bytes and variant N for a further 43,160. The frame-space diagnostics count is 0 for the N verifier, registry and upload, and 28 for the Pool (V2-PIN-5: 28 for the Pool, 34 for the verifier). Build wall time was 18 to 47 s per program with a peak RSS of 0.4 to 0.64 GiB.

Locked SOL is the sum over the four programs of `(bytes + 337) * rate`, where 337 is the ProgramData and program-shell overhead used in ELFSIZE.md.

| Rate (lamports per byte) | V2-PIN-5 | V2-PIN-6 | Saved |
|---|---|---|---|
| 2,575 | 6,366,872,900 (6.3669 SOL) | 3,845,082,700 (3.8451 SOL) | 2,521,790,200 (2.5218 SOL) |
| 1,322 | 3,268,740,184 | 1,974,057,992 | 1,294,682,192 |
| 696 | 1,720,910,112 | 1,039,292,256 | 681,617,856 |

## Compute units (LiteSVM, signed, one transaction)

Measured with the signed LiteSVM matrix at clock slot 150 and the expiry set to slot 300. The cap is 1,299,999 units.

| Payment | Pinned profile verifier | Variant N verifier | Headroom (N) | Transaction bytes |
|---|---|---|---|---|
| SOL transfer, fee 0 | 1,241,685 | 1,246,079 | 53,921 | 1,461 |
| SOL transfer, fee 37 | 1,243,243 | 1,247,056 | 52,944 | 1,527 |
| SOL withdrawal, fee 0 | 1,245,405 | 1,250,535 | 49,465 | 1,527 |
| SOL withdrawal, fee 37 | 1,245,949 | 1,250,253 | 49,747 | 1,560 |
| SPL transfer, fee 0 | 1,244,057 | 1,249,163 | 50,837 | 1,461 |
| SPL transfer, fee 37 | 1,254,048 | 1,258,232 | 41,768 | 1,626 |
| SPL withdrawal, fee 0 | 1,252,764 | 1,256,839 | 43,161 | 1,626 |
| SPL withdrawal, fee 37 | 1,264,581 | 1,268,670 | 31,330 | 1,659 |

Variant N adds 4,089 units at the matrix peak (1,264,581 to 1,268,670), inside the 1,300,000 limit, so it is part of the pin. The worst-case search (`1,500,000` trials per case, 11 cases, all strict) reaches 1,280,107 units on `pool_rol127_wc_max_odd_prefunded` with the N verifier, 19,892 below the cap. The earlier V2-PIN-5 search at the pinned profile reached 1,274,148. The expiry check adds no measurable cost on the accepted path. Each payment is one transaction carrying verification and settlement.

## Signed LiteSVM results

The commands and timings are in the logs under [v2-pin6-evidence](v2-pin6-evidence). The eight-payment matrix (SOL and SPL, transfer and withdrawal, fee 0 and 37) passes 8 of 8 with the N verifier in 37.8 s (peak 65 MB), and the replay of each settled payment leaves state unchanged. For each of the eight payments the matrix also runs three expiry cases on clones of the live state with that payment's own proof: the clock at expiry + 1 is rejected with `PaymentExpired` before any verifier CPI and leaves every protected account unchanged; the clock at exactly the expiry slot is accepted, with the CU recorded; and a request whose expiry differs by one from the proved value is rejected inside the verifier CPI with state unchanged.

The negative suite passes 198 of 198 (176 negative, 22 positive) in 75 s. It is the V2-PIN-5 suite plus: a tampered expiry after proving (rejected by the verifier), a clock past the `u32` range (rejected with `PaymentExpired` before the CPI), a clock equal to a `u32::MAX` expiry (accepted, 1,247,231 units), the four retired Pool instructions (each rejected with `InvalidInstructionData` and no state change), and the three retired verifier routes called directly (each rejected). The V2-PIN-5 negative that flipped a pad byte of the statement now corresponds to the tampered-expiry case. The lifecycle probes (deposit and checkpoint worst cases) run at their V2-PIN-5 values or below (deposit peak 762,756; checkpoint 272,221).

The record fixtures, record negatives, mutants, reference mutants and forged-proof gates for V2-PIN-6 are recorded in [GATES6.md](GATES6.md).

Client R12 builds and its Rust tests run on the build host: `v2-browser-wallet` library tests 51 passed (2 ignored), `relayer_v2` tests 14 passed, and the CLI wallets (`wallet_v2` and the standalone CLI wallet) compile. The browser expiry change is tested in `expiry-v2.test.mjs` and in the browser end-to-end suites (GATES6.md).

## Translation diff (Charon and Aeneas, pinned recipe, proofs not re-run)

The emission uses `pin5/emit_v2_pin5.sh` with the pinned tools (tool hashes checked against `extract/tools.sha256`) and the PIN-6 source trees. All three namespaces extract strictly and the Lean library check reports 0 errors. Source-line comments and doc comments were ignored when comparing declarations.

| Namespace | V2-PIN-5 `Funs.lean` | V2-PIN-6 `Funs.lean` | Declarations (old / new) | Body changed | Removed | Added |
|---|---|---|---|---|---|---|
| `AspisV2` (verifier) | `323ccaad…` | `6449e344…` | 1,760 / 1,762 | 5 | 0 | 2 |
| `AspisV2Prover` | `6dd16b61…` | `16506334…` | 1,474 / 1,474 | 1 | 0 | 0 |
| `AspisV2Pool` | `5b6689ea…` | `3083671b…` | 1,070 / 586 | 18 | 487 | 3 |

Types files: verifier 285 / 286 declarations (3 changed, 1 added), prover 135 / 135 (2 changed), Pool 214 / 116 (9 changed, 99 removed, 1 added). Full lists are in [pin18/pin18-decl-diff.tsv](pin18/pin18-decl-diff.tsv).

Changed declarations that carry meaning:

* Statement (all three namespaces): `PaymentPublic24.encode` writes `expiry_slot` at bytes 312 to 315; `PaymentPublic24.decode` (verifier and Pool) no longer requires the pad to be zero and reads the field; the structures `WithdrawalPublic24` and `PrivateTransferPublic24` gain the field `expiry_slot : U32`; `PaymentPublic24.expiry_slot` (new accessor) and one decode closure are added. The verifier also changes `PairForestCheckpoint24.decode` and its closure only through renumbering of an adjacent closure.
* Verifier routing: `pool_route.admitted` and `r1_pool_adapter.process` no longer admit `[3,10]`, `[3,11]` and `ASQ8`; they remain only for `ASQ2` and `close_checkpoint`.
* Pool dispatch: `processor.dispatch_pool_instruction_v1` loses the four width-8 arms, and 487 declarations reachable only from them (the whole of `pair_forest`, `pair_forest_dispatch`, much of `vault`, `history`, `nullifier`, `deposit_transport`, `payment_relation`, `poseidon2` and related constants) are no longer emitted.
* Pool terminal: `pair_forest_w24.process_pair_forest_terminal_w24` gains the expiry comparison and the `PaymentExpired` error path; `error.PoolV1ProgramError` gains the variant `PaymentExpired`.
* Metadata only (dependency lists or reduction-hint lists, no change of body semantics): 13 further Pool declarations, for example `POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES`, `POOL_V1_ROOT_HISTORY_PAGE_SEED`, `decode_verifier_registry_entry_v2` and `PaymentPublic24.delivery_digest`.

Model-level statement change: `PaymentPublic24` (both variants) carries the additional field `expiry_slot : u32`. The payment relation is unchanged: it does not read the field. The statement bytes, and therefore the transcript, include it; the Pool-side acceptance predicate gains the clause "clock slot at most `expiry_slot`", checked before every effect.

Which existing proofs mention a changed declaration (name-level search of the Lean sources in this repository against the lists above; a file listed here has to be rechecked, a file not listed has no textual reference; no proof was run):

| Proof directory | Files with a reference | Declarations referenced |
|---|---|---|
| `funds11` | `NonVacuity`, `OrderedHistory`, `PoolOpsRef`, `Poseidon24Ref`, `RuntimeLinks` | 17, including `dispatch_pool_instruction_v1`, `process_pair_forest_terminal_w24`, `PaymentPublic24`, `encode`, `decode` |
| `funds12` | `CanonicalOffer`, `CpiContext`, `Step3Discharge` | 6, including `PaymentPublic24`, `process_pair_forest_terminal_w24`, `decode` |
| `compose`, `compose4`, `compose5`, `compose6` | `NonVacuity`; `FinalWrites`, `Step`, `Terminal`, `Writes`; `Header`, `Identity`, `Page`, `Read`; `Codecs`, `Realisability`, `RegistryAuth` | `dispatch_pool_instruction_v1`, `process_pair_forest_terminal_w24`, `PoolV1ProgramError`, `PoolV1PairForestMasterV1`, `decode*` and constants |
| `funds2`, `funds3`, `funds4`, `funds5`, `funds5p`, `funds9`, `funds10` | 30 files in total | `process_pair_forest_terminal_w24`, `PaymentPublic24`, `admitted`, `M31`, and, in `funds3` and `funds5`, 10 removed width-8 declarations |
| `arith`, `wrap`, `wrap2`, `wrap3`, `wrap4`, `xclient`, `clientproof`, `clientproof2` | 2 to 3 files each | mainly `M31`, `encode`, `PaymentPublic24`, `PoolV1ProgramError` |
| verifier and prover refinement and coupling directories (`coupling15`, `refine`, `model5`, `b3model`, `b3couple`, `prover-refine5`, `prover14`, `clientproof10`) | none | none |

The per-file list is [pin18/pin18-proof-refs.txt](pin18/pin18-proof-refs.txt). Two caveats apply to reading it. The search is by declaration name, so a generic name such as `M31` or `decode` also matches files that use a different declaration with that name. And a reference to a removed declaration (`funds3`, `funds5`) means the file needs the old width-8 emission, which the PIN-6 emission no longer contains, so those files stay pinned to V2-PIN-5. For the proofs the release depends on (`funds11`, `funds12`, `compose6`), the declarations that need rechecking are `PaymentPublic24.encode` and `decode`, the two record structures, `process_pair_forest_terminal_w24`, `dispatch_pool_instruction_v1`, `PoolV1ProgramError` and the metadata-only constants; the verifier theorems touch only the statement declarations, `admitted` and `process`.

## Reproduction

Persistent build workspace on the build host: the directory `v2-pin6-20261224` in the build user's offload area on BUILD_HOST (it holds the source trees, outputs, harness, emissions, client trees and logs and is kept). `pin_check18.sh REPO_ROOT [--elf-dir DIR] [--lean-dir DIR]` rebuilds the source trees from the pinned base with the overlay and compares them with the recorded file hashes, checks the evidence gates, and compares ELF and Lean hashes when directories are given; it rejects the V2-PIN-5 ELFs and emissions.

Open items: the proofs listed in the translation diff need rechecking against the new emission; and the proof redo for the changed statement is a separate job.
