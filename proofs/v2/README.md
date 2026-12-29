# Proofs, records and replay for Aspis V2

The `proofs/v2` directory holds the Lean 4 proofs for Aspis V2, the Charon and Aeneas translations of the Rust verifier, pool program, prover, wallet client and R16 key tree, the release pin records tying the proofs to the compiled binaries, the signed LiteSVM, devnet and Edgenet evidence, and the scripts that replay all 3,208 Lean closure modules plus 4 standalone audit modules. A symlink at `docs/v2-128` points here so paths embedded in recorded hashes and receipts continue to resolve.

The current release pin is V2-PIN-8 with client R16, recorded in [V2-PIN-8.md](V2-PIN-8.md) (split nullifier key enabling full viewing keys on top of master format version 5 with stored SPL vault-authority bump). [RELOCATE.md](RELOCATE.md) records how the main repository layout was produced and confirms all 249 repository-backed Lean sources match REPLAY8 byte for byte; [NKMODEL.md](NKMODEL.md) and [CLOSEOUT8.md](CLOSEOUT8.md) document the split-key model and code-level Pool theorems; [REPLAY8.md](REPLAY8.md) records the clean-room 3,212-compilation Lean replay (6,654.53 seconds elapsed, 86 axioms, zero `sorry`); and [DEVNET8.md](DEVNET8.md) records the live Solana devnet deployment including watch-only full-viewing-key browser and CLI runs. For a guided overview of assumptions, theorems and verification steps, start from [TRUST.md](../../TRUST.md), [REVIEWERS.md](../../REVIEWERS.md) and [docs/COVERAGE.md](../../docs/COVERAGE.md).

## Records of the current release

| Subject | Record |
| :--- | :--- |
| V2-PIN-8 programs, split nullifier key, compute units, browser 8T/1T and signed test suites | [V2-PIN-8.md](V2-PIN-8.md), [NKSPLIT.md](NKSPLIT.md), [V2-PIN-7.md](V2-PIN-7.md), [VAULTBUMP.md](VAULTBUMP.md), [CUBUDGET.md](CUBUDGET.md), [ELFSIZE.md](ELFSIZE.md) |
| Split-key model proofs, code-level Pool theorems and clean-room REPLAY8 | [NKMODEL.md](NKMODEL.md), [CLOSEOUT8.md](CLOSEOUT8.md), [REPLAY8.md](REPLAY8.md) |
| Live V2-PIN-8 devnet deployment (including watch-only browser/CLI FVK) and V2-PIN-7 Edgenet deployment | [DEVNET8.md](DEVNET8.md), [EDGENET7.md](EDGENET7.md) |
| Soundness of the two folds and ArkLib BCH+25 Theorem 4.6 proximity proof | [PROOF128.md](PROOF128.md), [BCHLINK.md](BCHLINK.md), [ARKLIB.md](ARKLIB.md) |
| Privacy of the payment proof and unique note salts | [ZK128.md](ZK128.md), [FGRED.md](FGRED.md) |
| Wallet key tree, completeness and real-wallet coupling | [KEYSPROOF.md](KEYSPROOF.md), [COMPLETE.md](COMPLETE.md), [CLIENTPROOF10.md](CLIENTPROOF10.md) |
| Pool custody, note conservation, nullifiers and expiry | [FUNDS12.md](FUNDS12.md), [COMPOSE.md](COMPOSE.md), [UNIFY10.md](UNIFY10.md), [CLOSEOUT7.md](CLOSEOUT7.md), [JOINTWIT.md](JOINTWIT.md) |
| Verifier equivalence | [REFINE8.md](REFINE8.md) |
| Payment speed, parallel proof staging, 900-slot expiry and payment splitting | [FASTPAY.md](FASTPAY.md), [PARUPLOAD.md](PARUPLOAD.md), [WALLET13.md](WALLET13.md), [CLIWALLET.md](CLIWALLET.md) |
| Relayer and withdrawal destination metadata | [RELAYDEST.md](RELAYDEST.md) |
| Headline statement audit and historical base gates | [AUDITFIX.md](AUDITFIX.md), [GATES6.md](GATES6.md), [FUZZ6.md](FUZZ6.md) |
| Two-input spend design note | [TWOIN.md](TWOIN.md) |

## Reproduction

From the repository root, run `bash proofs/v2/pin_check_main.sh .` to verify all 794 Rust-side files against their recorded digests, check all 38 V2-PIN-8 source files and seven untouched PIN-7 pool files, verify the copy schedule, numerical ranks and committed receipts via `pin_check24.sh`, verify the REPLAY8 manifest and confirm all 249 relocated repository-backed Lean sources match REPLAY8 byte for byte; run `python3 -B proofs/v2/replay/build_manifest.py --check` and `python3 -B proofs/v2/replay/check_main.py` to cross-check public `.lean` theorem links and both base and V2-PIN-8 axiom audits ([replay/README.md](replay/README.md)). Running `bash build/programs/build-v2-programs.sh WORKDIR .` rebuilds all four sBPF v3 programs and checks their SHA-256 digests against [pin24/receipts/pin24-elf.tsv](pin24/receipts/pin24-elf.tsv). The full V2-PIN-8 Lean replay driver is `replay/replay_pin8.py`, documented in [REPLAY8.md](REPLAY8.md) and [REVIEWERS.md](../../REVIEWERS.md#replaying-the-lean-proofs), with all recorded logs and audit tables under [replay](replay/).

## Directory contents

The Lean proof packages are organised in `nkmodel`, `nkwallet`, `nkrefine`, `lean436`, `lean`, `refine`, `compose`, `funds10` through `funds12`, `complete`, `clientproof10`, `keysproof`, `fgred`, `expiry6`, `arith`, `bchlink`, `extract6`, `closeout7`, `jointwit` and the supporting directories listed in [replay/SELECTION-PIN8.tsv](replay/SELECTION-PIN8.tsv). Release pin overlays and hash manifests are in `pin18`, `pin20`, `pin21`, `pin22`, `pin23` and `pin24`; signed LiteSVM, wallet, devnet and Edgenet evidence logs are in `pin24/receipts`, `devnet8`, `fastpay`, `vaultbump`, `wallet13-evidence`, `devnet7`, `edgenet7` and `pin7close`; and layout manifests and the REPLAY8 Lean hash map are in `relocate`. Earlier engineering pins and deployment records (including [PIN7CLOSE.md](PIN7CLOSE.md), [DEVNET7.md](DEVNET7.md), [V2-PIN-6.md](V2-PIN-6.md) and [DEVNET6.md](DEVNET6.md)) remain alongside their directories as history.
