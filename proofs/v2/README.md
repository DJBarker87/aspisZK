# Proofs, records and replay for Aspis V2

The `proofs/v2` directory holds the Lean 4 proofs for Aspis V2, the Charon and Aeneas translations of the Rust verifier, pool program, prover and wallet client, the release pin records tying the proofs to the compiled binaries, the signed LiteSVM, devnet and Edgenet evidence, and the scripts that replay all 2,829 Lean closure modules. A symlink at `docs/v2-128` points here so paths embedded in recorded hashes and receipts continue to resolve.

The pinned program set is recorded in [V2-PIN-7.md](V2-PIN-7.md) (master format version 5 with stored SPL vault-authority bump) and the wallet and service code in [WALLET13.md](WALLET13.md). [RELOCATE.md](RELOCATE.md) records how the main repository layout was produced, [CLOSEOUT7.md](CLOSEOUT7.md) documents the single-submission and general Pool theorems, and [PIN7CLOSE.md](PIN7CLOSE.md) records the clean 2,829-module PIN-7 Lean replay (5,683.94 seconds, 86 axioms, zero `sorry`). For a guided overview of assumptions, theorems and verification steps, start from [TRUST.md](../../TRUST.md), [REVIEWERS.md](../../REVIEWERS.md) and [docs/COVERAGE.md](../../docs/COVERAGE.md).

## Records of the current release

| Subject | Record |
| :--- | :--- |
| Programs, sizes, compute units and signed test suites | [V2-PIN-7.md](V2-PIN-7.md), [VAULTBUMP.md](VAULTBUMP.md), [CUBUDGET.md](CUBUDGET.md), [ELFSIZE.md](ELFSIZE.md) |
| Single-submission and general Pool theorems, PIN-7 replay | [CLOSEOUT7.md](CLOSEOUT7.md), [PIN7CLOSE.md](PIN7CLOSE.md), [JOINTWIT.md](JOINTWIT.md) |
| Soundness of the two folds and ArkLib proximity proof | [PROOF128.md](PROOF128.md), [BCHLINK.md](BCHLINK.md), [ARKLIB.md](ARKLIB.md) |
| Privacy of the payment proof and unique note salts | [ZK128.md](ZK128.md), [FGRED.md](FGRED.md) |
| Wallet key tree, completeness and real-wallet coupling | [KEYSPROOF.md](KEYSPROOF.md), [COMPLETE.md](COMPLETE.md), [CLIENTPROOF10.md](CLIENTPROOF10.md) |
| Pool custody, note conservation, nullifiers and expiry | [FUNDS12.md](FUNDS12.md), [COMPOSE.md](COMPOSE.md), [UNIFY10.md](UNIFY10.md) |
| Verifier equivalence | [REFINE8.md](REFINE8.md) |
| Headline statement audit and historical PIN-6 gates | [AUDITFIX.md](AUDITFIX.md), [GATES6.md](GATES6.md), [FUZZ6.md](FUZZ6.md) |
| Relayer and withdrawal destination metadata | [RELAYDEST.md](RELAYDEST.md) |
| Wallets, 900-slot expiry window and payment splitting | [WALLET13.md](WALLET13.md), [CLIWALLET.md](CLIWALLET.md) |
| Devnet and Edgenet deployments (V2-PIN-7) | [DEVNET7.md](DEVNET7.md), [EDGENET7.md](EDGENET7.md) |
| Two-input spend design note | [TWOIN.md](TWOIN.md) |

## Reproduction

From the repository root, run `bash proofs/v2/pin_check_main.sh .` to verify every Rust-side file against its recorded digest and check the V2-PIN-7 sources, signed matrices, FUZZ6 rerun and focused Lean receipts; run `bash proofs/v2/pin20/pin_check20.sh .` and `bash proofs/v2/pin_check21.sh .` to verify all client R13 wallet files and the PIN-7 client delta; and run `python3 -B proofs/v2/replay/check_main.py` to cross-check public `.lean` theorem links and base replay receipts ([replay/README.md](replay/README.md)). Running `bash build/programs/build-v2-programs.sh WORKDIR .` rebuilds all four sBPF v3 programs and checks their SHA-256 digests against [pin21/pin21-elf.tsv](pin21/pin21-elf.tsv). The full PIN-7 Lean replay driver is `pin7close/replay.py`, documented in [PIN7CLOSE.md](PIN7CLOSE.md) and [REVIEWERS.md](../../REVIEWERS.md#replaying-the-lean-proofs), with all recorded logs and audit tables in [pin7close/clean](pin7close/clean/).

## Directory contents

The Lean proof packages are organised in `lean436`, `lean`, `refine`, `compose`, `funds10` through `funds12`, `complete`, `clientproof10`, `keysproof`, `fgred`, `expiry6`, `arith`, `bchlink`, `extract6`, `closeout7`, `jointwit` and the supporting directories listed in [replay/SELECTION-V2.tsv](replay/SELECTION-V2.tsv). Release pin overlays and hash manifests are in `pin18`, `pin20` and `pin21`; signed LiteSVM, wallet, devnet and Edgenet evidence logs are in `vaultbump`, `wallet13-evidence`, `devnet7`, `edgenet7`, `devnet-evidence` and `pin7close`; and layout manifests are in `relocate`. Earlier engineering pins and deployment records (such as [V2-PIN-6.md](V2-PIN-6.md), [DEVNET6.md](DEVNET6.md) and [EDGENET6.md](EDGENET6.md)) remain alongside their directories as history.
