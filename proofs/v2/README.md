# Proofs, records and replay for Aspis V2

This directory holds the Lean 4 proofs of Aspis V2, the Charon and Aeneas translations of its Rust sources, the pin records that tie the proofs to the programs and wallets in the rest of the repository, the signed LiteSVM, devnet and Edgenet evidence, and the scripts that replay the proofs. The directory `docs/v2-128` at the repository root is a link to this one, because many recorded hashes and receipts embed that path.

The program set is recorded in [V2-PIN-6.md](V2-PIN-6.md) and the wallet and service code in [WALLET13.md](WALLET13.md); [RELOCATE.md](RELOCATE.md) describes how the tree was derived from the development branch, and [MAINCAND.md](MAINCAND.md) records the build of this tree and its replay.

## Records of the current release

| Subject | Record |
| :--- | :--- |
| Programs, sizes, compute units, signed test suites | [V2-PIN-6.md](V2-PIN-6.md), [GATES6.md](GATES6.md), [ELFSIZE.md](ELFSIZE.md) |
| Soundness of the two folds | [PROOF128.md](PROOF128.md), [BCHLINK.md](BCHLINK.md), [ARKLIB.md](ARKLIB.md) |
| Privacy of the payment proof | [ZK128.md](ZK128.md), [FGRED.md](FGRED.md) |
| Keys, change salts and the real wallet | [KEYSPROOF.md](KEYSPROOF.md), [COMPLETE.md](COMPLETE.md), [CLIENTPROOF10.md](CLIENTPROOF10.md) |
| Pool: custody, conservation, nullifiers, expiry | [FUNDS12.md](FUNDS12.md), [COMPOSE.md](COMPOSE.md), [UNIFY10.md](UNIFY10.md) |
| Verifier refinement | [REFINE8.md](REFINE8.md) |
| Proof redo at the current pin and the audit of the headline statements | [REDO6.md](REDO6.md), [AUDITFIX.md](AUDITFIX.md) |
| Relayer and withdrawal destinations | [RELAYDEST.md](RELAYDEST.md) |
| Wallets: expiry window and payment splitting | [WALLET13.md](WALLET13.md), [CLIWALLET.md](CLIWALLET.md) |
| Devnet and Edgenet | [DEVNET6.md](DEVNET6.md), [EDGENET6.md](EDGENET6.md) |
| Two-input spends | [TWOIN.md](TWOIN.md) |

## Reproduction

From the repository root, `bash proofs/v2/pin_check_main.sh .` compares the Rust-side files with their recorded hashes, rebuilds the V2-PIN-6 source trees from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, and checks the ELF and translation hashes that are supplied; `bash proofs/v2/pin20/pin_check20.sh .` checks the wallet files of client R13. `bash build/programs/build-v2-programs.sh WORKDIR .` rebuilds the four programs and compares them with [pin18/pin18-elf.tsv](pin18/pin18-elf.tsv). The Lean replay is `release1/replay.sh`, whose inputs and results are described in the [reviewer guide](../../REVIEWERS.md#replaying-the-lean-proofs); the recorded results are in [release1/results-main](release1/results-main/).

## Contents

The Lean projects are in `lean436`, `lean`, `refine`, `compose`, `funds10` to `funds12`, `complete`, `clientproof10`, `keysproof`, `fgred`, `expiry6`, `arith`, `bchlink`, `extract6` and the directories that the replay selection [replay/SELECTION-V2.tsv](replay/SELECTION-V2.tsv) names. The pin scripts and hash lists are in `pin18` and `pin20`, the Rust and program evidence in `v2-pin6-evidence`, `wallet13-evidence`, `devnet6`, `devnet-evidence` and `edgenet6`, and the relocation script and manifests in `relocate`. Earlier pins and the studies that led to V2-PIN-6 stay in their own directories and documents, with the records that link to them.
