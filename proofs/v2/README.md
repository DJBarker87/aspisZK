# Proofs, records and replay for Aspis V2

This directory holds the Lean 4 proofs of Aspis V2, the Charon and Aeneas translations of its Rust sources, the pin records that tie the proofs to the programs and wallets in the rest of the repository, the signed LiteSVM, devnet and Edgenet evidence, and the scripts that replay the proofs. The directory `docs/v2-128` at the repository root is a link to this one, because many recorded hashes and receipts embed that path.

The [program record](V2-PIN-7.md) covers master version 5 and the [R13 wallets](WALLET13.md). The [formal replay](PIN7CLOSE.md) includes the [Pool theorems](CLOSEOUT7.md).

## Records of the current release

| Subject | Record |
| :--- | :--- |
| Programs, sizes, compute units and signed tests | [V2-PIN-7.md](V2-PIN-7.md) |
| Soundness of the two folds | [PROOF128.md](PROOF128.md), [BCHLINK.md](BCHLINK.md), [ARKLIB.md](ARKLIB.md) |
| Privacy of the payment proof | [ZK128.md](ZK128.md), [FGRED.md](FGRED.md) |
| Keys, change salts and the real wallet | [KEYSPROOF.md](KEYSPROOF.md), [COMPLETE.md](COMPLETE.md), [CLIENTPROOF10.md](CLIENTPROOF10.md) |
| Pool: custody, conservation, nullifiers, expiry | [FUNDS12.md](FUNDS12.md), [COMPOSE.md](COMPOSE.md), [UNIFY10.md](UNIFY10.md) |
| Verifier refinement | [REFINE8.md](REFINE8.md) |
| Lean replay and axiom comparison | [PIN7CLOSE.md](PIN7CLOSE.md) |
| Relayer and withdrawal destinations | [RELAYDEST.md](RELAYDEST.md) |
| Wallets: expiry window and payment splitting | [WALLET13.md](WALLET13.md), [CLIWALLET.md](CLIWALLET.md) |
| PIN-6 devnet and Edgenet | [DEVNET6.md](DEVNET6.md), [EDGENET6.md](EDGENET6.md) |
| Two-input spends | [TWOIN.md](TWOIN.md) |

## Reproduction

Run `bash proofs/v2/pin20/pin_check20.sh .` from the repository root. For the Lean checks see [PIN7CLOSE.md](PIN7CLOSE.md).

## Contents

The Lean projects are in `lean436`, `lean`, `refine`, `compose`, `funds10` to `funds12`, `complete`, `clientproof10`, `keysproof`, `fgred`, `expiry6`, `arith`, `bchlink`, `extract6` and the directories that the replay selection [replay/SELECTION-V2.tsv](replay/SELECTION-V2.tsv) names. The pin scripts and hash lists are in `pin18` and `pin20`, the Rust and program evidence in `v2-pin6-evidence`, `wallet13-evidence`, `devnet6`, `devnet-evidence` and `edgenet6`, and the relocation script and manifests in `relocate`. Earlier pins and the studies that led to V2-PIN-6 stay in their own directories and documents, with the records that link to them.
