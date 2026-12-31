# Aspis V2 proofs, evidence and replay

`proofs/v2` contains the Lean 4 proofs for Aspis V2, the Charon and Aeneas translations of the Rust programs and wallets, the V2-PIN-9 release pin manifests, the LiteSVM, devnet and post-quantum Edgenet receipts, and the scripts that replay all 3,255 Lean compilations from scratch. A symlink at `docs/v2-128` points here so paths embedded in recorded digests and receipts continue to resolve ([RELOCATE.md](RELOCATE.md)).

For assumptions, headline theorem signatures and verification steps, start with [TRUST.md](../../TRUST.md), [REVIEWERS.md](../../REVIEWERS.md) and [docs/COVERAGE.md](../../docs/COVERAGE.md).

## Current release records (V2-PIN-9, client R17)

| Area | Records |
| :--- | :--- |
| **Release pin, `mod64` reduction and static compute ceiling (1,225,810 CU)** | [V2-PIN-9.md](V2-PIN-9.md), [REDBL.md](REDBL.md), [CUCEIL8.md](CUCEIL8.md), [V2-PIN-8.md](V2-PIN-8.md), [NKSPLIT.md](NKSPLIT.md), [V2-PIN-7.md](V2-PIN-7.md), [VAULTBUMP.md](VAULTBUMP.md), [CUBUDGET.md](CUBUDGET.md), [ELFSIZE.md](ELFSIZE.md) |
| **Clean-room Lean replay (3,255 targets), split-key model and completeness** | [REPLAY9.md](REPLAY9.md), [COMPLETE9.md](COMPLETE9.md), [NKMODEL.md](NKMODEL.md), [CLOSEOUT8.md](CLOSEOUT8.md) |
| **Live devnet, post-quantum Edgenet (ML-DSA-44) and relayer independence** | [NORELAY.md](NORELAY.md), [RUN-A-RELAYER.md](RUN-A-RELAYER.md), [DEVNET9.md](DEVNET9.md), [EDGENET9.md](EDGENET9.md), [EDGENETPQ.md](EDGENETPQ.md), [RELAYFACTS.md](RELAYFACTS.md), [RELAYDEST.md](RELAYDEST.md) |
| **STARK soundness and ArkLib BCH+25 Theorem 4.6 proximity** | [PROOF128.md](PROOF128.md), [BCHLINK.md](BCHLINK.md), [ARKLIB.md](ARKLIB.md) |
| **Wallet privacy, unique note salts and key-tree proofs** | [ZK128.md](ZK128.md), [FGRED.md](FGRED.md), [KEYSPROOF.md](KEYSPROOF.md), [COMPLETE.md](COMPLETE.md), [CLIENTPROOF10.md](CLIENTPROOF10.md) |
| **Pool custody, note conservation, verifier equivalence and witnesses** | [FUNDS12.md](FUNDS12.md), [COMPOSE.md](COMPOSE.md), [UNIFY10.md](UNIFY10.md), [CLOSEOUT7.md](CLOSEOUT7.md), [REFINE8.md](REFINE8.md), [JOINTWIT.md](JOINTWIT.md) |
| **Wallets, parallel proof staging, payment splitting and audits** | [FASTPAY.md](FASTPAY.md), [PARUPLOAD.md](PARUPLOAD.md), [WALLET13.md](WALLET13.md), [CLIWALLET.md](CLIWALLET.md), [AUDITFIX.md](AUDITFIX.md), [GATES6.md](GATES6.md), [FUZZ6.md](FUZZ6.md), [TWOIN.md](TWOIN.md) |

## Verification and replay

Run from the repository root to check all 797 pinned Rust files, the 39 V2-PIN-9 sources, the 16 Client R17 client files, copy schedules, rank certificates, committed receipts, the 292 relocated Lean sources, the 3,251-module manifest and all public theorem links ([replay/README.md](replay/README.md)):

```sh
bash proofs/v2/pin_check_main.sh .
bash proofs/v2/pin_check_r17.sh .
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

Rebuild the four canonical sBPF v3 programs against [pin9/receipts/pin9-elf.tsv](pin9/receipts/pin9-elf.tsv) with `bash build/programs/build-v2-programs.sh WORKDIR .`. Full clean-room Lean replay instructions (`replay/replay_pin9.py`) are in [REVIEWERS.md](../../REVIEWERS.md#replaying-the-lean-proofs) and [REPLAY9.md](REPLAY9.md).

## Layout

Lean packages are in `complete9`, `nkmodel`, `nkwallet`, `nkrefine`, `lean436`, `lean`, `refine`, `compose`, `funds10` to `funds12`, `complete`, `clientproof10`, `keysproof`, `fgred`, `expiry6`, `arith`, `bchlink`, `extract6`, `closeout7`, `jointwit` and supporting folders listed in [replay/SELECTION-PIN9.tsv](replay/SELECTION-PIN9.tsv). Pin overlays and receipts are in `pin9` (with earlier milestones in `pin18` to `pin24`), cluster and benchmark receipts in `devnet9`, `edgenet9`, `edgenetpq`, `relayfacts`, `cuceil8` and `redbl`, and main-branch relocation manifests in `relocate`.
