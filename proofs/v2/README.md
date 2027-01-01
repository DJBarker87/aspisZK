# Aspis V2 proofs, evidence and replay

This directory contains the Lean 4 formal proofs for Aspis, the Charon and Aeneas translations of the Rust programs and wallets, the repository source manifests and receipts, and the clean-room replay scripts. A symlink at `docs/v2-128` points here so paths embedded in recorded digests and receipts continue to resolve ([RELOCATE.md](RELOCATE.md)).

For the 1 January 2027 release, the 339,864-byte Pool (`d438bf3c…`) and 732,504-byte Verifier (`cab01319…`) consolidate onto the published [`solmath-fields`](https://crates.io/crates/solmath-fields) 0.1.0 crate. Combining crate arithmetic with sBPF v3 `mod64` folding reductions and upgrade-authority `AS2L` deposit limits lowers the unconditional analytical static ceiling to **1,089,383 CU** (poset sort; **1,090,247 CU** naive sort), the 28-case LiteSVM adversarial peak to **1,059,361 CU**, the live devnet peak to **1,038,930 CU** (browser deposit **240,980 CU**), and the live post-quantum Edgenet ML-DSA-44 peak to **1,036,813 CU** (browser deposit **242,285 CU**). The full clean-room Lean 4 replay at revision `1663b9bd2f84ee8b6103b521e5aed6b14026e2c0` compiled all **3,277** dependency-closure modules and **5** standalone `#print axioms` check modules (**3,282** compilations, 0 swaps, 7,188,800 KiB peak RSS), confirming the unchanged 86-name `#print axioms` baseline across all 283 checked declarations. Start with [TRUST.md](../../TRUST.md), [Checking Aspis](../../REVIEWERS.md) and [docs/COVERAGE.md](../../docs/COVERAGE.md) for current release hashes, assumptions and theorem coverage.

## Proof packages and milestone records

| Area | Records |
| :--- | :--- |
| **Split-key model, completeness and end-to-end pool theorems** | [COMPLETE9.md](COMPLETE9.md), [NKMODEL.md](NKMODEL.md), [CLOSEOUT8.md](CLOSEOUT8.md), [NKSPLIT.md](NKSPLIT.md) |
| **STARK soundness and ArkLib BCH+25 Theorem 4.6 proximity** | [PROOF128.md](PROOF128.md), [BCHLINK.md](BCHLINK.md), [ARKLIB.md](ARKLIB.md) |
| **Wallet privacy, unique note salts and key-tree proofs** | [ZK128.md](ZK128.md), [FGRED.md](FGRED.md), [KEYSPROOF.md](KEYSPROOF.md), [COMPLETE.md](COMPLETE.md), [CLIENTPROOF10.md](CLIENTPROOF10.md) |
| **Pool custody, note conservation, verifier equivalence and witnesses** | [FUNDS12.md](FUNDS12.md), [COMPOSE.md](COMPOSE.md), [UNIFY10.md](UNIFY10.md), [CLOSEOUT7.md](CLOSEOUT7.md), [REFINE8.md](REFINE8.md), [JOINTWIT.md](JOINTWIT.md), [VAULTBUMP.md](VAULTBUMP.md) |
| **Relayer independence, Kora gateways and post-quantum Edgenet** | [NORELAY.md](NORELAY.md), [RUN-A-RELAYER.md](RUN-A-RELAYER.md), [EDGENETPQ.md](EDGENETPQ.md), [RELAYFACTS.md](RELAYFACTS.md), [RELAYDEST.md](RELAYDEST.md) |
| **December 2026 baseline replay, compute and cluster milestones** | [REPLAY9.md](REPLAY9.md), [DEVNET9.md](DEVNET9.md), [EDGENET9.md](EDGENET9.md), [REDBL.md](REDBL.md), [static ceiling model](CUCEIL8.md), [CUBUDGET.md](CUBUDGET.md), [ELFSIZE.md](ELFSIZE.md), [FASTPAY.md](FASTPAY.md), [PARUPLOAD.md](PARUPLOAD.md), [WALLET13.md](WALLET13.md), [CLIWALLET.md](CLIWALLET.md), [GATES6.md](GATES6.md), [FUZZ6.md](FUZZ6.md), [TWOIN.md](TWOIN.md) |

## Verification and replay

Run from the repository root to verify the committed repository source manifests, copy schedules, rank certificates, wallet endpoint policies, browser JavaScript unit suites and public `.lean` theorem links ([replay/README.md](replay/README.md)):

```sh
bash proofs/v2/pin_check_main.sh .
bash proofs/v2/pin_check_r19.sh .
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

Clean-room Lean 4 replay details and binary digests for the 1 January 2027 release are documented in [Checking Aspis](../../REVIEWERS.md#replaying-the-lean-proofs).

## Layout

Subdirectories under this folder hold the Lean 4 packages for reachable-state completeness (`complete9`), the split-key game (`nkmodel`) and code refinement (`nkrefine`). Wallet masking and prover proofs live in `nkwallet` and STARK proximity in `bchlink`. Pool custody and composition live in `compose` and `funds10` through `funds12`. Key-tree, unique-salt and slot-expiry proofs live in `keysproof`, `fgred` and `expiry6`. Joint witnesses live in `jointwit`, and all packages are indexed under [replay/](replay/README.md). Main-branch relocation manifests live in `relocate`, Kora gateway scripts and templates live beside `RUN-A-RELAYER.md`, and December 2026 milestone receipts remain in their dated folders as historical records.
