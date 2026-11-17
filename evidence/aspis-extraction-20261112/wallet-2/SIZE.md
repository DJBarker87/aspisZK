# WALLET-2 paired timing results

Status: target not yet established.

G-SIZE fails the individual-pair +10% reading. No pair was discarded.
All 20 prescribed calls ran in release on the same admitted fv_slot host
scope, with fresh OS randomness and one per-device ledger. Inputs are
identical semantic request/witness/compiled snapshot within each pair;
nonce/entropy draws deliberately differ. No funding/broadcast occurred.
Compilation and input acquisition are outside both clocks. Wallet time
includes wrapper checks, key generation and durable retention; direct
time surrounds the unchanged OS publication entry. CPU tick deltas and
attempt counts remain in public/size-result.json (CLK_TCK recorded).

| Spend | Round/order | Wallet seconds | Direct seconds | Wallet/direct | +10% |
| --- | --- | ---: | ---: | ---: | --- |
| transfer | 0/direct-wallet | 57.170929 | 61.548325 | 0.928879 | PASS |
| transfer | 1/wallet-direct | 62.413880 | 66.028998 | 0.945250 | PASS |
| transfer | 2/direct-wallet | 72.310727 | 61.252103 | 1.180543 | FAIL |
| transfer | 3/wallet-direct | 66.880243 | 59.983613 | 1.114975 | FAIL |
| transfer | 4/direct-wallet | 77.722726 | 94.117721 | 0.825803 | PASS |
| withdrawal | 0/direct-wallet | 54.159903 | 55.577558 | 0.974492 | PASS |
| withdrawal | 1/wallet-direct | 68.041153 | 59.457212 | 1.144372 | FAIL |
| withdrawal | 2/direct-wallet | 48.029010 | 50.174096 | 0.957247 | PASS |
| withdrawal | 3/wallet-direct | 47.838758 | 47.634360 | 1.004291 | PASS |
| withdrawal | 4/direct-wallet | 48.361999 | 48.082791 | 1.005807 | PASS |

| Spend | Wallet total seconds | Direct total seconds | Aggregate ratio | Every pair passes |
| --- | ---: | ---: | ---: | --- |
| transfer | 336.498506 | 342.930760 | 0.981243 | False |
| withdrawal | 266.430822 | 260.926017 | 1.021097 | False |

An aggregate diagnostic is not a universal/per-call bound and cannot erase
individual failures. The original pilot measurements below are retained,
rounded to the precision actually preserved in their stdout records:

| Attempt/spend | Wallet seconds | Direct seconds | Ratio |
| --- | ---: | ---: | ---: |
| 27/transfer | 48.193 | 53.685 | 0.897700 |
| 29/transfer | 55.621 | 49.659 | 1.120059 |
| 31/transfer | 50.423 | 51.263 | 0.983614 |
| 33/transfer | 50.385 | 50.183 | 1.004025 |
| 33/withdrawal | 48.718 | 45.407 | 1.072918 |

The 29 transfer pilot also fails (+12.0%). All pilot calls reserved one
attempt, checked on device. The prespecified extra run addressed this
identified timing variability; it did not authorize changing the gate.
Request/compiled-public hashes are in each row; private witnesses were
not exported. Retained already-spent notes served only as offline timing
witnesses with reconstructed historical membership and an empty local
spent list. No timed proof was submitted or represented as a new spend.
No source change or further unchanged timing replay is proposed here.
