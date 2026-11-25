# DEVNET-A2 attempts

Status: target not yet established.

All commands and raw resource records are in `receipts/<attempt>/`. All build-host jobs use `fv_slot.sh`, explicit MemoryHigh/MemoryMax and MemorySwapMax=0. No cap was raised.

| Attempt | Exit | Wall | Peak RSS KiB | Cgroup peak bytes | Swap | Result |
|---|---:|---|---:|---:|---:|---|
| DEVNETA2-adapter-01 | 0 | 0:00.14 | 33264 | 19288064 | 0 | planted simulation failure and wrong ELF hash checks |
| DEVNETA2-adapter-02 | 0 | 0:00.16 | 32560 | 16822272 | 0 | final baseline adapter checks |
| DEVNETA2-adapter-03 | 0 | 0:00.11 | 32560 | 16617472 | 0 | added non-HTTP URL redaction check |
| DEVNETA2-audit-01 | 1 | 0:25.11 | 31680 | 17326080 | 0 | sidecar stopped when local-04 failed |
| DEVNETA2-audit-02 | 1 | 0:07.17 | 31504 | 16748544 | 0 | sidecar stopped when local-05 failed |
| DEVNETA2-audit-03 | 1 | 15:34.41 | 32384 | 17264640 | 0 | sidecar missed validator shutdown window |
| DEVNETA2-audit-04 | 0 | 0:09.43 | 1556592 | 1750343680 | 0 | retained ledger restored; key-address final inventory captured |
| DEVNETA2-audit-05 | 0 | 0:06.67 | 1556916 | 1598447616 | 0 | expanded read-only inventory including old proof and lookup PDAs |
| DEVNETA2-build-01 | 101 | 0:00.02 | 26812 | 12365824 | 0 | missing docs/z4 path dependency; no compilation |
| DEVNETA2-build-02 | 101 | 0:00.02 | 26636 | 11227136 | 0 | missing refine path dependencies; no compilation |
| DEVNETA2-build-03 | 101 | 0:00.03 | 31900 | 15609856 | 0 | missing c3 path dependencies; no compilation |
| DEVNETA2-build-04 | 0 | 1:29.65 | 540944 | 889290752 | 0 | optimized runner compilation |
| DEVNETA2-build-05 | 0 | 0:02.37 | 237380 | 192634880 | 0 | separate old-verifier fixture |
| DEVNETA2-build-06 | 0 | 0:05.16 | 234912 | 256454656 | 0 | refresh blockhash per sequential upload transaction |
| DEVNETA2-build-07 | 0 | 0:02.37 | 242360 | 158130176 | 0 | minimal old-pool provisioning control |
| DEVNETA2-build-08 | 0 | 0:04.85 | 228416 | 237981696 | 0 | remove unused local modes; derive plan accounts |
| DEVNETA2-build-09 | 0 | 0:06.98 | 230468 | 247885824 | 0 | final Rust runner with final inventory |
| DEVNETA2-features-01 | 0 | 0:00.15 | 59084 | 42684416 | 0 | resolved prover feature tree recorded |
| DEVNETA2-local-01 | 1 | 0:11.16 | 1558088 | 1641250816 | 0 | old fixture expected new verifier hash; schedule simulation rejected |
| DEVNETA2-local-02 | 1 | 0:27.02 | 1608504 | 1713704960 | 0 | old keeper rollover simulation exhausted transaction budget |
| DEVNETA2-local-03 | 1 | 4:56.03 | 2112108 | 2885693440 | 0 | valid old spend simulated; legacy ExtendProgram rejected |
| DEVNETA2-local-04 | 1 | 3:23.96 | 2178060 | 2577395712 | 0 | checked extend, Pool upgrade, verifier deploy/finalize; old rejection expectation failed |
| DEVNETA2-local-05 | 1 | 0:06.38 | 1218124 | 1286021120 | 0 | read-back before finalized verifier deployment slot; no new-pool transaction |
| DEVNETA2-local-06 | 0 | 15:34.21 | 2403904 | 5243994112 | 0 | wait for finalized slot; old spend still accepted; independent new-pool E2E passed |
| DEVNETA2-plan-01 | 0 | 0:00.26 | 3696 | 20361216 | 0 | endpoint variable unset; offline plan passed |
| DEVNETA2-summary-01 | 0 | 0:00.06 | 21760 | 15392768 | 0 | planted missing checkpoint fires; complete new-pool records pass |

Pinned ELF/source inputs are in `INPUTS.json`. The E2E Rust source is the source at `2861801587f` (unchanged from the build-09 inputs); its Python adapter was loaded at that revision. The final adapter adds only broader URL redaction, checked by adapter-03. `final-inputs.sha256` is the earlier E2E input snapshot, not the hash of that subsequent logging-only change.

The first three builds failed during Cargo path resolution; later focused builds reflect source changes and did not repeat a completed full regression. Early in-progress wallet overlays were not individually hashed before replacement; their failed results are retained as diagnostics, not coherent release evidence. The final source/binary hashes and the exact pinned ELF hashes are recorded. No Lean target ran; `#print axioms` is not applicable.

No chain transaction was repeated for the read-only inventory captures. All test keys, notes, anchors and ledgers remain under W/devnet-a2.
