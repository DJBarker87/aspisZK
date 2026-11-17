# WALLET-3 G-SIZE

Status: target not yet established.

Fixed rule: every one of the ten individual pairs must be within +10%. No pair is excluded or repeated. WALLET-2’s old failed result remains in ../wallet-2/SIZE.md.

| Spend | Round / order | Wallet s | Direct s | Ratio | +10% | Load at admission |
| --- | --- | ---: | ---: | ---: | --- | ---: |
| transfer | 0/direct-wallet | 41.996131 | 42.603099 | 0.985753 | PASS | 1.83 |
| transfer | 1/wallet-direct | 41.723936 | 41.695042 | 1.000693 | PASS | 1.76 |
| transfer | 2/direct-wallet | 41.320669 | 41.653480 | 0.992010 | PASS | 1.81 |
| transfer | 3/wallet-direct | 41.546653 | 41.316486 | 1.005571 | PASS | 1.57 |
| transfer | 4/direct-wallet | 41.154776 | 41.247317 | 0.997756 | PASS | 1.45 |
| withdrawal | 0/direct-wallet | 41.031482 | 41.122412 | 0.997789 | PASS | 1.35 |
| withdrawal | 1/wallet-direct | 41.010431 | 41.292500 | 0.993169 | PASS | 2.55 |
| withdrawal | 2/direct-wallet | 41.735046 | 41.778540 | 0.998959 | PASS | 2.09 |
| withdrawal | 3/wallet-direct | 41.646344 | 42.475489 | 0.980479 | PASS | 1.84 |
| withdrawal | 4/direct-wallet | 42.072743 | 42.061837 | 1.000259 | PASS | 2.15 |

G-SIZE: PASS on these ten pairs only. Maximum ratio 1.005571. All request/compiled-public hashes equal the corresponding WALLET-2 inputs.

Host: fv_slot release, FV_CAP_G=8, MemoryHigh=MemoryMax=8 GiB, MemorySwapMax=0; four pinned CPUs, Rayon=2. Every admission records uptime, scope reservations and all three other slot locks. The complete snapshots are in size/conditions-*.jsonl. No other heavy scope was admitted before any measured pair.

Memory events: `{"high": "0", "low": "0", "max": "0", "oom": "0", "oom_group_kill": "0", "oom_kill": "0"}`. Peak, RSS, exact command, exit, swaps and wall time are in receipts/WALLET3-size-34/ and ATTEMPTS.md.

The timing-rule checker first rejects a copy with one wallet clock doubled, then evaluates the actual unchanged ten rows. This arithmetic plant is separate from the compiled wallet G-SPEC plants. No aggregate ratio substitutes for a failing individual pair.

All earlier size scopes ran zero calls: 16 failed copied-fast-snapshot startup; 27/32 stopped premeasurement to correct admission queuing. No measured sample was removed. The assigned prover pin is ea976ef67b6; the subsequently published dd3a383a63f8 client pin is outside this measurement.

The conditional prover-free diagnostic was not run: no pair failed. Its ignored release target remains available, without substituting another gate.
