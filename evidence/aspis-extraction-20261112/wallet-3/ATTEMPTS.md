# Host attempts

Status: target not yet established.

All commands, caps, admission snapshots, output, timing, RSS, cgroup peak and swap evidence remain in receipts/. No Lean result; #print axioms is not applicable. Development snapshots are explicitly distinguished from final production evidence.

| Attempt | Exit | Wall | Peak RSS KiB | Cgroup peak bytes | Swaps | Source |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| WALLET3-audits-24 | 0 | 0:00.75 | 44352 | 28622848 | 0 | HPKE PASS; stale export root result INVALID |
| WALLET3-build-03 | 0 | 0:03.67 | 244020 | 246534144 | 0 | uncommitted local04 driver; superseded |
| WALLET3-build-07 | 0 | 0:03.98 | 239856 | 223858688 | 0 | intermediate driver; superseded |
| WALLET3-build-12 | 0 | 0:10.94 | 276684 | 238321664 | 0 | 00ab2d39884; final production-library unit run |
| WALLET3-build-paired-15 | 0 | 0:02.68 | 234992 | 138915840 | 0 | 5249c0047d1; paired-code.sha256 (superseded driver) |
| WALLET3-build-queued-33 | 0 | 0:01.47 | 236004 | 142417920 | 0 | 185b71046f5 final paired.rs; paired-code.sha256 |
| WALLET3-build-reserved-31 | 0 | 0:02.40 | 236408 | 142110720 | 0 | final paired.rs; paired-code.sha256 |
| WALLET3-build-resume-20 | 101 | 0:01.43 | 238156 | 127750144 | 0 | driver compilation failed on scoped verifier variable |
| WALLET3-build-resume-22 | 0 | 0:02.38 | 248752 | 161980416 | 0 | 88686f8d57c; resume-code.sha256 |
| WALLET3-check-01 | 101 | 1:20.78 | 541156 | 1035935744 | 0 | uncommitted development snapshot; compile failed; not release evidence |
| WALLET3-export-25 | 0 | 0:01.25 | 32148 | 28491776 | 0 | corrected WALLET-3 export root; see route plant26 |
| WALLET3-export-plant-26 | 0 | 0:01.57 | 32384 | 25460736 | 0 | export-route-plant.json hashes; stale root rejected before write |
| WALLET3-final-build-09 | 0 | 0:09.88 | 277600 | 218554368 | 0 | d5dfae80bbd library/driver snapshot |
| WALLET3-focused-05 | 0 | 0:01.90 | 272664 | 171118592 | 0 | session refactor; focused only |
| WALLET3-loaded-17 | 0 | 0:00.17 | 36256 | 22855680 | 0 | WALLET-2 audit_loaded.py; exact loaded ELF hashes + tag plant |
| WALLET3-local-04 | 101 | 9:10.66 | 2291076 | 4169805824 | 0 | pre-rollover-flag client; signed unsent failure retained |
| WALLET3-local-10 | 101 | 10:27.43 | 2311380 | 4676038656 | 0 | 00ab2d39884 local driver; stopped before funding on allowance |
| WALLET3-plants-06 | 1 | 1:33.83 | 544144 | 884580352 | 0 | per-mutation hashes in plants-06/results.json; weak fixture refused |
| WALLET3-plants-08 | 0 | 4:17.47 | 475864 | 663703552 | 0 | per-mutation hashes in plants-08/results.json |
| WALLET3-plants-13 | 0 | 6:32.34 | 474732 | 663171072 | 0 | 00ab2d39884 production body; per-mutation hashes in plants-13 |
| WALLET3-refunds-30 | 0 | 0:02.11 | 32384 | 20705280 | 0 | public finalized receipt summary; no RPC or cleanup |
| WALLET3-resume-23 | 0 | 5:14.57 | 2207988 | 3362643968 | 0 | 88686f8d57c local driver; final same-pool spend path |
| WALLET3-rollover-11 | 0 | 0:07.75 | 1564028 | 1644154880 | 0 | unchanged AS8D + heap diagnostic; no proof |
| WALLET3-size-16 | 1 | 1:00.15 | 310904 | 578527232 | 0 | startup failed, zero proof calls; portable archive correction |
| WALLET3-size-27 | 143 | 6:41.95 | 1863820 | 2190647296 | 0 | zero calls; premeasurement-stop-27.json; admission reservation correction |
| WALLET3-size-32 | 143 | 5:11.90 | 1793668 | 2180481024 | 0 | zero calls; premeasurement-stop-32.json; kernel-queue correction |
| WALLET3-size-34 | 0 | 14:10.58 | 2235612 | 3623559168 | 0 | first measured run; 185b71046f5, identical WALLET-2 inputs |
| WALLET3-source-audit-35 | 0 | 0:00.05 | 3696 | 10797056 | 0 | 457 assigned-pin source hashes; PINNED-INPUTS.sha256 |
| WALLET3-source-plant-36 | 0 | 0:00.03 | 16192 | 8515584 | 0 | focused copied-source hash mutation FIRE/PASS; source-hash-plant.json |
| WALLET3-stage-14 | 0 | 0:01.69 | 11440 | 2811961344 | 0 | read-only WALLET-2 complete device/validator copy |
| WALLET3-test-02 | 0 | 0:02.37 | 270948 | 215453696 | 0 | uncommitted development snapshot; superseded focused development |
| WALLET3-transfer-plant-18 | 0 | 1:17.39 | 471272 | 644997120 | 0 | 88686f8d57c test-only transfer expansion; plants-18 hashes |

32 of 80 receipt directories recorded. Missing exit means still running, never PASS. Failed/aborted attempts are retained.
