# Compute units for V2-PIN-2 verification and settlement

This directory measures the compute units (CU) consumed by an Aspis V2 `ASQ2` transaction across the Pool and the Circle STARK verifier in signed LiteSVM simulation with transaction signature verification enabled and a 256 KiB heap. All eight genesis payments execute verification and pool settlement in one transaction under the strict `1,299,999`-CU limit on the pinned `V2-PIN-2` ELFs (`aspis_pool.so` `af42551c...` and `aspis_r1_cost_probe_program.so` `86bd5702...`, unchanged from `V2-PIN-2.md`). The heaviest payment, `SPL-withdrawal-fee37`, consumes `1,268,041` CU without phase counters (**measured**, leaving `31,958` CU below `1,299,999` CU).

## Phase-by-phase breakdown

To isolate individual Pool stages and verifier phases, `overlay_profile.py` inserts `bincu_mark` static-syscall counters (`sol_log_64_` and `sol_log_compute_units_` with tag `0x42494e43`) into a disposable copy of the reconstructed `V2-PIN-2` source tree. Two adjacent empty markers measure the cost of one marker pair directly at `210` CU in both the Pool and the verifier (**measured**). Running `python3 docs/v2-128/profile/phases.py docs/v2-128/profile/measurements.txt` subtracts consecutive remaining-budget readings and reports both the raw interval and the net value after deducting `210` CU per bracketed Pool or verifier span.

Even with all 39 spans instrumented, every payment stays below `1,299,999` CU (the peak instrumented reading is `1,278,357` CU on `SPL-withdrawal-fee37`, `10,316` CU above the uninstrumented pinned binary). Unbracketed glue between adjacent markers and transaction entry and exit accounts for the difference between the subtotal rows and the transaction total. The table below lists raw / net CU (**measured** on `BUILD_HOST`).

| Phase | SOL-transfer-fee0 | SOL-transfer-fee37 | SOL-withdrawal-fee0 | SOL-withdrawal-fee37 | SPL-transfer-fee0 | SPL-transfer-fee37 | SPL-withdrawal-fee0 | SPL-withdrawal-fee37 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Pool Stage 1: ASQ2 decode, master/ckpt/lane auth, fee/hints | 10,888 / 10,678 | 10,891 / 10,681 | 10,830 / 10,620 | 10,832 / 10,622 | 10,866 / 10,656 | 10,869 / 10,659 | 10,808 / 10,598 | 10,810 / 10,600 |
| Pool Stage 2: layout, carrier, custody plan, B1 marker prep | 8,733 / 8,523 | 11,121 / 10,911 | 11,079 / 10,869 | 13,627 / 13,417 | 8,739 / 8,529 | 17,081 / 16,871 | 16,779 / 16,569 | 24,647 / 24,437 |
| Pool Stage 3a: verifier selection, loader and policy checks | 7,890 / 7,680 | 7,890 / 7,680 | 7,890 / 7,680 | 7,890 / 7,680 | 7,890 / 7,680 | 7,890 / 7,680 | 7,890 / 7,680 | 7,890 / 7,680 |
| Cross-program invocation entry (Pool -> Verifier) | 3,806 / 3,806 | 3,806 / 3,806 | 3,806 / 3,806 | 3,806 / 3,806 | 3,806 / 3,806 | 3,806 / 3,806 | 3,806 / 3,806 | 3,806 / 3,806 |
| Verifier: ASQ24 decode, master/registry/ckpt PDAs | 11,743 / 11,533 | 11,743 / 11,533 | 11,740 / 11,530 | 11,740 / 11,530 | 11,743 / 11,533 | 11,743 / 11,533 | 11,740 / 11,530 | 11,740 / 11,530 |
| Verifier: lane/afterstate decode and statement slices | 9,885 / 9,675 | 9,885 / 9,675 | 9,788 / 9,578 | 9,788 / 9,578 | 9,885 / 9,675 | 9,885 / 9,675 | 9,885 / 9,675 | 9,885 / 9,675 |
| Verifier: `parse_shape_f5` and `canonical_scan_f5` | 17,394 / 17,184 | 17,394 / 17,184 | 17,394 / 17,184 | 17,394 / 17,184 | 17,394 / 17,184 | 17,394 / 17,184 | 17,394 / 17,184 | 17,394 / 17,184 |
| Verifier: public statement serialisation and initial SHA-256 | 1,473 / 1,263 | 1,473 / 1,263 | 1,473 / 1,263 | 1,473 / 1,263 | 1,473 / 1,263 | 1,473 / 1,263 | 1,473 / 1,263 | 1,473 / 1,263 |
| Verifier: semantic transcript rows 0..16 | 9,682 / 9,472 | 9,682 / 9,472 | 9,682 / 9,472 | 9,682 / 9,472 | 9,682 / 9,472 | 9,682 / 9,472 | 9,682 / 9,472 | 9,682 / 9,472 |
| Verifier: semantic rows 17..26 (10 Horner rounds + 30 SHA-256) | 77,665 / 77,455 | 77,664 / 77,454 | 77,671 / 77,461 | 77,665 / 77,455 | 77,667 / 77,457 | 77,665 / 77,455 | 77,667 / 77,457 | 77,666 / 77,456 |
| Verifier: row 27 terminal claims decode (120 F elements) | 8,114 / 7,904 | 8,114 / 7,904 | 8,114 / 7,904 | 8,114 / 7,904 | 8,114 / 7,904 | 8,114 / 7,904 | 8,114 / 7,904 | 8,114 / 7,904 |
| Verifier: terminal setup and `Selectors24` | 2,951 / 2,741 | 2,952 / 2,742 | 2,926 / 2,716 | 2,928 / 2,718 | 2,951 / 2,741 | 2,952 / 2,742 | 2,931 / 2,721 | 2,933 / 2,723 |
| Verifier: Poseidon2 width-24 AIR | 111,550 / 111,340 | 111,547 / 111,337 | 111,534 / 111,324 | 111,540 / 111,330 | 111,574 / 111,364 | 111,539 / 111,329 | 111,547 / 111,337 | 111,558 / 111,348 |
| Verifier: semantic constraint packing | 63,630 / 63,420 | 63,667 / 63,457 | 63,231 / 63,021 | 63,230 / 63,020 | 63,662 / 63,452 | 63,652 / 63,442 | 63,282 / 63,072 | 63,257 / 63,047 |
| Verifier: dual LogUp copy check | 105,138 / 104,928 | 105,175 / 104,965 | 104,977 / 104,767 | 104,972 / 104,762 | 105,162 / 104,952 | 105,169 / 104,959 | 104,981 / 104,771 | 104,991 / 104,781 |
| Verifier: theta Horner, equality product, mu weighting, mask | 12,790 / 12,580 | 12,784 / 12,574 | 12,780 / 12,570 | 12,773 / 12,563 | 12,798 / 12,588 | 12,783 / 12,573 | 12,789 / 12,579 | 12,783 / 12,573 |
| Verifier: simultaneous 3-point OOD sampler | 8,538 / 8,328 | 8,537 / 8,327 | 8,546 / 8,336 | 8,537 / 8,327 | 8,537 / 8,327 | 8,546 / 8,336 | 8,541 / 8,331 | 8,544 / 8,334 |
| Verifier: `G-aff` column coefficients (58 SHA-256) | 17,137 / 16,927 | 17,137 / 16,927 | 17,137 / 16,927 | 17,137 / 16,927 | 17,137 / 16,927 | 17,137 / 16,927 | 17,137 / 16,927 | 17,137 / 16,927 |
| Verifier: opening transcript (`kappa`, `alpha0/1`, `queries`, `rho`) | 6,467 / 6,257 | 6,467 / 6,257 | 6,467 / 6,257 | 6,467 / 6,257 | 6,467 / 6,257 | 6,467 / 6,257 | 6,467 / 6,257 | 6,467 / 6,257 |
| Verifier: commuted `G` claim batching | 47,792 / 47,582 | 47,791 / 47,581 | 47,795 / 47,585 | 47,792 / 47,582 | 47,793 / 47,583 | 47,792 / 47,582 | 47,791 / 47,581 | 47,790 / 47,580 |
| Verifier: query geometry and 5 inverse hint checks | 7,580 / 7,370 | 7,590 / 7,380 | 7,582 / 7,372 | 7,581 / 7,371 | 7,592 / 7,382 | 7,592 / 7,382 | 7,589 / 7,379 | 7,578 / 7,368 |
| Verifier: query batch weights and fold projections | 10,834 / 10,624 | 10,827 / 10,617 | 10,832 / 10,622 | 10,825 / 10,615 | 10,854 / 10,644 | 10,846 / 10,636 | 10,833 / 10,623 | 10,853 / 10,643 |
| Verifier: first-fold aggregation (`joint_base_g`) | 218,155 / 217,945 | 218,158 / 217,948 | 218,156 / 217,946 | 218,156 / 217,946 | 218,157 / 217,947 | 218,152 / 217,942 | 218,156 / 217,946 | 218,155 / 217,945 |
| Verifier: second-fold line sums and cubic | 64,960 / 64,750 | 64,973 / 64,763 | 64,948 / 64,738 | 64,983 / 64,773 | 64,961 / 64,751 | 64,912 / 64,702 | 64,979 / 64,769 | 64,930 / 64,720 |
| Verifier: two `G` relation fold rounds | 10,312 / 10,102 | 10,317 / 10,107 | 10,302 / 10,092 | 10,306 / 10,096 | 10,307 / 10,097 | 10,303 / 10,093 | 10,304 / 10,094 | 10,303 / 10,093 |
| Verifier: final sumcheck 6 rounds | 11,783 / 11,573 | 11,800 / 11,590 | 11,789 / 11,579 | 11,796 / 11,586 | 11,804 / 11,594 | 11,785 / 11,575 | 11,789 / 11,579 | 11,790 / 11,580 |
| Verifier: final equality tables | 16,223 / 16,013 | 16,208 / 15,998 | 16,206 / 15,996 | 16,210 / 16,000 | 16,220 / 16,010 | 16,200 / 15,990 | 16,227 / 16,017 | 16,203 / 15,993 |
| Verifier: final message evaluation | 25,490 / 25,280 | 25,490 / 25,280 | 25,490 / 25,280 | 25,490 / 25,280 | 25,490 / 25,280 | 25,490 / 25,280 | 25,490 / 25,280 | 25,490 / 25,280 |
| Verifier: final opening weights (`PointWeightsF5W24::at_table_g`) | 102,584 / 102,374 | 102,549 / 102,339 | 102,553 / 102,343 | 102,573 / 102,363 | 102,513 / 102,303 | 102,548 / 102,338 | 102,559 / 102,349 | 102,557 / 102,347 |
| Verifier: query weight MLE | 26,110 / 25,900 | 26,102 / 25,892 | 26,105 / 25,895 | 26,104 / 25,894 | 26,106 / 25,896 | 26,107 / 25,897 | 26,119 / 25,909 | 26,096 / 25,886 |
| Verifier: final residual check | 1,156 / 946 | 1,153 / 943 | 1,158 / 948 | 1,154 / 944 | 1,153 / 943 | 1,157 / 947 | 1,155 / 945 | 1,155 / 945 |
| Verifier: binary Merkle trees C1 and C2 (21 leaves each) | 132,585 / 132,375 | 132,061 / 131,851 | 131,878 / 131,668 | 132,384 / 132,174 | 131,393 / 131,183 | 131,640 / 131,430 | 132,972 / 132,762 | 132,583 / 132,373 |
| Verifier: binary Merkle folded tree (21 leaves) | 65,020 / 64,810 | 64,435 / 64,225 | 63,852 / 63,642 | 64,756 / 64,546 | 63,626 / 63,416 | 63,961 / 63,751 | 65,264 / 65,054 | 64,987 / 64,777 |
| Verifier: return data encoding (`encode_result_w24`) | 708 / 498 | 708 / 498 | 708 / 498 | 708 / 498 | 708 / 498 | 708 / 498 | 708 / 498 | 708 / 498 |
| Verifier: Solana `set_return_data_v1` syscall | 322 / 112 | 322 / 112 | 322 / 112 | 322 / 112 | 322 / 112 | 322 / 112 | 322 / 112 | 322 / 112 |
| Cross-program invocation exit (Verifier -> Pool) | 865 / 865 | 865 / 865 | 865 / 865 | 865 / 865 | 865 / 865 | 865 / 865 | 865 / 865 | 865 / 865 |
| Pool Stage 4: `verify_return_data_w24` (binding + seq checks) | 8,183 / 7,973 | 8,184 / 7,974 | 8,038 / 7,828 | 8,040 / 7,830 | 8,183 / 7,973 | 8,184 / 7,974 | 8,135 / 7,925 | 8,137 / 7,927 |
| Pool Stage 5: `settle_custody_w24` (SOL/SPL transfers + deltas) | 289 / 79 | 333 / 123 | 344 / 134 | 387 / 177 | 289 / 79 | 4,197 / 3,987 | 3,904 / 3,694 | 7,812 / 7,602 |
| Pool Stage 6: `write_terminal_state_w24` + `set_return_data` | 996 / 786 | 996 / 786 | 996 / 786 | 996 / 786 | 996 / 786 | 996 / 786 | 996 / 786 | 996 / 786 |
| **Pool subtotal (Stages 1-6)** | 36,979 / 35,719 | 39,415 / 38,155 | 39,177 / 37,917 | 41,772 / 40,512 | 36,963 / 35,703 | 49,217 / 47,957 | 48,512 / 47,252 | 60,292 / 59,032 |
| **Verifier subtotal (instrumented spans)** | 1,205,771 / 1,199,261 | 1,204,705 / 1,198,195 | 1,203,136 / 1,196,626 | 1,204,580 / 1,198,070 | 1,203,245 / 1,196,735 | 1,203,716 / 1,197,206 | 1,205,887 / 1,199,377 | 1,205,124 / 1,198,614 |
| **CPI boundary subtotal** | 4,671 / 4,671 | 4,671 / 4,671 | 4,671 / 4,671 | 4,671 / 4,671 | 4,671 / 4,671 | 4,671 / 4,671 | 4,671 / 4,671 | 4,671 / 4,671 |
| **Total with phase counters (observed)** | 1,254,690 | 1,256,414 | 1,254,543 | 1,258,760 | 1,252,148 | 1,265,765 | 1,267,163 | 1,278,357 |
| **Total without phase counters (pinned V2-PIN-2)** | 1,244,375 | 1,246,099 | 1,244,228 | 1,248,443 | 1,241,833 | 1,255,450 | 1,256,847 | 1,268,041 |
| **Headroom below `1,299,999` (pinned V2-PIN-2)** | +55,624 | +53,900 | +55,771 | +51,556 | +58,166 | +44,549 | +43,152 | +31,958 |

## Reproducing against V2-PIN-2 or V2-PIN-3

The overlay and driver scripts take the target tree and pinned ELF directory through environment variables, so re-running the profile against a future `V2-PIN-3` tree requires changing only `V2_TREE`, `PINNED_ELFS`, and `CACHE_DIR` (if anchor strings change in `V2-PIN-3`, update `overlay_profile.py`).

```bash
V2_TREE=/path/to/reconstructed-v2-tree \
PINNED_ELFS=/path/to/pinned-elfs \
NOOP_ELF=/path/to/spl_noop.so \
SIM_SIGNER=/path/to/sim-keypair \
CACHE_DIR=/path/to/genesis-proof-cache \
WORK_DIR=/path/to/scratch-profile-dir \
DRIVER_BIN=/path/to/v2_profile_driver \
bash docs/v2-128/profile/run_profile.sh
```

The driver `v2_profile_driver.rs` is generated from `docs/v2-128/pin2/v2_pin2_lifecycle_matrix.rs` using `make_driver.py` without editing any pinned source file. All four ELF SHA-256 digests are recorded in [programs.sha256](programs.sha256), and the raw LiteSVM output is stored in [measurements.txt](measurements.txt).

## Notes on limits

All figures above come from LiteSVM 0.16.0 with the Genesis eight-payment proof cache (`baseline.time`: `0.08 s`, `31,600 KiB` peak RSS; `observed.time`: `0.08 s`, `31,624 KiB` peak RSS; zero swaps). They represent fixture measurements rather than a formal worst-case CU bound; for the worst-case Merkle query search (`1,276,068` CU measured, `1,281,939` CU estimated analytical ceiling), see [V2-PIN-2.md](../V2-PIN-2.md). Target not yet established for overall classical security above 128 bits without grinding; the open obligations are listed in [V2-PIN-2.md](../V2-PIN-2.md) and [PARITY.md](../PARITY.md).
