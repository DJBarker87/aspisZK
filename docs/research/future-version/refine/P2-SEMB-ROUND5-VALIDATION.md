# P2-SEM-B Round 5 focused validation

| Module | Final attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---|---:|---:|
| AspisSemBCopyFoldModel | P2-SEMB-r5-foldmodel2 | 0 | 0:06.67 | 4214436 | 0 |
| AspisSemBEndpointModel | P2-SEMB-r5-endpointmodel2 | 0 | 0:05.48 | 4206496 | 0 |
| AspisSemBEvaluate | P2-SEMB-r5-evaluate1 | 0 | 0:03.44 | 4248488 | 0 |
| AspisSemBEvaluateNative | P2-SEMB-r5-native4 | 0 | 0:26.30 | 4251800 | 0 |
| AspisSemBFinishRow | P2-SEMB-r5-finishrow2 | 0 | 0:05.75 | 4230024 | 0 |
| AspisSemBFiniteScatter | P2-SEMB-r5-finitescatter1 | 0 | 0:04.17 | 4196672 | 0 |
| AspisSemBPatternRegistry | P2-SEMB-r5-patternregistry1 | 0 | 0:06.27 | 4230964 | 0 |
| AspisSemBRangeSum | P2-SEMB-r5-rangesum3 | 0 | 0:04.82 | 4193560 | 0 |
| AspisSemBRound5Audit | P2-SEMB-r5-audit1 | 0 | 0:04.19 | 4243628 | 0 |
| AspisSemBScratchModel | P2-SEMB-r5-scratchmodel2 | 0 | 0:05.64 | 4194176 | 0 |
| AspisSemBTagModel | P2-SEMB-r5-tagmodel2 | 0 | 0:05.58 | 4204548 | 0 |
| AspisSemBTagSum | P2-SEMB-r5-tagsum3 | 0 | 0:05.58 | 4198264 | 0 |
| AspisSemBTensor | P2-SEMB-r5-tensor4 | 0 | 0:04.22 | 4235812 | 0 |
| AspisSemBTensorFinish | P2-SEMB-r5-finish4 | 0 | 0:06.02 | 4196976 | 0 |
| AspisSemBTensorInner | P2-SEMB-r5-inner5 | 0 | 0:10.54 | 4215180 | 0 |
| AspisSemBTensorModel | P2-SEMB-r5-tensormodel1 | 0 | 0:03.85 | 4230316 | 0 |
| AspisSemBTensorOuter | P2-SEMB-r5-outer6 | 0 | 0:08.99 | 4212304 | 0 |
| AspisSemBTensorPatternSum | P2-SEMB-r5-patternsum2 | 0 | 0:05.91 | 4193024 | 0 |
| AspisSemBTensorRange | P2-SEMB-r5-range3 | 0 | 0:04.12 | 4203964 | 0 |
| AspisSemBTensorRegistry | P2-SEMB-r5-registry3 | 0 | 0:10.74 | 4304388 | 0 |
| AspisSemBTensorScatter | P2-SEMB-r5-scatter3 | 0 | 0:08.16 | 4217036 | 0 |
| AspisSemBTensorWeightSum | P2-SEMB-r5-weightsum2 | 0 | 0:02.79 | 4196304 | 0 |

Each attempt used FV_CAP_G=8 fv_slot.sh with a distinct attempt name, timeout 300 seconds and lean -j1 -M7000 -DElab.async=false. COMPILES.json contains the exact argv including LEAN_PATH, source SHA256, launch revision, wall/RSS/swap, cgroup limits/admission/memory events, exit and full compiler stdout/stderr. The named modules were compiled individually in dependency order. All unchanged dependencies were reused by reference; this is not a fresh dependency rebuild or a full release manifest replay.
