# Host jobs

Status: target not yet established.

Every build/runtime job uses this lane’s `fv_slot.sh`, explicit MemoryHigh/MemoryMax and MemorySwapMax=0, with admission state retained. Commands below are the exact argv recorded inside the slot; the outer command is `FV_CAP_G=4` (plants/build/example), `FV_CAP_G=2` (receipt summary), or `FV_CAP_G=8` (validator/prover) `bash W/wallet-5/fv_slot.sh ATTEMPT TIMEOUT COMMAND`. Timeouts: plants/build 1200 s, example 300 s, local 2400 s, summary 120 s. All profiles are optimized release.

| Attempt | Exit | Wall | Peak RSS KiB | Cgroup peak bytes | Swap |
|---|---:|---|---:|---:|---:|
| WALLET5-build-02 | 0 | 1:56.19 | 543200 | 873623552 | 0 |
| WALLET5-example-04 | 0 | 0:02.64 | 245288 | 180613120 | 0 |
| WALLET5-local-03 | 143 | 1:24.78 | 20944 | 2096463872 | 0 |
| WALLET5-local-05 | 1 | 1:00.16 | 1433048 | 1472204800 | 0 |
| WALLET5-local-06 | 143 | 0:55.38 | 1448088 | 1475956736 | 0 |
| WALLET5-local-07 | 143 | 2:19.51 | 21648 | 2610941952 | 0 |
| WALLET5-local-08 | 0 | 27:41.98 | 2401376 | 6077566976 | 0 |
| WALLET5-plants-01 | 0 | 1:39.81 | 539644 | 881471488 | 0 |
| WALLET5-summary-09 | 0 | 0:00.16 | 28688 | 16879616 | 0 |

Peak RSS is the `time -v` receipt, which can undercount background validator descendants on interrupted jobs; cgroup peak covers the whole scope. No memory limit was raised.

## WALLET5-build-02

Source: c812eca913dfe4469337a31bf4d25e23a63576df + wallet-source.sha256.

```text
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-build.sh
```

Limits: memory.high 4294967296, memory.max 4294967296, memory.swap.max 0, pids.max 256.

## WALLET5-example-04

Source: 5deb2bfe467b48ecd3adf0f8c357ac2a96535436; wallet-source-final.sha256.

```text
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-example.sh
```

Limits: memory.high 4294967296, memory.max 4294967296, memory.swap.max 0, pids.max 256.

## WALLET5-local-03

Source: c812eca913dfe4469337a31bf4d25e23a63576df + wallet-source.sha256.

```text
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-local.sh
```

Limits: memory.high 8589934592, memory.max 8589934592, memory.swap.max 0, pids.max 256.

## WALLET5-local-05

Source: 5deb2bfe467b48ecd3adf0f8c357ac2a96535436; wallet-source-final.sha256.

```text
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-local-resume.sh
```

Limits: memory.high 8589934592, memory.max 8589934592, memory.swap.max 0, pids.max 256.

## WALLET5-local-06

Source: 5deb2bfe467b48ecd3adf0f8c357ac2a96535436; wallet-source-final.sha256.

```text
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-local-resume4.sh
```

Limits: memory.high 8589934592, memory.max 8589934592, memory.swap.max 0, pids.max 256.

## WALLET5-local-07

Source: 5deb2bfe467b48ecd3adf0f8c357ac2a96535436; wallet-source-final.sha256.

```text
taskset
--cpu-list
0-3
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-local-affinity.sh
```

Limits: memory.high 8589934592, memory.max 8589934592, memory.swap.max 0, pids.max 256.

## WALLET5-local-08

Source: 5deb2bfe467b48ecd3adf0f8c357ac2a96535436; wallet-source-final.sha256.

```text
taskset
--cpu-list
0-3
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-local-fresh.sh
```

Limits: memory.high 8589934592, memory.max 8589934592, memory.swap.max 0, pids.max 256.

## WALLET5-plants-01

Source: c812eca913dfe4469337a31bf4d25e23a63576df + wallet-source.sha256 + wallet-only mutations in host-plants.sh.

```text
bash
/home/dombarker/project-offloads/future-version-20261111/wallet-5/host-plants.sh
```

Limits: memory.high 4294967296, memory.max 4294967296, memory.swap.max 0, pids.max 256.

## WALLET5-summary-09

Source: 5deb2bfe467b48ecd3adf0f8c357ac2a96535436; wallet-source-final.sha256; summarize.py sha256 599675019915229d6e3da1a8c1426a259bc0f3c4efe96c534d3ef3eaddc92ce1.

```text
/home/dombarker/project-offloads/future-version-20261111/wallet-2/venv/bin/python
/home/dombarker/project-offloads/future-version-20261111/wallet-5/summarize.py
/home/dombarker/project-offloads/future-version-20261111/wallet-5/local-01
/home/dombarker/project-offloads/future-version-20261111/wallet-5/summary
```

Limits: memory.high 2147483648, memory.max 2147483648, memory.swap.max 0, pids.max 256.

See EXECUTION-NOTES.md for the startup failures and exact source qualifications. Read-only source/receipt/host inspections and file transfers did not execute or repeat a build, gate, timing, suite, replay or transaction. No formal job or axiom audit ran.
