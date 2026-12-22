# Aspis V2-PIN-5R3 wallet retries and durable reservations

I changed how the browser and command line wallets obtain and reserve prover seeds. In both wallets I draw one master per proof request, and in the browser I can now reserve a fresh pair after filling the 65,536 entries in the previous file. I kept the proof format, explicit occupancy bit, D1 check and both on-chain programs from [V2-PIN-5](V2-PIN-5.md).

## Retry schedule

The [client overlay](pin8/overlay.py) preserves the translated prefix of the [R2 prover source](../../crates/aspis-r1-cost-probe/src/f5w24_prover.rs#L1836) byte for byte. I copied the complete master driver from that prefix into a [wallet module](pin8/client.rs) where the attempt function first reserves the statement digest and the derived seed. This lets the wallet reserve only the attempts it reaches without changing a translated function. The driver uses the 32-byte master for attempt zero. For indices 1 through 7 it hashes the concatenation of the ASCII string `UNPROVED:V2:F5W24:RETRY`, the master and the single index byte. Only `Rejected` permits another attempt. Eight rejections give `AttemptsExhausted`.

The CLI and single-threaded browser use the original attempt function after reservation. For parallel proving I use the existing [commitment sessions](wallet/prover_session_patch.rs) with the same derived seed. The coordinator distributes subtrees for the first, second and folded commitments, then resumes the same Rust call. It holds the reservation callback for the duration of the driver call and rejects a second call on the same thread. The helpers have no retry loop. I initialise their generation counters to zero so a helper which resumes after the first notification still sees the first job.

## Durability

Under the browser's existing Web Lock I read the legacy journal and `nonces.bin` and check every new reservation against both and the growing [append log](pin8/nonce.js). I leave the old records in place. Each 80-byte record in `nonces.v2.bin` contains the statement digest, seed, eight-byte little-endian record number within this file and the first eight bytes of the SHA-256 checksum of those 72 bytes. Opening the store requires a linear scan and memory proportional to the number of reservations.

I flush a complete record to `nonces.pending` before appending it, flush the append, then truncate and flush the pending file before returning success. On reopening I complete a pending append at its recorded offset or recognise an identical completed append. A short intent precedes any authorised append. A torn final record can be repaired from a valid intent. On conflicting valid records or unexplained damage I refuse to prove. After a write error the caller must reopen the store. These guarantees assume exclusive access, persistence of flushed data and retention of the files. A storage quota, an I/O error or a duplicate can still prevent proving. There is no configured maximum record count. The [CLI](wallet/src/bin/wallet_v2.rs#L196) retains its existing locked, append-only ASNS file and synchronises each append before proving.

In the [file-handle tests](pin8/nonces.test.mjs) I passed 65,536 entries in the new log, reopened it and checked duplicate refusal. I also opened a full legacy file, interrupted the first append after 39 bytes, recovered it and checked both histories after reopening. I tested a short intent, interruptions at all three flushes, checksum corruption and unavailable storage. These were simulated interruptions. I exercised real OPFS reservation and reopen in Chromium.

## Measurements

I ran signed LiteSVM payments for SOL and SPL with verification and settlement including pool operations in one transaction after proof staging. Each browser run covered three deposits and eight transfers or withdrawals. In each run I reconciled both vaults, checked 40 receipts and 176 relayer transactions, and found no secret or user public key in the respective leak checks. The CLI covered a deposit, transfer and withdrawal for each asset and passed all six negative checks.

| Signed run | Proof time range (s) | Suite wall (s) | Peak RSS (KiB) | Peak verification and settlement (CU) |
|---|---:|---:|---:|---:|
| [Browser, one thread](pin8/single.json) | 6.697–12.348 | 129.01 | 98,612 | 1,260,887 |
| [Browser, eight threads](pin8/parallel.json) | 2.834–3.606 | 90.44 | 101,260 | 1,269,551 |
| [CLI](pin8/cli.json) | 5.105–7.698 | 36.04 | 42,640 | 1,260,229 |

I measured the peak on the eight-thread SPL withdrawal with fee 37. It left 30,449 CU of the 1,300,000 CU budget in that transaction. I used the R2 server without cross-origin isolation for the single-thread run. For the parallel run I enabled isolation and asserted the reported mode and thread count on each proof.

For [parity](pin8/parity.py) I used a separate test build with a synthetic transfer and a master consisting of 32 bytes of value 42. I compared the CLI result, ranks and attempt index with the original driver and compared every proof byte with each Chromium worker result. I verified the 65,372-byte proof on each path. In the same test I forced eight rejections, a transcript error and a refused reservation and checked the seeds and stopping indices. The [recorded times](pin8/parity.json) include these additional checks. The CLI and reference together took 17.189 s. The Chromium trials took 7.670, 5.562, 3.769 and 2.917 s for 1, 2, 4 and 8 threads respectively. Production builds omit the deterministic entry point.

I ran 15 wallet tests, 22 service tests and 21 Node tests. All passed. The Node runner reported 3.644 s. I recorded the [release builds and timed suites](pin8/runs.tsv) on `BUILD_HOST` with 6 GiB high watermark, 8 GiB limit, swap disabled and at most three build jobs. Each timed command exited zero with zero swaps. RSS is the peak process figure from GNU time.

Target not yet established. The objective is more than 128 bits of classical security without grinding. The [wallet comparison](COUPLING5.md) still requires a treatment of repeated reservations and the remaining prover correspondence. The concrete hash assumptions, including pair-leaf collision and zero-preimage bounds, shared campaign analysis and correspondence with compiled verification and settlement remain open. The measurements cover the sampled payments.

## Sources and reproduction

I used branch `v2-128-wallet5r3`, client revision `d782ee9f642`, and the unified [R2 workspace](V2-PIN-5R2.md) from `38d381449e2` in the overlay series based on `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. I checked and reused the pinned SBF binaries and translations. I did no SBF rebuild or new extraction. The [artefact record](pin8/artifacts.tsv) includes the service, bindings and simulator hashes.

| Item | SHA-256 |
|---|---|
| Verifier ELF | `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19` |
| Pool ELF | `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765` |
| CLI | `a54309a355c475c46789515235065cb09187662c0fe95abbca5e7ef4b18da716` |
| Browser Wasm | `793029fefe89e6e6120b7d754efa3247e6e4472484e93274e29631df61f09b2e` |
| Parity proof | `0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1` |
| [Client manifest](pin8/client.sha256) | `82087f7dad25895ee2890fe7476ce644942b11198b02ca76be1e23458bb4402a` |
| [Test manifest](pin8/bench.sha256) | `286fa03cf23f8f9b707927727092b9a41bdb96f8318f01d1c402c66ac92e0d2b` |

From the repository root run the two checks in order. The second includes the R2 check, verifies the [29 inputs](pin8/inputs.sha256), regenerates both sets of 46 client files in temporary directories and checks the recorded measurements.

```bash
bash docs/v2-128/pin_check5.sh .
bash docs/v2-128/pin_check8.sh .
```

For a fresh measurement use two separate clean copies of the R2 tree on the Linux build host and a new output directory. Use Rust 1.94.1, stable Wasm with SIMD and bulk memory, wasm-bindgen 0.2.130, Node 26.13.1, Playwright Chromium headless shell 1228 and the Python environment from the signed wallet tests. Export `ELF` for the verifier and pool directory, `AUX` for the registry, upload and SPL noop directory, `LITESVM_RPC_BIN` for the simulator and `CHROME` for that Chromium executable. I ran the stages separately. The [combined script](pin8/reproduce.sh) additionally forces and checks the single-thread fallback on reproduction.

```bash
bash docs/v2-128/pin8/reproduce.sh "$PRODUCTION_COPY" "$TEST_COPY" "$NEW_OUTPUT"
```
