# Eight-way settlement under 1.3 million CU

On 12 December 2026 the 25-query build passed all eight synthetic LiteSVM settlements with transaction signature verification enabled and a 1,299,999 CU limit. The peak was 1,288,544 CU on the SPL fee withdrawal. This leaves 11,456 CU below 1.3 million. The 24-query alternative peaked at 1,270,283 CU.

## Measured terminal transactions

|25-query signed cases|Transfer|Transfer fee 37|Withdrawal|Withdrawal fee 37|
|---|---:|---:|---:|---:|
|Native SOL|1,266,280|1,268,660|1,266,498|1,269,452|
|SPL|1,265,896|1,279,413|1,277,248|1,288,544|

The receipts for [25](oct25.csv) and [24](oct24.csv) list each proof and verifier SHA-256. Only the eight rows marked signed in each file use real transaction signatures. The earlier rows used simulated signatures with LiteSVM signature verification disabled. The signed reruns matched each corresponding contiguous row in proof hash, ELF hash and CU. The harness checks the program return data, fees, balances, marker and unchanged state on rejected replay. It signs a separate replay with a 1,299,998 CU limit. All 16 fresh fixtures succeeded on seed 1. This small sample gives no retry-rate guarantee.

|Variant|24 peak CU|25 peak CU|
|---|---:|---:|
|Eight-way with four-limb semantic arithmetic|1,196,114|1,214,922|
|Eight-limb Horner probe|1,283,074|1,301,882|
|Packed scan|1,289,832|1,308,876|
|Packed scan unrolled four words|1,282,193|1,300,963|
|Packed scan unrolled eight words|1,285,853|1,304,771|
|Four words plus scatter/gather parent|1,270,611|1,288,860|
|Four words plus contiguous parent|1,270,283|1,288,544|

The prover constructs six eight-way levels followed by one binary root over 524,288 leaves per tree. The verifier authenticates the actual proof siblings, including folded query deduplication, against all three roots. For a parent with only one known child it reads the seven adjacent sibling hashes as one window and inserts the child at its slot. Other groups use the general traversal. This replaces the synthetic parent measurements in TREE-COST.md for 32-byte digests. The 25-query proof grows from 63,975 bytes to 105,415 bytes. The 24-query proof is 101,991 bytes. Uploads are excluded. The proof is already in an account when the measured transaction executes.

## What remains

The 25-query term is conditionally 131.97 bits versus 126.69 for 24 under the current multiplicity screen. Neither figure is end-to-end security. The authenticated nodes still use 32-byte SHA-256. The eight-limb polynomial evaluation preserves existing values with zero high coordinates. The challenge distribution, semantic terminal and residual batching have not been widened. The statement hash still has eight M31 output limbs. The legacy privacy guards cover only the first 22 positions. The 34 existing sBPF frame diagnostics remained in both builds. There is no worst-case CU proof, source refinement, deployment, or release replay here. The merged-only experimental format is incompatible with the old binary proof format. Do not mix scratch proofs with release clients.

## Reproduction

Run `python3 generate.py 25 NEW_DIRECTORY` from this directory. The generator reads Git revision 43efee80665356da7e07ca4cbb9617f7f1f01cbc and emits the twelve changed Rust files under overlay. Repeat with 24 in a separate new directory. Both regenerated overlays matched the measured source files byte for byte. See [25-query hashes](oct25.sha256) and [24-query hashes](oct24.sha256). Apply only to disposable copies of that revision. The frozen worktree is unchanged.

The recorded matrix used the external build layout in README.md, LiteSVM 0.16.0, Rust 1.94.1 release, sBPF v3 tools v1.57 and the existing Pool ELF. On the Linux build host each job was scoped to 6 GiB high, 8 GiB maximum and no swap. Within a clean scratch layout copy the scripts and oct.rs alongside the manifests, then run these commands for each query count. The staged harness, external ELFs and build cache are prerequisites. Keep the private simulator signer outside the repository.

```sh
export QUERIES=25
bash oct.sh "$QUERIES"
cp crates/aspis-r1-cost-probe/src/one_tx.rs oct.orig
cp crates/aspis-r1-cost-probe/src/candidate.rs candidate.orig
bash scan_opt.sh words word4 word8
bash hot.sh scatter contiguous
cp stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs unsigned.orig
mkdir -p -m 700 ../sim-keys
LOW_CAP=1 bash signed.sh
bash settle.sh
python3 results.py . "$QUERIES" base fast8 words word4 word8 scatter contiguous signed
```

The first scratch attempt inherited a previous field kernel and failed to compile a duplicate declaration. Restoring the clean semantic source before generating the sBPF kernel fixed it. The original fixture-generation binary had the field probe enabled. Cached proofs were verified again in the signed build against the optimized path. The signed rebuild and eight runs took 2.41 s at 333,644 KiB peak process RSS for 24 and 2.47 s at 329,248 KiB for 25, with zero swaps. These times reuse generated proofs and compiled dependencies.

Target not yet established.
