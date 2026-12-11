# Reproducing the checks

Run the commands from the root of the checkout. I used the [published sources](https://github.com/DJBarker87/aspisZK/tree/91e698f73b8e537366033dc7de9a0c87d5cdc251) with stable Rust and Python 3.12. You can read the [test](../crates/aspis-r1-cost-probe/examples/review.rs) and [checks](check.py) before running them.

## Proofs and public statements

`./review.sh` checks [SHA-256 hashes](SHA256SUMS) and the [Lean selection](../build/proofs/selection/SELECTION-HVZK-20261210.tsv), reads the archived devnet logs, then runs the same fixtures in two release builds. Both use `r1p-check` to read the test statements. The second adds `aspis` for the optimised verifier. With `--live` you also need curl and access to the public devnet RPC. I saved the JSON result of getTransaction at finalised commitment in [devnet.json](devnet.json). The host examples and the payment on devnet are separate runs.

To reproduce the files, use the test prover with its default deterministic seed. Anyone can compute these test secrets.

```sh
out=$(mktemp -d)
cargo run --release --locked -j2 -p aspis-r1-cost-probe --features r1p-check --example mute_dump -- "$out"
for f in review/*.bin; do cmp "$f" "$out/${f##*/}" || exit 1; done
```

For a breakdown in compute units see [the LiteSVM measurements](profile/README.md).

## Lean

`./review.sh --sources` (formerly `--formal`, still accepted) checks the 10,335 selected source hashes and follows imports from the declarations in [check.py](check.py). I use the same import parser as the repository's replay scripts. You can run this check without installing Lean.

For the remaining commands use a Linux build host with GNU time, user systemd scopes and the [pinned Lean, Mathlib and Aeneas libraries](../build/base/README.md). Set BASE_ROOT to the absolute path of the prepared Aeneas backends/lean directory, with the pinned Lean on PATH. Use only base libraries in ASPIS_BASE_PATH.

```sh
export ASPIS_BASE_PATH=$(cd "$BASE_ROOT" && lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p and os.path.isdir(p)))')
./review.sh --cached /absolute/path/to/objects
```

I saved the [full output for the selected declarations](lean-audit.txt), including the wall time, peak memory and swap count for each Lean invocation.

Use the directory containing the project .olean files in module order, for example AspisX1/Funs.olean. Lean prints the types and axioms for each selected declaration. Check the external declarations against [Trust](../TRUST.md). I check for sorryAx, and leave the other axioms visible. You supply the provenance of the compiled objects.

To compile every project module from source, choose a new directory on a volume with at least 80 GiB free. Reserve 8 GiB for the single worker in addition to the operating system. The command runs each compile in a separate scope with a 6 GiB high watermark, an 8 GiB limit and no swap. Allow several hours. Check the base paths are absolute before starting.

```sh
set -o pipefail
./review.sh --rebuild "$HOME/aspis-review-objects" 2>&1 | tee review-axioms.log
```

You will find the revision, source hashes, compiler output and GNU time measurements in replay.log inside the new directory. Keep that file and review-axioms.log together. To reproduce the translations separately, prepare the [translation tools](../build/proofs/emission/TOOLS.md) and run the [emission script](../build/proofs/emission/run_all.sh) in a separate scope.

## Programs

On the Linux build host use Agave and platform-tools at the [devnet versions](../build/programs/build-programs-devnet.sh#L12-L15). Run these jobs one at a time.

```sh
scope() {
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@"
}
scope bash build/proofs/emission/run_all.sh "$PWD" "$(mktemp -d)"
out=$(mktemp -d)
scope bash build/programs/build-programs-devnet.sh "$out"
./review.sh --programs "$out"
```

You can also use the Solana CLI to dump the deployed programs and run the same comparison. The [other program build](../build/programs/build-programs.sh) targets sBPFv0. On devnet I deployed sBPFv3 for the verifier and pool.

```sh
live=$(mktemp -d)
solana program dump -u devnet ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq "$live/aspis_r1_cost_probe_program.so"
solana program dump -u devnet FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t "$live/aspis_pool.so"
./review.sh --programs "$live"
```

## Test matrix

| What to check | How to repeat it | Expected result |
| --- | --- | --- |
| [Host verification](../crates/aspis-r1-cost-probe/examples/review.rs#L9-L32) | `./review.sh` | Each build accepts two payments and rejects six changes. |
| [Statement binding](../crates/aspis-r1-cost-probe/tests/aspis_one_tx_statement_binding.rs#L93-L132) | First Rust test below | Rejection after changing any field in the transcript, across six fixtures. |
| [Pool state and calls to other programs](../programs/aspis-pool/src/differential_pool_tests.rs#L12-L21) | Second Rust test below | Five comparisons with the frozen implementation. |
| [Browser preview](../demo-solflare-browser/test/pq-preview-amount.py) | `python3 demo-solflare-browser/test/pq-preview-amount.py` with Playwright and Chrome or Chromium | Signing warning and seven amount checks. |
| [Browser balances](../demo-solflare-browser/test/dupnf-check.test.mjs) | `node --test demo-solflare-browser/test/dupnf-check.test.mjs` | Eight cases covering notes with a shared nullifier. |
| [Browser WASM](../build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md#L42) | Compare the served file below with the deployment record | SHA-256 `c1aaff1a…`. The [Chromium payment run](../build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md#L66-L68) used this build. |
| [SBF in LiteSVM](profile/README.md#repeating-the-measurements) | Follow the profiling commands | Compare both fixtures with the [recorded measurements](profile/measurements.txt). |
| [Devnet](#devnet-authorities) | `./review.sh --live` and `python3 review/authorities.py` | Compare the withdrawal logs, deployed binaries and authorities. |
| [Lean](#lean) | `--sources`, `--cached DIR` or `--rebuild NEW_DIR` | Check imports, inspect cached declarations or rebuild from source. |

For the two Rust tests use the [build host](#programs) and its `scope` function.

```sh
scope cargo test --locked --release -j2 -p aspis-r1-cost-probe --features r1p-check,aspis --test aspis_one_tx_statement_binding
scope cargo test --locked --release -j2 -p aspis-pool --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit --lib differential_pool_tests
```

To check the WASM file that visitors download, use the public site. The copy in `demo-solflare-browser/web/pkg` has a different hash.

```sh
curl -fsS https://aspis.djbmaths.uk/demo/pkg/demo_solflare_browser_bg.wasm | shasum -a 256
```

## Devnet authorities

On 11 December 2026 at [finalised slot 532057079](authorities.json), only the pool had an upgrade authority. The [registry account](authorities.json#L34-L39) for this pool was also frozen.

| Program | Upgrade authority | Build record |
| --- | --- | --- |
| [Pool](authorities.json#L5-L11) | `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` | [`e4dd9c58366`](../build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md#L9-L40) |
| [Verifier](authorities.json#L12-L18) | None | [`e4dd9c58366`](../build/proofs/devnet-hvzk-20261210/DEVNET-HVZK.md#L9-L40) |
| [Registry](authorities.json#L19-L25) | None | [`141b8f6681f`](../build/proofs/frozen-pin/pin/PIN-RECORD.md#L20-L25) |
| [Upload](authorities.json#L26-L32) | None | [`141b8f6681f`](../build/proofs/frozen-pin/pin/PIN-RECORD.md#L20-L25) |

Run [`python3 review/authorities.py`](authorities.py) from the repository root with curl installed. You need no wallet. Compare the four ProgramData addresses, deployment slots, authorities and SHA-256 hashes with the [saved values](authorities.json). The command exits unsuccessfully if any differ.

For the registry, the deployed hash begins `7ad46f0d`. The [later v0 build](../build/programs/build-programs.sh#L18) produced `5e128d77`. The registry on devnet still matches the earlier build.
