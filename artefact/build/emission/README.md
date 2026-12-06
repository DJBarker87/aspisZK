# Emission recipe: from the pinned Rust to the published Lean translations

This directory rebuilds the four Lean translations of the pinned Rust from a checkout of this repository:

| Package | Namespace | What it translates |
|---|---|---|
| `verifier` | `AspisX1` | the on-chain verifier program |
| `pool` | `AspisX2` | the on-chain Pool program |
| `client-default` | `ProverAspis` | the prover, default features |
| `client-quick` | `ProverAspis` | the prover with `release-quick`: the prover the demo page runs |

The published translations are listed with their sha256 in `artefact/build/unified/landing-20261203/pin/packages/*/SHA256SUMS`, and the Lean sources themselves are in `artefact/selection/SELECTION.tsv`.

Until 6 December 2026 these steps existed only on the build host. The public tree lacked four inputs, so the Lean proofs could be rebuilt from the published Lean but the published Lean could not be rebuilt from the published Rust:

1. **The prover tool crate.** The full `tools/r1-cost-probe` crate, with its `Cargo.toml` and `Cargo.lock`, was trimmed from main on 26 November. It is restored here, byte-equal to the pin commit `141b8f6681f`. Charon reads the prover through this crate's manifest.
2. **The extraction roots.** `config/client-lib-overlay.rs` (sha256 `3b66939d…bd154`) is a module of two wrapper functions, compiled only under feature `prover`. Each calls the payment compiler entry once.
   - The client recipe inserts it into a staged copy of `crates/aspis-r1-cost-probe/src/lib.rs`, so that Charon has these functions as roots.
   - The published `ProverAspis` is the translation of the pinned source plus this module. The module calls existing functions and defines no behaviour of its own.
   - It is in no deployed program and in no build of the demo page.
3. **The Charon command.** `config/node-c-command.json` holds the 149 arguments and the environment of the item-29 NODE-C client emission, with host paths replaced by placeholders. The only argument added for `client-quick` is the feature `aspis-r1-cost-probe/release-quick`.
4. **The translators.** `TOOLS.md` gives the public commits of Charon and Aeneas and how the binaries of record were built. `tools-build/build-tools.sh` builds them from those commits.

## Running it

```
tools-build/build-tools.sh <empty dir>                      # or use the binaries of record
ASPIS_TOOLS_BIN=<dir>/bin ASPIS_TOOL_HASHES=record \
  run_all.sh <checkout of this repository> <empty work dir>
```

`run_all.sh` emits and packages all four, then `compare.py` checks every packaged `.lean` file against the published sha256. The gate passes only when it prints `ALL EMISSIONS BYTE-IDENTICAL`.

- **Packaging** (`package.py`) does only two things:
  - replaces the source-tree path by `<SOURCE_TREE>` on generated `Source:` comment lines, reversibly;
  - for the two on-chain programs, moves the externals shared by both into `AspisShared`.
- **Prerequisites:**
  - the Rust toolchain `nightly-2026-09-17` with `rustc-dev`;
  - Python 3;
  - about 4.2 GiB per emission. Run it in a memory-capped scope, as `AGENTS.md` requires.

Scripts: `emit_onchain.py` (the X7 recipe), `client_emit.py`, `package.py`, `compare.py`, `run_all.sh`. They correspond line by line to the host scripts of the pin (`OFFLOADS/pin-20261202-v2/tools`, `OFFLOADS/future-version-20261111/x7/bin/fv_emit_run.py`). The differences:
- host paths are now arguments or environment variables;
- the tool-hash check can be switched to recording only;
- the overlay and the command are read from this directory instead of from the host.
