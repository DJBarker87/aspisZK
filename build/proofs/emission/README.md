# Emission recipe: from the pinned Rust to the published Lean translations

This directory rebuilds the three Lean translations of the pinned Rust from a checkout of this repository:

| Package | Namespace | What it translates |
|---|---|---|
| `verifier` | `AspisX1` | the on-chain verifier program |
| `pool` | `AspisX2` | the on-chain Pool program |
| `client-quick` | `ProverAspis` | the prover with `release-quick`: the prover the demo page runs |

Since 8 December 2026 the build emits only the prover that the demo page runs; the translation of the prover's default build (`client-default`) and the proofs compiled against it are kept in the archive (see section 9 of `build/proofs/frozen-pin/pin/PIN-RECORD.md`). The published translations are listed with their sha256 in `build/proofs/frozen-pin/pin/packages/*/SHA256SUMS`. The Lean files of `verifier` and `pool` are rows of `build/proofs/selection/SELECTION.tsv`. The four `client-quick` files are in `build/proofs/frozen-pin/pin/packages/client-quick/src/`.

Until 6 December 2026 these steps existed only on the build host. The public tree lacked four inputs, so the Lean proofs could be rebuilt from the published Lean but the published Lean could not be rebuilt from the published Rust:

1. **The prover tool crate.** The full prover tool crate, now `build/proofs/emission/r1-cost-probe` (until the move of 6 December 2026 `tools/r1-cost-probe`), with its `Cargo.toml` and `Cargo.lock`, was trimmed from main on 26 November. It is restored here, all 22 files byte-equal to the pin commit `141b8f6681f`. Against the trimmed copy, that adds 16 files and changes `src/bin/devnet_spend/plan.rs` (fee fields in two struct literals) back to the pin's version. Charon reads the prover through this crate's manifest. The emission uses only its library target; the binaries are restored because the rule is byte-equality with the pin.
2. **The extraction roots.** `config/client-lib-overlay.rs` (sha256 `3b66939dcda503426e00aa38aa11987d3492a541a3087305109a6117872bd154`) is a module of two wrapper functions, compiled only under feature `prover`. Each calls the payment compiler entry once.
   - The client recipe inserts it into a staged copy of `crates/aspis-r1-cost-probe/src/lib.rs`, so that Charon has these functions as roots.
   - The published `ProverAspis` is the translation of the pinned source plus this module. The module calls existing functions and defines no behaviour of its own.
   - It is in no deployed program and in no build of the demo page.
3. **The Charon command.** `config/node-c-command.json` holds the 149 arguments and the environment of the item-29 NODE-C client emission, with host paths replaced by placeholders. The only argument added for `client-quick` is the feature `aspis-r1-cost-probe/release-quick`.
4. **The translators.** `TOOLS.md` gives the public commits of Charon and Aeneas and how the binaries of record were built. `tools-build/build-tools.sh` builds them from those commits.

## Running it

Prerequisites:
- Linux with git, gcc, pkg-config, libgmp-dev, Python 3 and GNU time (`/usr/bin/time -v`);
- rustup with the toolchain `nightly-2026-09-17` (components `rustc-dev`, `llvm-tools`, `rust-src`);
- for building the translators, opam with an initialised root (`opam init`, `opam update`). Both independent checks of this recipe used the public image `ocaml/opam:ubuntu-24.04-ocaml-5.2`, with curl, pkg-config and libgmp-dev added and rustup installed.

The recipe runs cargo offline, so fetch the crates once with network access:

```
cargo fetch --locked --manifest-path Cargo.toml
cargo fetch --locked --manifest-path build/proofs/emission/r1-cost-probe/Cargo.toml
tools-build/build-tools.sh <empty dir>                      # or use the binaries of record
ASPIS_TOOLS_BIN=<dir>/bin ASPIS_TOOL_HASHES=record \
  run_all.sh <checkout of this repository> <empty work dir>
```

`run_all.sh` emits and packages all three, then `compare.py` checks every packaged `.lean` file against the published sha256. The gate passes only when it prints `ALL EMISSIONS BYTE-IDENTICAL`.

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
