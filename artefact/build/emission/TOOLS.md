# Charon and Aeneas: the translators of record

| Tool | Public repository | Commit | Binary of record, sha256 |
|---|---|---|---|
| Charon | https://github.com/AeneasVerif/charon | `454586e9b770231e66d2062993e632dfc06463e2` (submodule `crates/minirust` at `c0b555e5b15accc6c1366b1d911a1bfd49c3d9d0`) | `charon` `57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851`, `charon-driver` `6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845` |
| Aeneas | https://github.com/AeneasVerif/aeneas | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` | `aeneas` `230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91` |

The build host's source checkouts are at those commits with no local changes. The Aeneas Lean library used by the proofs is the same Aeneas commit, with the one recorded hunk (`artefact/build/base`).

How the binaries of record were built (build host, 10 November 2026, runs PCWH_T003 and PCWH_T004):

- **Charon, Rust part:** `cargo build --release --locked` in `charon/charon`, with:
  - toolchain `nightly-2026-09-17`, the repository's `rust-toolchain`;
  - `CARGO_BUILD_JOBS=3`;
  - `RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1'`.
- **Charon-ML and Aeneas:** built inside a local Docker image with OCaml 5.2 (local id `sha256:ef96e46342a4159b6a62663e1ff5474a5f5deaf260daf08ea7b0963974418db7`, not published). The public image `ocaml/opam:ubuntu-24.04-ocaml-5.2` serves the same purpose: the fresh builds of 6 December 2026 used it, and their emissions are byte-identical (README).
  - The build used a fresh opam switch on `ocaml-base-compiler.5.2.1`, with the packages of `tools-build/opam-installed.tsv` (52 packages).
  - Charon-ML: `dune build --profile release @install` in `charon`.
  - Aeneas: `AENEAS_VERSION=0d21a9ec… dune build --profile release main.exe` in `aeneas/src`.

`tools-build/build-tools.sh` repeats these steps without the container. It installs every package of `opam-installed.tsv` at its recorded version. Prerequisites are listed in the README. A fresh build is not expected to reproduce the binary hashes above, because the build is not bit-for-bit reproducible across machines. For a fresh build, the gate is the emitted Lean: `run_all.sh` with `ASPIS_TOOL_HASHES=record` must give every published `.lean` file byte for byte.
