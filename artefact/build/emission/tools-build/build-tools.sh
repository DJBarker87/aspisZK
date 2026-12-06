#!/usr/bin/env bash
# Build the two translators used by every Aspis emission from their public repositories at the pinned commits.
# Recipe of record: the build host's PCWH_T003/T004 runs of 10 November 2026. Charon's Rust part was built outside the
# container; Charon-ML and Aeneas inside a Docker image with OCaml 5.2, in a fresh opam switch with the package
# versions of opam-installed.tsv. This script does the same steps without the container.
#
# usage: build-tools.sh <empty dir>      (needs network for git, rustup and opam)
# result: <dir>/bin/{charon,charon-driver,aeneas}; use it as ASPIS_TOOLS_BIN with ASPIS_TOOL_HASHES=record.
# A fresh build need not reproduce the recorded binary hashes (TOOLS.md). The gate for a fresh build is run_all.sh:
# every emitted .lean file must be byte-identical to the published one.
# Prerequisites: git, gcc, pkg-config, libgmp-dev, curl, rustup, opam (initialised). See the README.
# Expected work: one Rust release build (about 10 minutes) and one OCaml build (about 15 minutes), under 6 GiB.
set -euo pipefail
W=${1:?empty dir}; mkdir -p "$W"; W=$(cd "$W" && pwd)
test -z "$(ls -A "$W")" || { echo "not empty: $W" >&2; exit 2; }
CHARON_REV=454586e9b770231e66d2062993e632dfc06463e2
MINIRUST_REV=c0b555e5b15accc6c1366b1d911a1bfd49c3d9d0
AENEAS_REV=0d21a9ec7bbbb110110cacc14464a47fd71c8705
git clone -q https://github.com/AeneasVerif/charon "$W/charon"; git -C "$W/charon" checkout -q "$CHARON_REV"
git -C "$W/charon" submodule update --init -q crates/minirust 2>/dev/null || true
if [ -d "$W/charon/crates/minirust/.git" ] || [ -f "$W/charon/crates/minirust/.git" ]; then
  test "$(git -C "$W/charon/crates/minirust" rev-parse HEAD)" = "$MINIRUST_REV"
fi
git clone -q https://github.com/AeneasVerif/aeneas "$W/aeneas"; git -C "$W/aeneas" checkout -q "$AENEAS_REV"

# Charon, Rust part (rust-toolchain in the repository: nightly-2026-09-17). RUSTUP_TOOLCHAIN overrides the toolchain
# file, so its components are installed explicitly here.
rustup toolchain install nightly-2026-09-17 --profile minimal --component rustc-dev,llvm-tools,rust-src
( cd "$W/charon/charon" && RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="$W/charon-target" CARGO_BUILD_JOBS=3 \
    RUSTFLAGS='-Zthreads=1 -C link-arg=-Wl,--threads=1' cargo build --release --locked )
mkdir -p "$W/bin"; cp "$W/charon-target/release/charon" "$W/charon-target/release/charon-driver" "$W/bin/"

# Charon-ML and Aeneas: OCaml 5.2.1 switch with the recorded package versions.
export OPAMYES=1 OPAMCOLOR=never OPAMJOBS=2
opam switch create "$W/opam" ocaml-base-compiler.5.2.1
eval "$(opam env --switch="$W/opam" --set-switch)"
# every non-compiler package at the version recorded on 10 November 2026
opam install -j2 $(awk -F'\t' '$2!="base" && $1!~/^(ocaml|ocaml-base-compiler|ocaml-config|ocaml-options-vanilla|host-arch-x86_64|host-system-other|base-.*)$/ {print $1"."$2}' "$(dirname "$0")/opam-installed.tsv")
opam list --installed > "$W/opam-installed.txt"
export OCAMLPATH="$W/charon/_build/install/default/lib:$(opam var lib)"
( cd "$W/charon" && dune build --profile release -j2 @install )
( cd "$W/aeneas/src" && AENEAS_VERSION=$AENEAS_REV dune build --profile release -j2 main.exe )
cp "$W/aeneas/src/_build/default/main.exe" "$W/bin/aeneas"
sha256sum "$W/bin/"*
