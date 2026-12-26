#!/usr/bin/env bash
set -euo pipefail
: "${V2:?}"
source "$V2/xclient/common.sh"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
out="$PWD"
scope parity-build rustc --edition=2021 -Zthreads=1 -C opt-level=3 -C codegen-units=2 \
    -C overflow-checks=off -C link-arg=-Wl,--threads=1 rust/compare.rs -o compare
scope parity ./compare
cat parity.log
