#!/usr/bin/env bash
# From a clean checkout, emit only the tracked build inputs on stdout.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
bash docs/v2-128/pin_check5.sh . >&2
bash docs/v2-128/pin_check10.sh . >&2
git diff --quiet HEAD --
git rev-parse HEAD >&2
git archive HEAD Cargo.toml Cargo.lock crates programs xtask \
    history/probes/poseidon-pair-probe/program v2-browser-wallet v2-wallet-service \
    docs/v2-128/{hardening,indexer,pin8,pin9,pin10,pin5,extract,coupling14,xclient}
