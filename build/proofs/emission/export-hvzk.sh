#!/usr/bin/env bash
# Write the relevant public pin paths to standard output as a Git tar archive.
set -euo pipefail
git -C "${1:?repository}" archive --format=tar 1b85fbcc3012a1ca8d856d671a4f215c82cd5d79 \
  .cargo Cargo.toml Cargo.lock crates programs xtask history/probes build/proofs/emission \
  proofs/extracted/{relayer-base/verifier/src/AspisX1,pool-v2-notes/src/AspisX2,shared/AspisShared,page-wrapper/WrapD} \
  build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis
