#!/usr/bin/env bash
set -euo pipefail

readonly repo=${ASPIS_SOURCE_ROOT:-OFFLOADS/ZK-v7-one-tx-formal-consolidation-20260828}
readonly task=${ASPIS_AENEAS_TASK_ROOT:-OFFLOADS/aspis-v7-aeneas-source-unblock-20260830}
readonly charon=${CHARON_BIN:-OFFLOADS/ZK-v5-formal/toolchains/charon/bin/charon}

export PATH=BUILD_HOME/.cargo/bin:$PATH
export CARGO_BUILD_JOBS=1
export CARGO_TARGET_DIR=$task/target

mkdir -p "$task/extraction" "$task/logs"
cd "$repo"
exec "$charon" cargo \
  --preset aeneas \
  --mir built \
  --sysroot default \
  --start-from crate::v7_verifier::verify_v7_read_only_with_statement_digest \
  --include aspis_core \
  --opaque 'aspis_core::sumcheck::_::weight_at' \
  --opaque aspis_core::v6_onefold::gamma_combine_v6_c1_slot_major \
  --dest-file "$task/extraction/V7Tag73CurrentGammaOpaque.llbc" \
  -- \
  --locked \
  --package aspis-verifier \
  --lib \
  --no-default-features \
  --features v7-production-tag73
