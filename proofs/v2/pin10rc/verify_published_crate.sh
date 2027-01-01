#!/usr/bin/env bash
# One-command post-publish verification for crates.io `solmath-fields = "=0.1.0"`.
# Downloads the published `.crate` from crates.io, compares its SHA-256 checksum
# against the pinned vendored tarball checksum, rebuilds the Pool in registry
# mode (`SOLMATH_FIELDS_SOURCE=registry`), and verifies byte-identity against
# the pinned Profile-N Pool ELF (`d438bf3c...`).
#
# Usage:
#   bash docs/v2-128/pin10rc/verify_published_crate.sh SRC_RC WORK_DIR
set -euo pipefail
export LC_ALL=C

SRC_RC=$(realpath "${1:?path to combined V2-PIN-10 RC source tree}")
WORK=$(realpath -m "${2:?scratch output directory}")
HERE=$(cd "$(dirname "$0")" && pwd)

EXPECTED_CRATE_SHA="82e8b2e649f44a09b300e1d8be231cfe089b2b5edb6491635fe6ef9941e4f354"
EXPECTED_ELF_SHA="d438bf3c9e0187f80fddf850d73fac28d0fc098429d96ba11baf74694607bfa5"

mkdir -p "$WORK"
CRATE_DL="$WORK/solmath-fields-0.1.0.crate"
curl -fsSL "https://static.crates.io/crates/solmath-fields/solmath-fields-0.1.0.crate" -o "$CRATE_DL"
GOT_CRATE_SHA=$(sha256sum "$CRATE_DL" | awk '{print $1}')
echo "crates.io solmath-fields-0.1.0.crate sha256: $GOT_CRATE_SHA"
echo "expected published 0.1.0 sha256:             $EXPECTED_CRATE_SHA"
test "$GOT_CRATE_SHA" = "$EXPECTED_CRATE_SHA"

SOLMATH_FIELDS_SOURCE=registry \
SOLMATH_FIELDS_VERSION=0.1.0 \
SOLMATH_FIELDS_CHECKSUM="$GOT_CRATE_SHA" \
SOLMATH_FIELDS_OFFLINE=0 \
  bash "$HERE/build_pool_dual.sh" "$SRC_RC" "$WORK/pool-reg"

GOT_ELF_SHA=$(sha256sum "$WORK/pool-reg/elf/aspis_pool.so" | awk '{print $1}')
echo "built registry Pool ELF sha256: $GOT_ELF_SHA"
echo "expected Profile-N ELF sha256:  $EXPECTED_ELF_SHA"
test "$GOT_ELF_SHA" = "$EXPECTED_ELF_SHA"
echo "PASS: published crates.io solmath-fields 0.1.0 builds byte-identical Pool ELF $EXPECTED_ELF_SHA"
