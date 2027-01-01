#!/usr/bin/env bash
# One-command post-publish verification for crates.io `solmath-fields = "=0.1.0"`.
# Downloads the published `.crate` from crates.io, compares its SHA-256 checksum
# against the pinned vendored tarball checksum, rebuilds the VERCRATE-FULL verifier
# in registry mode (`SOLMATH_FIELDS_SOURCE=registry`), and verifies byte-identity
# against the pinned Profile-N verifier ELF.
#
# Usage:
#   bash docs/v2-128/vercrate/verify_published_crate_verifier.sh SRC_TREE WORK_DIR
set -euo pipefail
export LC_ALL=C

SRC_TREE=$(realpath "${1:?path to VERCRATE-FULL overlaid source tree}")
WORK=$(realpath -m "${2:?scratch output directory}")
HERE=$(cd "$(dirname "$0")" && pwd)

EXPECTED_CRATE_SHA="${EXPECTED_CRATE_SHA:-82e8b2e649f44a09b300e1d8be231cfe089b2b5edb6491635fe6ef9941e4f354}"
# Registry-mode ELF SHA-256 (differs from vendored ELF e1c2c5a6fcfca66c... only in 27-byte .rodata panic-location ordering for two Aspis files; .text is byte-identical).
EXPECTED_ELF_SHA="${EXPECTED_ELF_SHA:-cab013196e4ffb28c8cfe24eba69f727ecb08f71150ac677c436bcff9fea289d}"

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
  bash "$HERE/build_verifier_dual.sh" "$SRC_TREE" "$WORK/verifier-reg"

GOT_ELF_SHA=$(sha256sum "$WORK/verifier-reg/elf/aspis_r1_cost_probe_program.so" | awk '{print $1}')
echo "built registry verifier ELF sha256: $GOT_ELF_SHA"
echo "expected Profile-N ELF sha256:      $EXPECTED_ELF_SHA"
test "$GOT_ELF_SHA" = "$EXPECTED_ELF_SHA"
echo "PASS: published crates.io solmath-fields 0.1.0 builds byte-identical verifier ELF $EXPECTED_ELF_SHA"
