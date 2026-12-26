#!/usr/bin/env bash
# Run in an empty directory with the PIN-5 base library on a read-only path.
set -euo pipefail
export v2
v2=$(cd "$(dirname "$0")/.." && pwd)
sed -e '/^v2=/d' -e '/coupling8\/audit.py/d' \
  -e 's/ Attempts8 ComposeCoupled/ Attempts8 Source8/' \
  -e '/^cp .*coupling8/a mv src/ComposeCoupled.lean src/Source8.lean' \
  "$v2/coupling8/check.sh" | bash -e
