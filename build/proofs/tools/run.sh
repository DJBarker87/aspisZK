#!/bin/sh
# Start the unified build; BUILD_DIR (or OFFLOADS/unified-20261126, or cwd) names the staged build directory.
# The log ends with unified-exit=<n>.
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
BUILD_DIR="${BUILD_DIR:-${OFFLOADS:+$OFFLOADS/unified-20261126}}"
[ -n "${BUILD_DIR:-}" ] || BUILD_DIR="$PWD"
export BUILD_DIR
cd "$BUILD_DIR" || exit 1
date -u "+%Y-%m-%d %H:%M:%S start"
python3 "$HERE/unified_walk.py"
rc=$?
echo "unified-exit=$rc"
date -u "+%Y-%m-%d %H:%M:%S end"
exit "$rc"
