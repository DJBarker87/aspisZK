#!/bin/sh
# Start the unified build; OFFLOADS names the base directory of the build areas. The log ends with unified-exit=<n>.
: "${OFFLOADS:?set OFFLOADS}"
cd "$OFFLOADS/unified-20261126" || exit 1
date -u "+%Y-%m-%d %H:%M:%S start"
python3 tools/unified_walk.py
echo "unified-exit=$?"
date -u "+%Y-%m-%d %H:%M:%S end"
