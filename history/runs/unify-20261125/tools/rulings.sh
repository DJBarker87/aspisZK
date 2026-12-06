#!/bin/bash
# U1 matched-runner attempts, after the smallest changed fixture target.
set -eu
export W="$HOME/project-offloads/codex-pv-unify-20261125"
export LIB_ROOT="$HOME/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean"
export AENEAS_OBJECTS="$HOME/project-offloads/future-version-20261111/x20/aeneas-objs"
export LEAN_MATCH_CODE_RUNNER=approved
for pair in TraceReadDecomposeP:fixture-extension-1 ProverAspis.Funs:emission-runner-match-1 R1Line18Geometry:geometry-runner-match-1; do
 module=${pair%:*}; attempt=${pair#*:}
 bash "$W/tools/target.sh" "$module" "$attempt" || true
 [ -e "$W/receipts/$attempt/result.json" ] || exit 91
 while [ ! -e "$W/receipts/$attempt/ACK" ]; do sleep 1; done
done
echo complete > "$W/DONE-rulings"
