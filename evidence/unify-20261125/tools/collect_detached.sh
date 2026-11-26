#!/bin/bash
# Persist local receipt collection under the user's launchd domain.
# Endpoint values are supplied at invocation, never written to a script/plist.
set -eu
: "${1:?supply BUILD_USER@BUILD_HOST at invocation}"
label=local.codex.pv-unify-20261125.collector
if pgrep -f '^python3 evidence/unify-20261125/tools/collect.py ' >/dev/null || launchctl list "$label" >/dev/null 2>&1; then
 echo 'An existing collector or registered service is present; refusing a duplicate.' >&2; exit 92
fi
cd "$(git rev-parse --show-toplevel)"
[ "$(git branch --show-current)" = codex/pv-unify-20261125 ] || exit 93
[ ! -e /tmp/pv-unify-collector-stop ] || { echo 'Graceful-stop sentinel remains; resolve it before resuming.' >&2; exit 94; }
python=$(command -v python3)
launchctl submit -l "$label" -o /tmp/pv-unify-collector-output -e /tmp/pv-unify-collector-error -- \
 /bin/bash -c 'cd "$1"; exec "$2" evidence/unify-20261125/tools/collect.py "$3" --done-marker "$4"' \
 collector "$PWD" "$python" "$1" "${2:-DONE}"
echo 'Persistent receipt collector submitted.'
