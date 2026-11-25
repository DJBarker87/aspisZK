#!/bin/bash
# Durable local receipt collection; endpoint is supplied only at invocation.
set -eu
: "${1:?supply BUILD_USER@BUILD_HOST at invocation}"
if pgrep -f '^python3 evidence/unify-20261125/tools/collect.py ' >/dev/null; then
 echo 'An existing collector is active; refusing a duplicate.' >&2; exit 92
fi
cd "$(git rev-parse --show-toplevel)"
[ "$(git branch --show-current)" = codex/pv-unify-20261125 ] || exit 93
[ ! -e /tmp/pv-unify-collector-stop ] || { echo 'Graceful-stop sentinel remains; resolve it before resuming.' >&2; exit 94; }
nohup python3 evidence/unify-20261125/tools/collect.py "$1" > /tmp/pv-unify-collector-output 2>&1 < /dev/null &
printf '%s\n' "$!" > /tmp/pv-unify-collector-pid
echo 'Detached receipt collector started.'
