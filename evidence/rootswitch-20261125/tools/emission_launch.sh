#!/bin/bash
set -eu
export W="$HOME/project-offloads/rootswitch"
export BASE_OBJECTS="$HOME/project-offloads/codex-pv-unify-20261125/objects"
export CERT_OBJECTS="$HOME/project-offloads/codex-pv-unify-cert-20261125/objects"
export LIB_ROOT="$HOME/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean"
export AENEAS_OBJECTS="$HOME/project-offloads/future-version-20261111/x20/aeneas-objs"
round=${ROOTSWITCH_EMISSION_ROUND:-emission-initial}
[[ "$round" =~ ^[A-Za-z0-9_-]+$ ]] || exit 96
[ ! -e "$W/$round-controller-time" ] || exit 97
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh" > "$W/$round-admission" 2>&1
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 \
 /usr/bin/time -v -o "$W/$round-controller-time" python3 "$W/tools/emission_controller.py"
