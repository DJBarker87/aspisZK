#!/bin/bash
set -eu
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh"
systemd-run --user --scope -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c '
for lane in p4carry-20261126 p4carry-20261126-b; do
 find "$HOME/project-offloads/$lane" -maxdepth 3 -name objects -type d
 find "$HOME/project-offloads/$lane" -maxdepth 3 -name AspisPrivacyCertificate63_69mc.olean
done
for lane in epschk66-20261126 rootswitch codex-pv-unify-20261125 codex-pv-unify-cert-20261125; do ls -d "$HOME/project-offloads/$lane"/objects*; done
df -Pk .
'
