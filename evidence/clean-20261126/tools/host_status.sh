#!/bin/bash
set -eu
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh"
systemd-run --user --scope -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 bash -c '
for lane in p4carry-20261126 p4carry-20261126-b; do
 test ! -f "$HOME/project-offloads/$lane/objects/AspisPrivacyCertificate63_69mc.olean" || printf "%s headline object present\n" "$lane"
done
df -Pk .
'
