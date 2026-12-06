#!/bin/bash
# Run from a committed source archive; one admitted scope at a time.
set -eu
revision=${1:?exact archive revision}
E="$HOME/project-offloads/codex-pv-audit/$revision/tree/evidence/audit-20261130"
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh"
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 timeout 120 python3 "$E/tools/check_host_sources.py" > "$HOME/project-offloads/codex-pv-audit/source-cache-check.json"
for row in 'j011 AuditSimulator' 'j012 AuditControls' 'j013 AuditRetryHeadline' 'j014 AuditHeadlines' 'j015 AuditOpaque' 'j016 AuditTable' 'j017 AuditDirectControls'; do
  read -r label module <<< "$row"
  python3 "$E/tools/host_probe.py" "$revision" "$label" "$module"
  test "$(cat "$HOME/project-offloads/codex-pv-audit/receipts/$label/exit")" = 0
done
printf 'done\n' > "$HOME/project-offloads/codex-pv-audit/final-DONE"
