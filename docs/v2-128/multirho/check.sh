#!/usr/bin/env bash
# Run in an isolated Lake workspace with the pinned dependencies on LEAN_PATH.
set -euo pipefail
: "${LEAN_PATH:?set the pinned dependency search path}"
: "${SOURCE_REVISION:?supply the Git revision for the copied sources}"
[[ $SOURCE_REVISION =~ ^[0-9a-f]{40}$ ]]
mkdir -p lib logs
export LEAN_PATH="$PWD/lib:$LEAN_PATH"
modules=(OracleTape Shared Seeds Counter LazyCampaign Privacy Reorder RunningPrivacy Aborts Helper Example CampaignView AuditMultiRho)
printf 'target\texit\twall_s\tpeak_rss_KiB\tswaps\tsha256\tsource_revision\n' > runs.tsv
for mod in "${modules[@]}"; do
  file="$mod.lean"
  sha=$(sha256sum "src/$file" | cut -d' ' -f1)
  status=0
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -o "logs/$mod.time" -f "docs/v2-128/multirho/$file\t%x\t%e\t%M\t%W\t$sha\t$SOURCE_REVISION" \
    lake env lean -j1 -M7000 -DElab.async=false -R src -o "lib/$mod.olean" "src/$file" \
    > "logs/$mod.log" 2>&1 || status=$?
  tail -1 "logs/$mod.time" | tee -a runs.tsv
  if (( status )) || grep -Eq 'sorryAx|Lean.ofReduceBool|warning:|error:' "logs/$mod.log"; then
    cat "logs/$mod.log"
    exit 1
  fi
done
python3 src/audit.py
