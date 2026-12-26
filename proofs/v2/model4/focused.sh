#!/usr/bin/env bash
# Run in a prepared Linux Lake project with the unchanged dependency cache on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
stage="$here/stage"
work=${1:?pass a new build directory}
mkdir "$work"
mkdir "$work/lib" "$work/logs"
export LEAN_PATH="$work/lib:${LEAN_PATH:?set the pinned dependency search path}"
python3 -B "$here/../replay/build_manifest.py" --check
python3 -B "$here/certificate.py" --check
python3 -B "$here/verify_stage.py" "$stage" >"$work/targets"
while read -r target digest; do
  file=${target//.//}
  mkdir -p "$work/lib/$(dirname "$file")"
  log="$work/logs/$target.log"
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "STATS\t$file\t%x\t%e\t%M\t%W\t$digest" \
    lake env lean -j1 -M7000 -DElab.async=false -R "$stage" \
    -o "$work/lib/$file.olean" "$stage/$file.lean" >"$log" 2>&1 || { head -35 "$log"; exit 1; }
  grep '^STATS' "$log"
  if grep -q 'sorryAx' "$log"; then exit 1; fi
done <"$work/targets"
cat "$work/logs/model4.Probe.log" "$work/logs/model4.WireAudit.log"
