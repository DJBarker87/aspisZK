# sourced: W = workspace root
export PATH=$HOME/.cargo/bin:$HOME/.local/share/solana/install/active_release/bin:$PATH
source "$W/../pin7.1UutDGxL/tool-env.sh"
PT=$HOME/.cache/solana/v1.57/platform-tools
mkdir -p "$W/logs"
scope() { # label cmd...
  local label=$1; shift
  systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f "%x\t%e\t%M\t%W" -o "$W/logs/$label.time" "$@" >"$W/logs/$label.log" 2>&1
  local st=$?
  printf '%s\t%s\n' "$label" "$(cat "$W/logs/$label.time" | tail -1)" >>"$W/logs/runs.tsv"
  echo "$label $(tail -1 "$W/logs/$label.time")"
  return $st
}
