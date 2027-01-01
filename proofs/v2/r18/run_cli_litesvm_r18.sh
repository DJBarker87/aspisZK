#!/usr/bin/env bash
# R17 vs R18 CLI regression on LiteSVM with the V2-PIN-9 ELFs. Runs on the build host.
set -uo pipefail
W=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.cargo/bin:$PATH"
SM="${PIN9_ELF_DIR:?directory with the V2-PIN-9 ELFs (aspis_r1_cost_probe_program_canonical.so = 6c2b434b...)}"
mkdir -p "$W/elf" "$W/bins" "$W/out" "$W/logs"
cp "$SM/aspis_pool.so" "$SM/aspis_registry.so" "$SM/aspis_upload.so" "$W/elf/"
cp "${SPL_NOOP_SO:?spl_noop.so}" "$W/elf/"
cp "$SM/aspis_r1_cost_probe_program_canonical.so" "$W/elf/aspis_r1_cost_probe_program.so"
sha256sum "$W"/elf/*.so > "$W/out/elf.sha256"
scope() { # name cmd...
  local name=$1; shift
  /usr/bin/time -v systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$@" \
     > "$W/logs/$name.log" 2>&1
  local rc=$?
  local wall=$(grep "Elapsed (wall" "$W/logs/$name.log" | awk '{print $NF}')
  local rss=$(grep "Maximum resident" "$W/logs/$name.log" | awk '{print $NF}')
  local sw=$(grep "Swaps" "$W/logs/$name.log" | awk '{print $NF}')
  printf "%s\t%s\t%s\t%s\t%s\n" "$name" "$rc" "$wall" "$rss" "$sw" >> "$W/out/runs.tsv"
  return $rc
}
[[ -f "$W/out/runs.tsv" ]] || printf "step\texit\twall\tpeak_rss_kib\tswaps\n" > "$W/out/runs.tsv"
cd "$W/src"
[[ -x "$W/bins/setup_v2" ]] || scope build_service cargo build --release -j3 -p v2-wallet-service --bins || exit 1
[[ -x "$W/bins/setup_v2" ]] || cp target/release/relayer_v2 target/release/keeper_v2 target/release/setup_v2 "$W/bins/"
[[ -x "$W/bins/v2-litesvm-rpc" ]] || (cd tools/litesvm-rpc && scope build_litesvm cargo build --release -j3 --target-dir "$W/src/target-litesvm") || exit 1
[[ -x "$W/bins/v2-litesvm-rpc" ]] || cp "$W/src/target-litesvm/release/v2-litesvm-rpc" "$W/bins/"
[[ -x "$W/src/target-cli-r17/release/cli_wallet_v2" ]] || (cd cli-wallet-r17 && scope build_cli_r17 cargo build --release -j3 --target-dir "$W/src/target-cli-r17") || exit 1
(cd cli-wallet && scope build_cli_r18 cargo build --release -j3 --target-dir "$W/src/target-cli-r18") || exit 1
sha256sum "$W"/bins/* "$W/src/target-cli-r17/release/cli_wallet_v2" "$W/src/target-cli-r18/release/cli_wallet_v2" > "$W/out/bins.sha256"
for v in ${RUNS:-r17 r18}; do
  rm -rf "$W/gate-$v"; mkdir -p "$W/gate-$v"
  scope "litesvm_$v" python3 -B "$W/test_wallet_litesvm_pin9.py" "$W/gate-$v" "$W/elf" "$W/bins" "$W/bins/relayer_v2" \
      "$W/src/target-cli-$v/release/cli_wallet_v2" "$W/bins/v2-litesvm-rpc" "$W/out/wallet-litesvm-$v.json"
done
echo done
