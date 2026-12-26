#!/usr/bin/env bash
# Run after signed.sh. Reuse the negative fixtures and the release harness cache.
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
awk -F '\t' 'NR > 1 { print $3 "  elf/" $1 }' "$p/pin21-elf.tsv" | sha256sum -c -
export RAYON_NUM_THREADS=2
python3 -B "$p/../vaultbump/harness.py"
bash host.sh v2_pin6_negative v2_pin6_record_negative
cp logs/build_harness.time logs/build_rejections.time
run() {
    tag=$1
    shift
    systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
      /usr/bin/time -f '%x %e %M %W' -o "logs/$tag.time" "$@" >"logs/$tag.log" 2>&1
    cat "logs/$tag.time"
}
pool=elf/aspis_pool.so
verifier=elf/aspis_r1_cost_probe_program.so
run record harness-target/release/v2_pin6_record_negative "$pool" "$verifier" elf/spl_noop.so evidence/record.json
run negative harness-target/release/v2_pin6_negative "$pool" elf/spl_noop.so elf/bad_ret_verifier.so "$verifier" evidence/negative.json cache6
