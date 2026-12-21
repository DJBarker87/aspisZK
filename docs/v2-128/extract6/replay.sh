#!/bin/bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
cap() {
  /usr/bin/time -f '%x %e %M %W' -o "$1.time" systemd-run --user --scope -q \
    -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "${@:2}"
}
deps=target/release/deps
sha=$(grep -l '/sha2-0.10.9/src/lib.rs' "$deps"/sha2-*.d | sed -n '1p')
sha=${sha##*/}
cap codec rustc +1.94.1 --edition=2021 -O -C overflow-checks=yes -L dependency="$deps" \
  --extern "sha2=$deps/lib${sha%.d}.rlib" extract6/codec.rs -o codec
cap audit-build rustc +1.94.1 --edition=2021 -O -C overflow-checks=yes extract6/audit.rs -o audit
if [[ -d captured ]]; then
  cap pack python3 -B extract6/pack.py captured/{transfer,withdrawal}.ro
fi
mkdir -p decoded
for m in transfer withdrawal; do
  test -s "extract6/$m.slice"
  cap "$m" ./codec "extract6/$m.roq" "decoded/$m.ro"
  expected=$(awk -v name="$m" '$1==name {print $4}' extract6/logs.tsv)
  cap "$m-checksum" sha256sum -c - <<<"$expected  decoded/$m.ro"
  if [[ -d captured ]]; then
    cmp "captured/$m.roq" "extract6/$m.roq"
    cap "$m-cmp" cmp "captured/$m.ro" "decoded/$m.ro"
  fi
  python3 -B extract6/paths.py "decoded/$m.ro"
  cmp "decoded/$m.paths" "extract6/$m.paths"
  cap "$m-audit" ./audit "extract6/$m.slice" "decoded/$m.ro"
done
