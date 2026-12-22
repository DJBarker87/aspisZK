#!/usr/bin/env bash
# Run after audit.py and audit.py --check in a new directory containing withdrawal.roq.
# The main cost is reconstructing and hashing the three trees in codec.rs.
set -euo pipefail
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
deps=${RELEASE_DEPS:?}
d=$(grep -l '/sha2-0.10.9/src/lib.rs' "$deps"/sha2-*.d | sed -n '1p')
d=${d##*/}
test ! -e audit && test ! -L audit || exit 1
sha256sum --quiet -c <<'EOF'
6c306c363847225b741faf6096e76dc556ed35ca3733380e51b9cedb27d5c883  events.bin
adea180a4cd42e533d29e0a6f4416f46fbff1eacd066af5984adc8ca32873dfc  audit.rs
18e4e04b424950ea62e87c05da6c5dc30480c66b1a07fe8528af28281aa80f50  withdrawal.roq
EOF
"${scope[@]}" /usr/bin/time -o compile.time -f 'compile\t%x\t%e\t%M\t%W' \
  rustc +1.94.1 --edition=2021 -O -C overflow-checks=yes -L dependency="$deps" \
  --extern "sha2=$deps/lib${d%.d}.rlib" audit.rs -o audit
"${scope[@]}" /usr/bin/time -o stream.time -f 'stream\t%x\t%e\t%M\t%W' \
  ./audit withdrawal.roq > stream.log
grep -Fx 'Checked 1115 events' stream.log
grep -Fx '18937114 3289815025 3390ca106a6b09b688bada10864bde38229022af9ce34c84092823c3f9922283' stream.log
cat compile.time stream.time
