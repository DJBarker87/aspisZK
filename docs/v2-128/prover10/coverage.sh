#!/usr/bin/env bash
# Run in a fresh directory with the three files from coverage.py and their hashes.
set -euo pipefail
sha256sum --quiet -c inputs.sha256
deps=${RELEASE_DEPS:?}
d=$(grep -l '/sha2-0.10.9/src/lib.rs' "$deps"/sha2-*.d | sed -n '1p')
d=${d##*/}
scope=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
"${scope[@]}" /usr/bin/time -o compile.time -f 'compile\t%x\t%e\t%M\t%W' \
  rustc +1.94.1 --edition=2021 -O -C overflow-checks=yes -L dependency="$deps" \
  --extern "sha2=$deps/lib${d%.d}.rlib" coverage.rs -o coverage
"${scope[@]}" /usr/bin/time -o compare.time -f 'compare\t%x\t%e\t%M\t%W' \
  ./coverage withdrawal.roq > comparison.txt
grep -Fx '18937114 3289815025 3390ca106a6b09b688bada10864bde38229022af9ce34c84092823c3f9922283' comparison.txt
cat compile.time compare.time
