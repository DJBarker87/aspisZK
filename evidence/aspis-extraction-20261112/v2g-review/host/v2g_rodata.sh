#!/bin/bash
# V2G review: .rodata bytes of the base and round Pool ELFs (hex, address column dropped) and their comparison.
set -u
W=/home/dombarker/project-offloads/future-version-20261111
RE=/home/dombarker/.cache/solana/v1.52/platform-tools/llvm/bin/llvm-readelf
O=$W/v2g/out/elfsyms
for C in 093bd37aef4 568e34ed9c3; do
  $RE -x .rodata $W/v2g/out/sbf-$C/pool/artifacts/aspis_pool.so | awk "NR>2{print \$2,\$3,\$4,\$5}" > $O/rodata-$C.hex
  sha256sum $O/rodata-$C.hex
done
cmp $O/rodata-093bd37aef4.hex $O/rodata-568e34ed9c3.hex && echo RODATA-IDENTICAL
