#!/bin/bash
# V2G review: symbol tables (name, size) and section sizes of the base and round Pool ELFs, and their diff.
# Usage: v2g_elfsyms.sh ; writes W/v2g/out/elfsyms/. Light job (readelf on two 350 KB files).
set -u
W=/home/dombarker/project-offloads/future-version-20261111
RE=/home/dombarker/.cache/solana/v1.52/platform-tools/llvm/bin/llvm-readelf
O=$W/v2g/out/elfsyms; mkdir -p $O
for C in 093bd37aef4 568e34ed9c3; do
  F=$W/v2g/out/sbf-$C/pool/artifacts/aspis_pool.so
  $RE -S --wide $F > $O/sections-$C.txt 2>&1
  $RE -s --wide $F > $O/syms-raw-$C.txt 2>&1
  awk '$4=="FUNC"{print $8, $3}' $O/syms-raw-$C.txt | sort > $O/funcs-$C.txt
done
echo "funcs base $(wc -l < $O/funcs-093bd37aef4.txt) round $(wc -l < $O/funcs-568e34ed9c3.txt)"
diff $O/funcs-093bd37aef4.txt $O/funcs-568e34ed9c3.txt > $O/funcs.diff; echo "funcs diff rc $?"
diff <(awk '{print $2, $6}' $O/sections-093bd37aef4.txt) <(awk '{print $2, $6}' $O/sections-568e34ed9c3.txt) > $O/sections.diff; echo "sections diff rc $?"
cat $O/funcs.diff | head -60
cat $O/sections.diff
