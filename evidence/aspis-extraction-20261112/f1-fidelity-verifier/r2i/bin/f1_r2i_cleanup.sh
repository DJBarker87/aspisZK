#!/bin/bash
# Status: target not yet established. Retain executables; remove only completed compiler target directories.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f1/r2i
for a in rust-2 svmbuild-2 tracebuild-1 program-1 verify-1 intermediate-1 program-check-1 verify-check-3 intermediate-check-1 collect-1; do
 test "$(cat $W/receipts/F1R-$a/exit)" = 0
done
mkdir -p $D/native
for pair in 'target-host/release/examples/f1_host f1_host' 'target-tools/release/f1_svm f1_svm'; do
 read -r src name <<< "$pair"
 cp $D/$src $D/native/$name.new
 cmp $D/$src $D/native/$name.new
 mv $D/native/$name.new $D/native/$name
done
for f in $D/target-trace/release/deps/aspis_r1_cost_probe-*; do
 if [ -f "$f" ] && [ -x "$f" ]; then
  n=$(basename "$f")
  cp "$f" $D/native/$n.new
  cmp "$f" $D/native/$n.new
  mv $D/native/$n.new $D/native/$n
 fi
done
sha256sum $D/native/* $D/build/f1run
printf 'before_kB '; du -sk $D
for name in target-host target-tools target-trace; do
 test -d $D/$name
 rm -rf -- $D/$name
done
printf 'after_kB '; du -sk $D
printf 'Status: target not yet established\nNo wallet keys were generated or cleaned; removed only these completed compiler caches.\n'
