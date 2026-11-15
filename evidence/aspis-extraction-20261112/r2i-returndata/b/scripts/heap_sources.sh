#!/bin/bash
# Status: target not yet established. Measurement-only sources; no shipping changes.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
for name in base round2i current; do
 case $name in
 base) archive=$B/r2ib-source-base.tar; rev=677d4b17d78;;
 round2i) archive=$B/r2ib-source-round2i.tar; rev=f75314f3394;;
 current) archive=$B/source-d634ff96a62.tar; rev=d634ff96a62;;
 esac
 df -h "$W"
 bash "$B/bin/fv_frz_tree.sh" r2ib/src-heap-$name "$rev" < "$archive"
 python3 -I "$B/bin/heap_patch.py" "$B/src-heap-$name" "$B/results/heap-$name.patch"
done
