#!/bin/bash
# Y1: the elaborated-term companion (y1_meta.lean) on the library and on the compiled emissions of both programs
# (the native compile outputs of X7, objects by reference, never written). Runs INSIDE one fv_slot.sh scope; the
# Lean runs are sequential. Usage: y1_meta_all.sh <out dir>
set -u
W=/home/dombarker/project-offloads/future-version-20261111
B=$(cd $(dirname $0) && pwd); O=$1
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
bash $B/y1_meta.sh $O/lib Aeneas.Std "" "" dump
for L in 4dceeaab48e d78cbfaa403; do
  bash $B/y1_meta.sh $O/$L-verifier AspisX1 $W/x7/runs/$L/verifier/native/out AspisX1.Funs
  bash $B/y1_meta.sh $O/$L-pool AspisX2 $W/x7/runs/$L/pool/native/out AspisX2.Funs
done
for d in $O/*/; do echo "$(basename $d) $(cat $d/exit.txt) $(grep '^N' $d/meta.tsv | cut -f4-)"; done
