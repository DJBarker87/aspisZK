#!/bin/bash
# F1: run one capped job in a host slot, detached: nohup fv_slot.sh <attempt> <timeout> <cmd...>, the slot
# script's receipt in W/receipts/<attempt>/, and a done marker W/f1/jobs/<attempt>.done with the exit status.
# Usage (from the Mac, one ssh call): bash W/f1/bin/f1_job.sh <attempt> <timeout-s> <cmd...>
W=/home/dombarker/project-offloads/future-version-20261111
A=$1; shift
mkdir -p $W/f1/jobs
cd $W
nohup bash -c 'bash '"$W"'/fv_slot.sh "$@" > '"$W"'/f1/jobs/'"$A"'.log 2>&1; echo $? > '"$W"'/f1/jobs/'"$A"'.done' f1job "$A" "$@" > /dev/null 2>&1 < /dev/null &
echo "launched $A pid $!"
