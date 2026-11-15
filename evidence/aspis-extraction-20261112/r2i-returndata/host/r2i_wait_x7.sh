#!/bin/bash
# Status: target not yet established
# LOCAL single background waiter: one SSH per 60-second poll, no host work.
set -u
previous=''
while :; do
  sleep 60
  current=$(ssh -o BatchMode=yes -o ConnectTimeout=10 dombarker@100.108.41.90 'W=~/project-offloads/future-version-20261111; O=$W/r2i/x7/runs/21257e92f27; if [ -f "$O.status" ]; then echo DRIVER_EXIT; cat "$O.status"; tail -7 "$O/steps.tsv"; exit 3; fi; tail -7 "$O/steps.tsv"' 2>&1)
  rc=$?
  if [ "$current" != "$previous" ]; then date -u; echo "$current"; previous=$current; fi
  [ "$rc" = 3 ] && exit 0
  if [ "$rc" = 255 ]; then
    while ! nc -z -w 5 100.108.41.90 22; do sleep 60; done
  fi
done
