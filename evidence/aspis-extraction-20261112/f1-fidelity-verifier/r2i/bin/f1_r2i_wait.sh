#!/bin/bash
# Status: target not yet established. One waiter, one SSH per 60-second poll.
set -eu
while :; do
 sleep 60
 answer=$(ssh -o BatchMode=yes dombarker@100.108.41.90 'bash ~/project-offloads/future-version-20261111/f1/r2i/bin/f1_r2i_poll.sh')
 echo "$answer"
 case "$answer" in *ALL_CHECKS_FINISHED*) break;; esac
done
