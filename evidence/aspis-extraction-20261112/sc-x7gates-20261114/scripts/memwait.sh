#!/bin/bash
# wait until sum of MemoryMax over running user scopes + 8 GiB <= 48 GiB
G=$((1024*1024*1024))
while :; do
  sum=0
  for s in $(systemctl --user list-units --type=scope --state=running --no-legend | awk "\$1!=\"init.scope\"{print \$1}"); do
    m=$(systemctl --user show -p MemoryMax --value $s); case $m in infinity|"") sum=$((sum+64*G));; *) sum=$((sum+m));; esac
  done
  echo "$(date -u +%FT%TZ) sum_GiB=$((sum/G))" >> /home/dombarker/project-offloads/future-version-20261111/sc-x7gates/memwait.log
  [ $((sum+8*G)) -le $((48*G)) ] && exit 0
  sleep 30
done
