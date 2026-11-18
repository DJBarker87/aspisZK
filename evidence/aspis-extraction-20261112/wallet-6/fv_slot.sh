#!/bin/bash
# Aspis: ONE capped job in one of our three host slots (shared with fv_lean.sh: same slot locks,
# same block reservation, scopes named fvlean-*). For jobs that are not single Lean compiles:
# cargo builds, replays, the extraction probe.
# Usage: fv_slot.sh <attempt> <timeout-seconds> <cmd...>
#   receipt $W/receipts/<attempt>/{argv.txt,exit,stdout.log,stderr.log,time.log,cgroup_memory_peak,limits.txt}
# 14 Nov 2026 (zk-73): four slots (slot 4: cores 12-15); a job starts only when the MemoryMax of every running
# user scope (all leads, ours included) plus its own 8G is at most 48G, the rule agreed by all leads.
# Scope: MemoryHigh 6G, MemoryMax 8G, no swap, TasksMax 256. Never raise the cap; a job killed for
# memory is restructured, not retried.
# 15 Nov 2026 (zk-73, asked by zk-72: reservations held idle block other leads' jobs): FV_CAP_G=<2..8>
# in the environment LOWERS this job's MemoryMax (MemoryHigh = 3/4 of it) and its admission charge;
# default 8, nothing above 8 is accepted. Use it only for a job type whose recorded cgroup peak is
# well below the chosen cap. A job memory-killed under a lowered cap is investigated (why did it pass
# its recorded peak?) before any rerun, as for the 8G cap.
# 15 Nov 2026 (zk-73, owner's direct answer "yes" to adopting the privacy lead's rule after "sort out the host ...
# we are not using that much ram, just reserving it"): admission follows REAL memory use, every job still hard-capped by
# its own MemoryMax/MemoryHigh with no swap. A job is admitted when ALL hold (re-read every 20 s):
#   1. MemAvailable minus this job's cap leaves >= 12 GiB for the OS, the owner's services and the remote path;
#   2. the sum of MemoryMax over all running build scopes (system and user; session/init/docker/machine scopes skipped;
#      an unbounded scope counted as 8 GiB) plus this job's cap stays <= 96 GiB (overcommit bound; rule 1 keeps real use safe);
#   3. 1-minute load average < 20 (22 cores).
# The four slot locks (cores) are unchanged. Previous version: fv_slot.sh.bak-20261115b (48 GiB reservation sum).
set -u
W=/home/dombarker/project-offloads/future-version-20261111
A=$1; TO=$2; shift 2
R=$W/wallet-6/receipts/$A
test ! -e $R || { echo "receipt exists: $R (use a new attempt name)"; exit 2; }
mkdir -p $R
slot=""
while [ -z "$slot" ]; do
  for k in 1 2 3 4; do
    exec {fd}> $W/lean.lock.$k
    if flock -n $fd; then slot=$k; break; else exec {fd}>&-; fi
  done
  [ -n "$slot" ] || sleep 2
done
echo "slot $slot" > $R/slot.txt
# Each slot has its own four cores (slot 1: 0-3, slot 2: 4-7, slot 3: 8-11). The scripts name
# --cpu-list 0-3 everywhere; slotbin/taskset replaces that list by the slot's cores.
export FV_CPUS=$(( (slot-1)*4 ))-$(( (slot-1)*4+3 ))
export PATH=$W/slotbin:$PATH
echo "cpus $FV_CPUS" >> $R/slot.txt
G=$((1024*1024*1024))
CAP=${FV_CAP_G:-8}
case $CAP in 2|3|4|5|6|7|8) ;; *) echo "FV_CAP_G must be an integer 2..8 (got $CAP)"; exit 2;; esac
HIGH_M=$((CAP*1024))
echo "cap ${CAP}G high ${HIGH_M}M" >> $R/slot.txt
for i in $(seq 0 269); do
  n=0; sum=0
  for m in "" "--user"; do
    for s in $(systemctl $m list-units --type=scope --state=running --no-legend 2>/dev/null | awk '{print $1}'); do
      case "$s" in session-*.scope|init.scope|docker-*.scope|machine-*.scope) continue;; esac
      v=$(systemctl $m show -p MemoryMax --value $s 2>/dev/null); n=$((n+1))
      case $v in infinity|"") sum=$((sum+8*G));; *) sum=$((sum+v));; esac
    done
  done
  avail=$(( $(awk '/^MemAvailable:/{print $2}' /proc/meminfo) * 1024 ))
  load=$(awk '{printf "%d", $1}' /proc/loadavg)
  why=""
  [ $((avail - CAP*G)) -lt $((12*G)) ] && why="$why avail=$((avail/G))G-cap${CAP}G<12G"
  [ $((sum + CAP*G)) -gt $((96*G)) ] && why="$why memmax_sum=$((sum/G))G+${CAP}G>96G"
  [ "$load" -ge 20 ] && why="$why load=$load"
  echo "$(date -u +%FT%TZ) try=$i running_scopes=$n running_memory_max_bytes=$sum mem_available_bytes=$avail load=$load ${why:-admit}" >> $R/admission.log
  if [ -z "$why" ]; then break; fi
  if [ $i -eq 269 ]; then echo REFUSED >> $R/admission.log; echo "$A not admitted in 90 minutes"; exit 75; fi
  sleep 20
done
printf '%s\n' "$@" > $R/argv.txt
start=$(date +%s.%N)
systemd-run --user --scope -q --unit=fvlean-$slot-$$ -p MemoryHigh=${HIGH_M}M -p MemoryMax=${CAP}G -p MemorySwapMax=0 -p TasksMax=256 \
  bash -c 'R='"$R"'; cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); for f in memory.high memory.max memory.swap.max pids.max; do echo "$f $(cat $cg/$f)"; done > $R/limits.txt; /usr/bin/time -v -o $R/time.log timeout '"$TO"' "$@" > $R/stdout.log 2> $R/stderr.log; rc=$?; echo $rc > $R/exit; cat $cg/memory.peak > $R/cgroup_memory_peak 2>/dev/null; cat $cg/memory.events > $R/memory_events 2>/dev/null; exit $rc' fv_slot "$@"
rc=$?
echo "$start $(date +%s.%N)" > $R/scope_wall
echo "$A exit $rc; wall $(grep -o "Elapsed.*" $R/time.log | awk "{print \$NF}"); rss_kb $(grep "Maximum resident" $R/time.log | awk "{print \$NF}")"
exit $rc
