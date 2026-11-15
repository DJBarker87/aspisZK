#!/bin/bash
# Lane R2F: one line per host receipt (attempt, MemoryMax, MemoryHigh, swap max, exit, wall, peak RSS of the
# timed process (kB), cgroup memory peak (bytes), oom/oom_kill events). Read only.
W=/home/dombarker/project-offloads/future-version-20261111
cd $W/receipts
printf 'attempt\tmemory_max\tmemory_high\tswap_max\texit\twall\tmax_rss_kb\tcgroup_peak_bytes\toom_events\n'
for r in "$@"; do
  test -d $r || { printf '%s\tmissing\n' $r; continue; }
  mx=$(awk '$1=="memory.max"{print $2}' $r/limits.txt 2>/dev/null)
  hi=$(awk '$1=="memory.high"{print $2}' $r/limits.txt 2>/dev/null)
  sw=$(awk '$1=="memory.swap.max"{print $2}' $r/limits.txt 2>/dev/null)
  ex=$(cat $r/exit 2>/dev/null)
  wa=$(grep -o 'Elapsed.*' $r/time.log 2>/dev/null | awk '{print $NF}')
  rs=$(grep 'Maximum resident' $r/time.log 2>/dev/null | awk '{print $NF}')
  pk=$(cat $r/cgroup_memory_peak 2>/dev/null)
  oo=$(grep -E '^(oom|oom_kill) ' $r/memory_events 2>/dev/null | tr '\n' ' ')
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$r" "$mx" "$hi" "$sw" "$ex" "$wa" "$rs" "$pk" "$oo"
done
