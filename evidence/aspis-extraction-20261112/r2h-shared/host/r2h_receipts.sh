#!/bin/bash
# Lane R2H: one row per host attempt from its fv_slot.sh receipt (exit, wall, peak RSS of the timed command, cgroup
# memory peak, memory events, slot and cap). Reads only; run outside a scope (file reads).
W=/home/dombarker/project-offloads/future-version-20261111
printf 'attempt\texit\twall\tpeak_rss_kb\tcgroup_peak_bytes\tmemory_events\tslot_and_cap\tcommand\n'
for d in $(ls -d $W/receipts/R2H-* | sort); do
  r=$(basename $d)
  ev=$(awk '{printf "%s=%s ", $1, $2}' $d/memory_events 2>/dev/null)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' $r "$(cat $d/exit 2>/dev/null || echo none)" "$(grep Elapsed $d/time.log 2>/dev/null | awk '{print $NF}')" \
    "$(grep 'Maximum resident' $d/time.log 2>/dev/null | awk '{print $NF}')" "$(cat $d/cgroup_memory_peak 2>/dev/null)" "$ev" \
    "$(tr '\n' ' ' < $d/slot.txt 2>/dev/null)" "$(tr '\n' ' ' < $d/argv.txt 2>/dev/null | sed "s|$W/||g" | cut -c1-200)"
done
