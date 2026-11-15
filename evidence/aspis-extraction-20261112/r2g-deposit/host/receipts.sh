W=~/project-offloads/future-version-20261111
printf 'scope\texit\twall\tpeak_rss_kb\tcgroup_peak_bytes\tmemory_events_high_max_oom_oomkill\tslot\tlimits\n'
for r in "$@"; do
  d=$W/receipts/$r
  test -d $d || { printf '%s\tmissing\n' $r; continue; }
  ev=$(awk '{printf "%s=%s ", $1, $2}' $d/memory_events)
  lim=$(tr '\n' ' ' < $d/limits.txt)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' $r "$(cat $d/exit)" "$(grep Elapsed $d/time.log | awk '{print $NF}')" "$(grep 'Maximum resident' $d/time.log | awk '{print $NF}')" "$(cat $d/cgroup_memory_peak)" "$ev" "$(head -1 $d/slot.txt)" "$lim"
done
