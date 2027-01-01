#!/usr/bin/env bash
# usage: runcap.sh W STEP...  steps: negative matrix-fresh-254 matrix-fresh-241 matrix-upgrade-254 matrix-upgrade-241
set -uo pipefail
W=$(realpath "$1"); shift
cap=(systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
R=$W/harness-target/release; E=$W/elf-pin9; C=$W/out/capswap/pool/aspis_pool.so
run() { local tag=$1; shift
  "${cap[@]}" /usr/bin/time -f "%x %e %M %W" -o "$W/logs/$tag.time" "$@" >"$W/logs/$tag.log" 2>&1
  echo "$tag $(cat "$W/logs/$tag.time")"; }
for step in "$@"; do case $step in
  negative) rm -rf $W/cache-neg; cp -a $W/../pin10.work/cache-neg $W/cache-neg
    run negative $R/v2_poolcap_negative $C $E/spl_noop.so $E/bad_ret_verifier.so $E/aspis_r1_cost_probe_program.so $W/evidence/negative_capswap.json $W/cache-neg ;;
  matrix-fresh-*) b=${step##*-}; rm -rf $W/cache-mf-$b
    run $step env REG=2 BUMP=$b CAP_MODE=fresh $R/v2_poolcap_matrix $C $E/aspis_r1_cost_probe_program.so $E/spl_noop.so $W/evidence/matrix_fresh_$b.json $W/cache-mf-$b ;;
  matrix-upgrade-*) b=${step##*-}; rm -rf $W/cache-mu-$b
    run $step env REG=2 BUMP=$b CAP_MODE=upgrade CAP_ELF=$C $R/v2_poolcap_matrix $E/aspis_pool.so $E/aspis_r1_cost_probe_program.so $E/spl_noop.so $W/evidence/matrix_upgrade_$b.json $W/cache-mu-$b ;;
esac; done
