#!/usr/bin/env bash
# usage: run_cu.sh <variant> <pool.so> <verifier.so>   (runs matrix then negative, capped scope)
W=$(cd "$(dirname "$0")" && pwd)
v=$1; pool=$2; ver=$3
export SIM_SIGNER=$W/../sim-keys/oct24 RAYON_NUM_THREADS=2
mkdir -p $W/res/$v
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time -f "TIME %e %M %W" -o $W/res/$v/matrix.time $W/bin/v2_pin5_lifecycle_matrix $pool $ver $W/elf/spl_noop.so $W/res/$v/matrix.json $W/cache > $W/res/$v/matrix.log 2>&1; echo "matrix exit $?" >> $W/res/$v/matrix.log
systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time -f "TIME %e %M %W" -o $W/res/$v/neg.time $W/bin/v2_pin5_negative $pool $W/elf/spl_noop.so $W/elf/bad_ret_verifier.so $ver $W/res/$v/neg.json $W/cache > $W/res/$v/neg.log 2>&1; echo "neg exit $?" >> $W/res/$v/neg.log
tail -3 $W/res/$v/matrix.log $W/res/$v/neg.log; cat $W/res/$v/*.time
