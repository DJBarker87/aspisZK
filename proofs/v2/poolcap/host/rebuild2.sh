#!/usr/bin/env bash
set -uo pipefail
W=$(pwd)
rm -rf srcswapcap && cp -a ../poolswap2.work/src9swap srcswapcap && python3 kitcap/overlay_poolcap.py srcswapcap
mv out/capswap out/capswap-r1
bash sbf.sh "$W" srcswapcap capswap pool >> logs/sbf.out 2>&1; tail -1 logs/sbf.out
rm -rf emit-capswap; bash emit_pool.sh capswap > logs/emit-capswap.out 2>&1; tail -4 logs/emit-capswap.out
B=harness/stage/proofs/emission/r1-cost-probe/src/bin
python3 kitcap/make_cap_matrix.py $B/v2_pin6_lifecycle_matrix.rs $B/v2_poolcap_matrix.rs && bash host.sh v2_poolcap_matrix
./runcap.sh . negative matrix-fresh-241 matrix-fresh-254 matrix-upgrade-241 matrix-upgrade-254
echo DONE
