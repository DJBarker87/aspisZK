#!/usr/bin/env bash
cd "$(dirname "$0")"
V() { echo "== $1 $(date -u +%H:%M:%S)"; ./run_cu.sh "$1" "$2" "$3" 2>&1 | grep -v "^tail"; }
for v in A B C E F; do V $v out/$v/pool/aspis_pool.so out/$v/verifier/aspis_r1_cost_probe_program.so; done
V D out/C/pool/aspis_pool.so out/A/verifier/aspis_r1_cost_probe_program.so
echo CUDONE1
