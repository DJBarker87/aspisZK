#!/usr/bin/env bash
cd "$(dirname "$0")"
V() { echo "== $1 $(date -u +%H:%M:%S)"; ./run_cu.sh "$1" "$2" "$3" >/dev/null 2>&1; }
VER=aspis_r1_cost_probe_program.so
V G out/B/pool/aspis_pool.so out/E/verifier/$VER
V I out/E/pool/aspis_pool.so out/F/verifier/$VER
V J out/B/pool/aspis_pool.so out/F/verifier/$VER
V K out/LB/pool/aspis_pool.so out/F/verifier/$VER
V LA out/LA/pool/aspis_pool.so out/LA/verifier/$VER
V LB out/LB/pool/aspis_pool.so out/LB/verifier/$VER
echo CUDONE2
