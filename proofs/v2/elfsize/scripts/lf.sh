#!/usr/bin/env bash
cd "$(dirname "$0")"
export SRC=source-cd
./chain2.sh LF fat 1 2 verifier pool
VER=aspis_r1_cost_probe_program.so
./run_cu.sh LF out/LF/pool/aspis_pool.so out/LF/verifier/$VER >/dev/null 2>&1
./run_cu.sh M out/LB/pool/aspis_pool.so out/LF/verifier/$VER >/dev/null 2>&1
echo LFDONE
