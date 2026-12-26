#!/usr/bin/env bash
# usage: chain.sh <variant> <lto> <cgu> <opt> <programs...>
W=$(cd "$(dirname "$0")" && pwd)
v=$1; lto=$2; cgu=$3; opt=$4; shift 4
[ "$lto" != none ] && export CARGO_PROFILE_RELEASE_LTO=$lto
[ "$cgu" != none ] && export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=$cgu
[ "$opt" != none ] && export CARGO_PROFILE_RELEASE_OPT_LEVEL=$opt
for p in "$@"; do echo "== $v $p lto=$lto cgu=$cgu opt=$opt $(date -u +%H:%M:%S)"; "$W/scope2.sh" $v $p || echo "FAILED $v $p"; done
