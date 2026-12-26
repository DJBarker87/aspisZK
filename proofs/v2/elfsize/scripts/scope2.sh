#!/usr/bin/env bash
# usage: scope.sh <variant> <program> ; capped scope
exec systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 "$(dirname "$0")/build_one2.sh" "$@"
