#!/usr/bin/env bash
set -euo pipefail
name=${1:-five}
mode=${2:-strict}
export QUERIES=25
test -f ../sim-keys/oct25
if [[ "$name" != five && ! -e "$name/stage2-fixtures" ]]; then ln -s ../five/stage2-fixtures "$name/stage2-fixtures"; fi
test ! -e "$name/$name-spl-$mode.json"
setting='unset DIAG'
if [[ "$mode" == diag ]]; then setting='export DIAG=1'; fi
sed "s/unset DIAG/$setting/;s/for asset in spl sol/for asset in spl/;s/m=shared/m=$name/;s/holdout/$name/g;s/signed_runner/five_runner/g;s/-strict/-$mode/g;s/json\" >/json\" --cpi-only >/;s/ = 4$/ = 1/" holdout.sh | bash
