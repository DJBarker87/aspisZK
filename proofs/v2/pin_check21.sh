#!/usr/bin/env bash
# Usage: pin_check21.sh REPO_ROOT [--elf-dir DIR] [--lean-dir DIR] [--emission-dir DIR] [--cone-src DIR]
set -euo pipefail
root=$(cd "${1:-$(dirname "$0")/../..}" && pwd)
if [[ $# -gt 0 ]]; then shift; fi
if [[ -L $root/docs/v2-128 && -d $root/proofs/v2 ]]; then
    exec bash "$root/proofs/v2/pin20/pin_check20.sh" "$root" "$@"
fi
p="$root/docs/v2-128/pin21"
work=$(mktemp -d "$root/docs/v2-128/.opening-reproduce-7.XXXXXXXX")
trap 'rm -r "$work"' EXIT
bash "$p/prepare.sh" "$work/trees"
python3 -I "$p/check.py" "$work/trees" "$@"
python3 -I "$p/audit.py"
