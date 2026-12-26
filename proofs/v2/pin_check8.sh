#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/pin_check7.sh" "$@"
for ((i=1;i<=$#;i++)); do
    arg=${!i}
    case "$arg" in
        -h|--help) exit 0 ;;
        --worktree) ((++i)); root=${!i} ;;
        --*) ((++i)) ;;
        *) root=${root:-$arg} ;;
    esac
done
cd "${root:-$here/../..}/docs/v2-128"
if command -v sha256sum >/dev/null; then sha=(sha256sum); else sha=(shasum -a 256); fi
"${sha[@]}" -c pin8/inputs.sha256
python3 -B pin8/check.py
echo 'PASS  V2-PIN-5R3'
